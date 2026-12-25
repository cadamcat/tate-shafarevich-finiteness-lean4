-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Overlap
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Center

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

inductive Side | plus | minus

namespace Side
variable (d : Side)

def hit : V.Flag → V.Flag → G.R := match d with
  | plus => topHit
  | minus => bottomHit

theorem legal_hit : Legal (d.hit (V:=V)) := by (cases d <;> unfold hit; exacts [fun I => Plot.app (legal_topHit I) (legal_auto V I), fun I => Plot.app (legal_bottomHit I) (legal_auto V I)])

theorem nn (x y : V.Flag) : 0 ≤ d.hit x y := by
  cases d
  · exact topHit_nn ..
  exact bottomHit_nn ..

def start : ℝˢ := match d with
  | plus => 1/10000
  | minus => -2/10000
def label : ℕˢ := match d with
  | plus => 1
  | minus => 0
end Side

/-- Pick positive or negative side for a one-cut grading. -/
structure Pick (d : Side) (g : Bins G) (i : g.Row) : Prop where
  n : g.n = 1
  a : g.a = d.start
  h : g.h = 1/10000
  val : hval i = d.label

namespace Pick
variable {d : Side} {g : Bins G} {i : g.Row} (k : Pick d g i) (q : g.Shift)
include k

theorem line : d.start ≤ g.line q 0 ∧ g.line q 0 ≤ d.start + 1/10000 := by
  unfold Bins.line; rw [hnatCast_zero,zero_mul]; (set_option backward.isDefEq.respectTransparency false in
                                                  let qq2 := g.a + 0 + hnatCast (hval q) * Bins.error g
                                                  have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                  have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                  let qq6 := Tropic.Op.sub qq5 (Side.start d) qq2
                                                  let qq7 := Tropic.Op.sub qq5 qq2 (Side.start d + 1 / 10000)
                                                  let qq8 : (Tropic.Basis qq5) := { base := 27, env := Tropic.fork qq5 6 (Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => g.a) (Tropic.fork qq5 1 (fun h => Tropic.Step.zero qq5) fun h =>
                                                                                      g.a + 0)) (Tropic.fork qq5 4 (Tropic.fork qq5 3 (fun h => hnatCast (hval q) * Bins.error g) fun h => qq2) (Tropic.fork qq5 5 (fun h => qq6) fun h =>
                                                                                      Side.start d))) (Tropic.fork qq5 9 (Tropic.fork qq5 7 (fun h => Tropic.Op.sub qq5 g.a (Side.start d)) (Tropic.fork qq5 8 (fun h => 1 / 10000) fun h =>
                                                    Side.start d + 1 / 10000)) (Tropic.fork qq5 11 (Tropic.fork qq5 10 (fun h => qq7) fun h => Tropic.Op.sub qq5 (hnatCast (hval q) * Bins.error g) g.h) (Tropic.fork qq5 12 (fun h => g.h)
                                                    fun h => Tropic.Op.sub qq5 g.h (1 / 10000)))) }
                                                  have qq9 := Tropic.spot_intro qq5 qq8 1 (Tropic.Step.zero qq5) 27 rfl rfl
                                                  have qq10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq8 0 g.a 27 rfl rfl) _ _ qq9 _ _ (Tropic.spot_intro qq5 qq8 2 (g.a + 0) 27 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) (g.a + 0))
                                                  have qq11 := Tropic.spot_intro qq5 qq8 3 (hnatCast (hval q) * Bins.error g) 27 rfl rfl
                                                  have qq12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq8 2 (g.a + 0) 27 rfl rfl) _ _ qq11 _ _ (Tropic.spot_intro qq5 qq8 4 qq2 27 rfl rfl) rfl
                                                  have qq13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq10) _ (Tropic.Lin.rzNeg _ _ _ qq12)
                                                  have qq14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq8 _ (@Tropic.Lin.radd qq5 qq8 qq6 _ (@Tropic.spot_intro qq5 qq8 5 qq6 27 rfl rfl) qq2 _
                                                    (Tropic.spot_intro qq5 qq8 4 qq2 27 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq8 6 _ 27 rfl rfl) (@Tropic.Op.subRow qq5 _ qq2))) _ (@Tropic.Lin.rzNeg qq5 qq8 _ (@Tropic.Lin.radd qq5 qq8 _ _
                                                    (@Tropic.spot_intro qq5 qq8 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq8 6 _ 27 rfl rfl) _ _ (Tropic.spot_intro qq5 qq8 0 g.a 27 rfl rfl) (@Tropic.Op.subRow qq5 _ _)))
                                                  have qq15 := Tropic.Lin.ofZero _ _ true qq6 _ (Tropic.Lin.rzPlus _ _ _ qq13 _ qq14)
                                                  have qq16 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq5)
                                                  have qq17 := Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq9 (Tropic.Step.of_zero _ _ false qq16)
                                                  have qq18 := Tropic.Lin.plus _ _ _ _ _ qq15 (Tropic.Pack.spot (Nat.pow 27 1)) qq17
                                                  have qq19 := Tropic.Lin.ofGood _ _ true qq6 false _ _ qq11 (@And.left _ _ (@Bins.error_range G g q))
                                                  have qq20 := Tropic.spot_intro qq5 qq8 7 (Tropic.Op.sub qq5 g.a (Side.start d)) 27 rfl rfl
                                                  have qq21 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 _ _) (@a G d g i k))
                                                  have qq22 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 3)) qq19 (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq20 qq21)
                                                  have qq25 := Tropic.Lin.rzPlus _ _ _ qq12 _ (@Tropic.Lin.rzNeg qq5 qq8 _ (@Tropic.Lin.radd qq5 qq8 _ _ (@Tropic.spot_intro qq5 qq8 6 _ 27 rfl rfl) _ _
                                                    (@Tropic.spot_intro qq5 qq8 8 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq8 9 _ 27 rfl rfl) rfl))
                                                  have qq26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq8 _ (@Tropic.Lin.radd qq5 qq8 qq7 _ (Tropic.spot_intro qq5 qq8 10 qq7 27 rfl rfl) _ _
                                                    (@Tropic.spot_intro qq5 qq8 9 _ 27 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq8 4 qq2 27 rfl rfl) (@Tropic.Op.subRow qq5 qq2 _))) _ (@Tropic.Lin.radd qq5 qq8 _ _
                                                    (@Tropic.spot_intro qq5 qq8 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq8 12 _ 27 rfl rfl) _ _ qq11 (@Tropic.Op.subRow qq5 _ _))
                                                  have qq27 := Tropic.Lin.rzPlus _ _ _ qq26 _ (@Tropic.Lin.rzPlus qq5 qq8 _ (@Tropic.Lin.radd qq5 qq8 _ _ (@Tropic.spot_intro qq5 qq8 13 _ 27 rfl rfl) _ _
                                                    (@Tropic.spot_intro qq5 qq8 8 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq8 12 _ 27 rfl rfl) (@Tropic.Op.subRow qq5 _ _)) _ (@Tropic.Lin.radd qq5 qq8 _ _ qq20 _ _
                                                    (@Tropic.spot_intro qq5 qq8 6 _ 27 rfl rfl) _ _ (Tropic.spot_intro qq5 qq8 0 g.a 27 rfl rfl) (@Tropic.Op.subRow qq5 _ _)))
                                                  have qq28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq10 _ qq25) _ qq27
                                                  have qq29 := Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq9 (Tropic.Step.of_zero _ _ true qq16)
                                                  have qq30 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq7 _ qq28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) qq29
                                                  have qq31 := Tropic.spot_intro qq5 qq8 11 (Tropic.Op.sub qq5 (hnatCast (hval q) * Bins.error g) g.h) 27 rfl rfl
                                                  have qq32 := Tropic.Op.leSub qq5 (hnatCast (hval q) * Bins.error g) g.h
                                                  have qq33 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 (hnatCast (hval q) * Bins.error g) g.h)) qq32 (@And.right _ _ (@Bins.error_range G g q))
                                                  have qq34 := Tropic.spot_intro qq5 qq8 13 (Tropic.Op.sub qq5 g.h (1 / 10000)) 27 rfl rfl
                                                  have qq35 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 _ _) (@h G d g i k))
                                                  have qq36 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 _ _) (@a G d g i k))
                                                  have qq37 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq34 qq35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))
                                                    (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq20 qq36)
                                                  have qq38 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq31 qq33) _ qq37
                                                  have qq40 := fun (qq24 : ¬Tropic.Good qq5 true true qq7) => Tropic.Lin.finish qq5 qq8 true qq7 true (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro qq5 qq8 10 qq7 27 rfl rfl)
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 8)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10))
                                                    (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot
                                                    (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot
                                                    (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))) (Tropic.Lin.plus _ _ _ _ _ qq30 _ qq38) 0
                                                    (@Tropic.checked qq5 qq8 _ 27 rfl rfl) qq24
                                                  have qq41 := @Iff.mpr _ (Tropic.Good qq5 true true qq7) (@Tropic.Op.leSub qq5 qq2 _) (Classical.byContradiction qq40)
                                                  have qq45 := fun (qq1 : ¬(Side.start d ≤ qq2 ∧ qq2 ≤ Side.start d + 1 / 10000)) => have qq43 := (fun (qq23 : Tropic.Good qq5 true true qq6) => have qq42 := (And.intro (@Iff.mpr _ _
                                                    (@Tropic.Op.leSub qq5 _ qq2) qq23) qq41 :); (qq1 qq42 :) :); (Tropic.Lin.finish qq5 qq8 true qq6 true (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl)
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                    (Nat.pow 27 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot
                                                                                                                    (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
                                                                                                                    (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7))
                                                                                                                    (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))))) (Tropic.Pack.spot
                                                                                                                    (Nat.pow 27 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 7))))
                                                                                                                    (Tropic.Lin.plus _ _ _ _ _ qq18 _ qq22) 0 (@Tropic.checked qq5 qq8 _ 27 rfl rfl) qq43 :)
                                                  exact Classical.byContradiction qq45)

theorem lo (y : V.Flag) : (g.part q y i).lo =
    (match d with | .plus => ⊥ | .minus => y.cut (g.line q 0)) := by
  change g.post q y (hval i + 1) = _
  rw [g.post_succ,k.val,k.n]
  cases d <;> simp [Side.label]

theorem hi (y : V.Flag) : (g.part q y i).hi =
    (match d with | .plus => y.cut (g.line q 0) | .minus => ⊤) := by
  change g.post q y (hval i) = _
  rw [k.val,Bins.post,k.n]
  cases d <;> simp [Side.label]

set_option maxHeartbeats 4000000 in
theorem hit_le (x y : V.Flag) : d.hit x y ≤
    (((g.part q y i).see x).cut strip).dim + (g.part q y i).obj.dim -
      (((g.part q y i).see x).cut (-strip)).dim := by
  simp only [Sector.cut_see,Sector.dim_down,Sector.dim_obj,k.lo q y,k.hi q y]
  have l := k.line q
  cases d <;> simp only [Side.start,Side.hit,topHit,bottomHit] at * <;>
    (first
     | (suffices qqq0 : ∀ (x14 : NSA.Obj.El (fixed ℝ)), ∀ (x15 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x14) → (Scale.Mod G x15) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) ((strip ≤ x14 ∧ strip ≤ x15) ∧ ¬False) (@instDecidableAnd (strip ≤ x14 ∧ strip ≤ x15) (¬False) (Classical.propDecidable (strip ≤ x14 ∧ strip ≤ x15)) (@instDecidableNot False (Classical.propDecidable False))) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) (strip ≤ x15 ∧ ¬-strip ≤ x14) (@instDecidableAnd (strip ≤ x15) (¬-strip ≤ x14) (Classical.propDecidable (strip ≤ x15)) (@instDecidableNot (-strip ≤ x14) (Classical.propDecidable (-strip ≤ x14)))) 1 0)) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (strip ≤ x14 ∧ Bins.line g q 0 ≤ x15) (Classical.propDecidable (strip ≤ x14 ∧ Bins.line g q 0 ≤ x15)) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) (strip ≤ x14 ∧ False) (Classical.propDecidable (strip ≤ x14 ∧ False)) 1 0)) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (Bins.line g q 0 ≤ x15) (Classical.propDecidable (Bins.line g q 0 ≤ x15)) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) False (Classical.propDecidable False) 1 0))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (-strip ≤ x14 ∧ Bins.line g q 0 ≤ x15) (Classical.propDecidable (-strip ≤ x14 ∧ Bins.line g q 0 ≤ x15)) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) (-strip ≤ x14 ∧ False) (Classical.propDecidable (-strip ≤ x14 ∧ False)) 1 0))) from (by
           set_option backward.isDefEq.respectTransparency false in
           have qq1 := Stage.Eval.cut (@Stage.Eval.x G κ C V x y (stageOf x y)) strip
           have qq2 := Stage.Eval.cut (@Stage.Eval.y G κ C V x y (stageOf x y)) strip
           have qq3 := Stage.Mark.leak (Stage.Mark.inf qq1 qq2) (@Stage.Mark.bot G κ C V x y (stageOf x y))
           have qq4 := Stage.Eval.cut (@Stage.Eval.x G κ C V x y (stageOf x y)) (-strip)
           have qq5 := Stage.Mark.inf qq1 (@Stage.Mark.bot G κ C V x y (stageOf x y))
           have qq6 := Stage.Eval.cut (@Stage.Eval.y G κ C V x y (stageOf x y)) (Bins.line g q 0)
           have qq7 := Stage.Val.sub (Stage.Mark.dim (Stage.Mark.inf qq1 qq6)) (Stage.Mark.dim qq5)
           have qq8 := Stage.Val.add qq7 (@Stage.Val.sub G κ C V x y _ _ _ _ _ (@Stage.Mark.dim G κ C V x y _ _ _ qq6) (@Stage.Mark.dim G κ C V x y _ _ _ (@Stage.Mark.bot G κ C V x y (stageOf x y))))
           have qq9 := Stage.Val.sub qq8 (@Stage.Val.sub G κ C V x y _ _ _ _ _ (@Stage.Mark.dim G κ C V x y _ _ _ (@Stage.Mark.inf G κ C V x y _ _ _ _ _ qq4 qq6)) (@Stage.Mark.dim G κ C V x y _ _ _ (@Stage.Mark.inf G κ C V x y _ _ _ _ _ qq4
             (@Stage.Mark.bot G κ C V x y (stageOf x y)))))
           have qq10 := Stage.le (Stage.Val.add qq3 (Stage.Mark.leak qq2 qq4)) qq9
           exact Stage.finish _ qq10 qqq0))
     | (suffices qqq0 : ∀ (x14 : NSA.Obj.El (fixed ℝ)), ∀ (x15 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x14) → (Scale.Mod G x15) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (strip ≤ x14 ∧ ¬-strip ≤ x15) (@instDecidableAnd (strip ≤ x14) (¬-strip ≤ x15) (Classical.propDecidable (strip ≤ x14)) (@instDecidableNot (-strip ≤ x15) (Classical.propDecidable (-strip ≤ x15)))) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) (True ∧ ¬(-strip ≤ x14 ∨ -strip ≤ x15)) (@instDecidableAnd True (¬(-strip ≤ x14 ∨ -strip ≤ x15)) (Classical.propDecidable True) (@instDecidableNot (-strip ≤ x14 ∨ -strip ≤ x15) (Classical.propDecidable (-strip ≤ x14 ∨ -strip ≤ x15)))) 1 0)) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (strip ≤ x14 ∧ True) (Classical.propDecidable (strip ≤ x14 ∧ True)) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) (strip ≤ x14 ∧ Bins.line g q 0 ≤ x15) (Classical.propDecidable (strip ≤ x14 ∧ Bins.line g q 0 ≤ x15)) 1 0)) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) True (Classical.propDecidable True) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) (Bins.line g q 0 ≤ x15) (Classical.propDecidable (Bins.line g q 0 ≤ x15)) 1 0))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (-strip ≤ x14 ∧ True) (Classical.propDecidable (-strip ≤ x14 ∧ True)) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) (-strip ≤ x14 ∧ Bins.line g q 0 ≤ x15) (Classical.propDecidable (-strip ≤ x14 ∧ Bins.line g q 0 ≤ x15)) 1 0))) from (by
           set_option backward.isDefEq.respectTransparency false in
           have qq1 := Stage.Eval.cut (@Stage.Eval.x G κ C V x y (stageOf x y)) strip
           have qq2 := Stage.Eval.cut (@Stage.Eval.y G κ C V x y (stageOf x y)) (-strip)
           have qq3 := Stage.Eval.cut (@Stage.Eval.x G κ C V x y (stageOf x y)) (-strip)
           have qq4 := Stage.Mark.leak (@Stage.Mark.top G κ C V x y (stageOf x y)) (Stage.Mark.sup qq3 qq2)
           have qq5 := Stage.Mark.inf qq1 (@Stage.Mark.top G κ C V x y (stageOf x y))
           have qq6 := Stage.Eval.cut (@Stage.Eval.y G κ C V x y (stageOf x y)) (Bins.line g q 0)
           have qq7 := Stage.Val.sub (Stage.Mark.dim qq5) (Stage.Mark.dim (Stage.Mark.inf qq1 qq6))
           have qq8 := Stage.Val.add qq7 (@Stage.Val.sub G κ C V x y _ _ _ _ _ (@Stage.Mark.dim G κ C V x y _ _ _ (@Stage.Mark.top G κ C V x y (stageOf x y))) (@Stage.Mark.dim G κ C V x y _ _ _ qq6))
           have qq9 := Stage.Val.sub qq8 (@Stage.Val.sub G κ C V x y _ _ _ _ _ (@Stage.Mark.dim G κ C V x y _ _ _ (@Stage.Mark.inf G κ C V x y _ _ _ _ _ qq3 (@Stage.Mark.top G κ C V x y (stageOf x y)))) (@Stage.Mark.dim G κ C V x y _ _ _
             (@Stage.Mark.inf G κ C V x y _ _ _ _ _ qq3 qq6)))
           have qq10 := Stage.le (Stage.Val.add (Stage.Mark.leak qq1 qq2) qq4) qq9
           exact Stage.finish _ qq10 qqq0))) <;> intros <;> simp [strip,ite_and] <;> split_ifs <;> (first
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ _ _ qqi2 _ qqi3
                                                                                                       have qq2 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := qqi2
                                                                                                       have qq3 := lt_irrefl _ (by linear_combination qqi3 + qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 1) (1 + 1 - 1))) => qq3
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 1) (1 + 1 - 0))) =>
                                                                                                         have qq2 : ((1 + 1 - 0) : (NSA.Obj.El (fixed ℝ))) < (1 + 1) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ _ _ qqi2 _ qqi3
                                                                                                       have qq2 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := qqi2
                                                                                                       have qq3 := lt_irrefl _ (by linear_combination qqi3 + qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 1) (0 + 0 - 0))) => qq3
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ qqi2 _ _ _ qqi3
                                                                                                       have qq2 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := (not_le.mp qqi3)
                                                                                                       have qq3 := lt_irrefl _ (by linear_combination qqi2 + qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 1) (0 + 0 - 0))) => qq3
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 0) (1 + 1 - 1))) =>
                                                                                                         have qq2 : ((1 + 1 - 1) : (NSA.Obj.El (fixed ℝ))) < (1 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 0) (1 + 1 - 0))) =>
                                                                                                         have qq2 : ((1 + 1 - 0) : (NSA.Obj.El (fixed ℝ))) < (1 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ qqi2 _ qqi3 _
                                                                                                       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                                                                       have qq3 : ((Bins.line g q 0) : (NSA.Obj.El (fixed ℝ))) ≤ (1 / 10000 + 1 / 10000) := (And.right l)
                                                                                                       have qq4 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (Bins.line g q 0) := (not_le.mp qqi3)
                                                                                                       have qq5 := lt_irrefl _ (by linear_combination qq3 + qqi2 + qq4 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq6 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 0) (0 + 0 - 0))) => qq5
                                                                                                       exact Classical.byContradiction qq6)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ _ _ qqi2 _ qqi3
                                                                                                       have qq2 : ((-(1000)⁻¹) : (NSA.Obj.El (fixed ℝ))) ≤ qqi1 := (not_lt.mp qqi2)
                                                                                                       have qq3 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := (not_le.mp qqi3)
                                                                                                       have qq4 := lt_irrefl _ (by linear_combination qq2 + qq3 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq5 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 0) (0 + 0 - 0))) => qq4
                                                                                                       exact Classical.byContradiction qq5)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 0) (1 + 1 - 1))) =>
                                                                                                         have qq2 : ((1 + 1 - 1) : (NSA.Obj.El (fixed ℝ))) < (0 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 0) (1 + 1 - 0))) =>
                                                                                                         have qq2 : ((1 + 1 - 0) : (NSA.Obj.El (fixed ℝ))) < (0 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 0) (0 + 0 - 0))) =>
                                                                                                         have qq2 : ((0 + 0 - 0) : (NSA.Obj.El (fixed ℝ))) < (0 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ _ _ qqi2 _ qqi3
                                                                                                       have qq2 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := qqi2
                                                                                                       have qq3 := lt_irrefl _ (by linear_combination qqi3 + qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 1) (0 + 1 - 1))) => qq3
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 1) (0 + 1 - 0))) =>
                                                                                                         have qq2 : ((0 + 1 - 0) : (NSA.Obj.El (fixed ℝ))) < (0 + 1) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ _ _ qqi2 _ qqi3
                                                                                                       have qq2 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := qqi2
                                                                                                       have qq3 := lt_irrefl _ (by linear_combination qqi3 + qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 1) (0 + 0 - 0))) => qq3
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ qqi2 _ qqi3 _
                                                                                                       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                                                                       have qq3 : ((Bins.line g q 0) : (NSA.Obj.El (fixed ℝ))) ≤ (1 / 10000 + 1 / 10000) := (And.right l)
                                                                                                       have qq4 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (Bins.line g q 0) := (not_le.mp qqi3)
                                                                                                       have qq5 := lt_irrefl _ (by linear_combination qq3 + qqi2 + qq4 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq6 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 1) (0 + 0 - 0))) => qq5
                                                                                                       exact Classical.byContradiction qq6)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 0) (0 + 1 - 1))) =>
                                                                                                         have qq2 : ((0 + 1 - 1) : (NSA.Obj.El (fixed ℝ))) < (0 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 0) (0 + 1 - 0))) =>
                                                                                                         have qq2 : ((0 + 1 - 0) : (NSA.Obj.El (fixed ℝ))) < (0 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ _ _ qqi2 _ qqi3
                                                                                                       have qq2 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := qqi2
                                                                                                       have qq3 := lt_irrefl _ (by linear_combination qqi3 + qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 1) (1 - 1 + (1 - 1) - (1 - 1)))) => qq3
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ qqi2 _ _ _ qqi3
                                                                                                       have qq2 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := (not_le.mp qqi3)
                                                                                                       have qq3 := lt_irrefl _ (by linear_combination qqi2 + qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 1) (1 - 1 + (1 - 1) - (0 - 0)))) => qq3
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ _ _ qqi2 _ qqi3
                                                                                                       have qq2 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := qqi2
                                                                                                       have qq3 := lt_irrefl _ (by linear_combination qqi3 + qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 1) (1 - 0 + (1 - 0) - (1 - 0)))) => qq3
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 1) (1 - 0 + (1 - 0) - (0 - 0)))) =>
                                                                                                         have qq2 : ((1 - 0 + (1 - 0) - (0 - 0)) : (NSA.Obj.El (fixed ℝ))) < (1 + 1) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ qqi2 _ qqi3 _
                                                                                                       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                       have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                                                                       have qq4 : ((-2 / 10000) : (NSA.Obj.El (fixed ℝ))) ≤ (Bins.line g q 0) := (And.left l)
                                                                                                       have qq5 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := qqi2
                                                                                                       have qq6 := lt_irrefl _ (by linear_combination qq4 + qq5 + qqi3 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq7 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 0) (1 - 1 + (1 - 1) - (1 - 1)))) => qq6
                                                                                                       exact Classical.byContradiction qq7)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ _ _ qqi2 _ qqi3
                                                                                                       have qq2 : ((-(1000)⁻¹) : (NSA.Obj.El (fixed ℝ))) ≤ qqi1 := (not_lt.mp qqi2)
                                                                                                       have qq3 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := (not_le.mp qqi3)
                                                                                                       have qq4 := lt_irrefl _ (by linear_combination qq2 + qq3 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq5 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 0) (1 - 1 + (1 - 1) - (0 - 0)))) => qq4
                                                                                                       exact Classical.byContradiction qq5)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 0) (1 - 0 + (1 - 0) - (1 - 0)))) =>
                                                                                                         have qq2 : ((1 - 0 + (1 - 0) - (1 - 0)) : (NSA.Obj.El (fixed ℝ))) < (1 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 0) (1 - 0 + (1 - 0) - (0 - 0)))) =>
                                                                                                         have qq2 : ((1 - 0 + (1 - 0) - (0 - 0)) : (NSA.Obj.El (fixed ℝ))) < (1 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 0) (1 - 1 + (1 - 1) - (1 - 1)))) =>
                                                                                                         have qq2 : ((1 - 1 + (1 - 1) - (1 - 1)) : (NSA.Obj.El (fixed ℝ))) < (0 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 0) (1 - 1 + (1 - 1) - (0 - 0)))) =>
                                                                                                         have qq2 : ((1 - 1 + (1 - 1) - (0 - 0)) : (NSA.Obj.El (fixed ℝ))) < (0 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 0) (1 - 0 + (1 - 0) - (1 - 0)))) =>
                                                                                                         have qq2 : ((1 - 0 + (1 - 0) - (1 - 0)) : (NSA.Obj.El (fixed ℝ))) < (0 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 0) (1 - 0 + (1 - 0) - (0 - 0)))) =>
                                                                                                         have qq2 : ((1 - 0 + (1 - 0) - (0 - 0)) : (NSA.Obj.El (fixed ℝ))) < (0 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ _ qqi2 _ _ qqi3
                                                                                                       have qq2 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := qqi2
                                                                                                       have qq3 := lt_irrefl _ (by linear_combination qqi3 + qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 1) (0 - 0 + (1 - 1) - (1 - 1)))) => qq3
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ _ qqi2 qqi3 _
                                                                                                       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                       have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                                                                       have qq4 : ((-2 / 10000) : (NSA.Obj.El (fixed ℝ))) ≤ (Bins.line g q 0) := (And.left l)
                                                                                                       have qq5 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := qqi2
                                                                                                       have qq6 := lt_irrefl _ (by linear_combination qq4 + qq5 + qqi3 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq7 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 1) (0 - 0 + (1 - 1) - (0 - 0)))) => qq6
                                                                                                       exact Classical.byContradiction qq7)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qqi1 _ _ _ _ qqi2 _ _ qqi3
                                                                                                       have qq2 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := qqi2
                                                                                                       have qq3 := lt_irrefl _ (by linear_combination qqi3 + qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 1) (0 - 0 + (1 - 0) - (1 - 0)))) => qq3
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 1) (0 - 0 + (1 - 0) - (0 - 0)))) =>
                                                                                                         have qq2 : ((0 - 0 + (1 - 0) - (0 - 0)) : (NSA.Obj.El (fixed ℝ))) < (0 + 1) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 0) (0 - 0 + (1 - 1) - (1 - 1)))) =>
                                                                                                         have qq2 : ((0 - 0 + (1 - 1) - (1 - 1)) : (NSA.Obj.El (fixed ℝ))) < (0 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 0) (0 - 0 + (1 - 1) - (0 - 0)))) =>
                                                                                                         have qq2 : ((0 - 0 + (1 - 1) - (0 - 0)) : (NSA.Obj.El (fixed ℝ))) < (0 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 0) (0 - 0 + (1 - 0) - (1 - 0)))) =>
                                                                                                         have qq2 : ((0 - 0 + (1 - 0) - (1 - 0)) : (NSA.Obj.El (fixed ℝ))) < (0 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4)
                                                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 0) (0 - 0 + (1 - 0) - (0 - 0)))) =>
                                                                                                         have qq2 : ((0 - 0 + (1 - 0) - (0 - 0)) : (NSA.Obj.El (fixed ℝ))) < (0 + 0) := ((not_le.mp qq1) :);
                                                                                                         (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                       exact Classical.byContradiction qq4))

omit k in theorem detect (x y : V.Flag) (u : y.Within (-grain) grain) :
    (x.cut strip).dim + V.dim - (x.cut (-strip)).dim ≤ 10^8 * e x y := by
  unfold e; (suffices q0 : ∀ (x8 : NSA.Obj.El (fixed ℝ)), ∀ (x9 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x8) → (Scale.Mod G x9) → (-grain ≤ x9 ∧ x9 ≤ grain) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
               (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (strip ≤ x8) (Classical.propDecidable (strip ≤ x8)) 1 0) 1) (@ite (NSA.Obj.El
               (fixed ℝ)) (-strip ≤ x8) (Classical.propDecidable (-strip ≤ x8)) 1 0)) (10 ^ 8 * (x8 - x9) ^ 2) from (by
                set_option backward.isDefEq.respectTransparency false in
                have q1 := Stage.Eval.cut (@Stage.Eval.x G κ C V x y (stageOf x y)) strip
                have q2 := Stage.Val.add (Stage.Mark.dim q1) (@Stage.dim G κ C V x y (stageOf x y))
                have q3 := Stage.Eval.cut (@Stage.Eval.x G κ C V x y (stageOf x y)) (-strip)
                have q4 := Stage.Eval.d (@Stage.Eval.x G κ C V x y (stageOf x y)) (@Stage.Eval.y G κ C V x y (stageOf x y))
                have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                have q6 := Stage.Val.mul_l q4 (Stage.Scalar.pow (@Stage.scalar_default G 10) 8)
                have q7 := Stage.le (Stage.Val.sub q2 (Stage.Mark.dim q3)) q6
                have q8 := Stage.usingHyp _ q7 (@Stage.Two.hyp G κ C V x y _ _ _ (@Stage.Eval.within_iff G κ C V x y _ y _ (@Stage.Eval.y G κ C V x y (stageOf x y)) _ _)) u
                have q9 := @id (∀ (x17 : NSA.Obj.El (fixed ℝ)), ∀ (x18 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x17) → (Scale.Mod G x18) → (-grain ≤ x18 ∧ x18 ≤ grain) → @LE.le (NSA.Obj.El (fixed ℝ)) _
                  ((if strip ≤ x17 then 1 else 0) + 1 - if -strip ≤ x17 then 1 else 0) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _
                  (@Scale.R.val G 10) 8) ((x17 - x18) ^ 2)) :) q0
                exact Stage.finish _ q8 q9)); intro a b _ _ h
  have : grain < 1/1000000 := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                  let q3 : (NSA.Obj.El (fixed ℝ)) := 1 / 1000000
                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                  let q7 := Tropic.Step.one q6
                                  have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                  let q10 := Tropic.Step.two q6
                                  let q11 := Q 509999970
                                  let q12 := 1 / q11
                                  have q13 := Tropic.spot_intro q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) 0 q7 10000003 rfl rfl
                                  have q14 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.ofOne _ _ _ q13)
                                  have q16 := Tropic.Step.inv_good q6 q11 (Tropic.Op.inv q6 q11) rfl true true
                                  have q19 := fun (q15 : Tropic.Good q6 false false q11) => have q17 := (Iff.mpr (@Tropic.Step.inv_good q6 q11 _ rfl _ _) q15 :);
                                    (@Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _)) (Iff.mp q16 (Tropic.Step.of_zero _ _ true q17)) :)
                                  have q20 := Tropic.spot_intro q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) 1 q11 10000003 rfl rfl
                                  have q21 := Tropic.spot_intro q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) 2 (Tropic.Op.inv q6 q11) 10000003 rfl rfl
                                  have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.inv q6 q11)
                                  have q23 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q20 _ _ q21 q22 q19)
                                  have q25 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 _ q12 _ (@Tropic.spot_intro q6 _ 3 q12 10000003 rfl rfl) _ _ q21 1 1 (@Tropic.Op.scaleMul q6 q7 _ q12 1 1 (@Tropic.Op.divRow q6 q7 q11)
                                    (@Tropic.Op.oneRow q6)))
                                  have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q25 1000000) _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 10000003 rfl rfl) q7 _ q13 1000000 1 (@Tropic.Op.scaleInv q6 _ 0 999999
                                    (@Tropic.Op.castRow q6 1000000)))
                                  have q27 := Tropic.Op.scaleMul _ _ _ q3 _ _ (Tropic.Op.divRow q6 q7 1000000) (Tropic.Op.oneRow q6)
                                  have q28 := Tropic.spot_intro q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) 5 q3 10000003 rfl rfl
                                  have q29 := Tropic.spot_intro q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) 4 (Tropic.Op.inv q6 1000000) 10000003 rfl rfl
                                  have q30 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ q28 _ _ q29 _ _ q27) 1000000
                                  have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzTimes q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 6 _ 10000003 rfl rfl) q12 _
                                    (@Tropic.spot_intro q6 _ 3 q12 10000003 rfl rfl) q3 _ q28 (@Tropic.Op.subRow q6 q3 q12)) 1000000)
                                  have q32 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q31)
                                  have q37 := Tropic.spot_intro q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) 6 (Tropic.Op.sub q6 q3 q12) 10000003 rfl rfl
                                  have q46 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q11 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                  have q47 := Tropic.checked q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 10000003 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10000003 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10000003 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10000003 1)) (Tropic.Pack.spot (Nat.pow 10000003 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10000003 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 10000003 0))))))) 10000003 rfl rfl
                                  have q49 := fun (q1 : ¬grain < q3) => have q35 := (fun (q33 : ¬Tropic.Op.le q6 q3 q12) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 q12 q3) q33) :); have q36 := (@Iff.mp _ (Tropic.Good q6 true true
                                    (Tropic.Op.sub q6 q3 q12)) (Tropic.Op.leSub q6 q3 q12) (Classical.byContradiction q35) :); have q38 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10000003 6)))
                                    (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q37 q36) 1000000 :); have q42 := (fun (q24 : ¬Tropic.Cmp q6 q10 q7 (Tropic.Op.inv q6 q11)) => have q39 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 10000003 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q24) 1000000 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ q32 _ (Tropic.Lin.plus _ _ _ _ _ q39 _ q38) :); (Tropic.Lin.finish q6
                                    ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q12) fun h =>
                                    Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) true q7 true (Tropic.Pack.spot (Nat.pow 10000003 0)) q13 (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10000003 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 10000003 2)) 1)))) 1000000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10000003 4)) 1000000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 10000003 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10000003 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 10000003 4)) 1))) 1000000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10000003 6)) (Tropic.Pack.spot (Nat.pow 10000003 3))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 10000003 5)))) 1000000))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10000003 2))) 1000000) (Tropic.Pack.times (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 10000003 6))) 1000000))) q40 0 (@Tropic.checked q6 _ _ 10000003 rfl rfl) (Tropic.Step.pos_one q6) :) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q21
                                    (Classical.byContradiction q42) q9 (Tropic.Mag.rootMark q6 q10) :); have q44 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q23) _ q43 :); have q45 := (Tropic.Mag.plus _ _ _ _
                                    (Tropic.Mag.times _ _ _ _ q14 2) _ q44 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q20 q46 q9 _ q45 q47 :); (Tropic.Mag.finish _ _ q48 :)
                                  exact Classical.byContradiction q49)
  simp [strip]; split_ifs <;> (first
                               | (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 _
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                  have q15 := fun (q1 : (¬1 + 1 ≤ 10 ^ 8 * (a - b) ^ 2 + 1 :)) => have q3 : (b : (NSA.Obj.El (fixed ℝ))) ≤ grain := ((And.right h) :); have q4 : (b : (NSA.Obj.El (fixed ℝ))) ≤ grain := ((And.right h) :);
                                    have q5 : (b : (NSA.Obj.El (fixed ℝ))) ≤ grain := ((And.right h) :); have q6 : ((-grain) : (NSA.Obj.El (fixed ℝ))) ≤ b := ((And.left h) :);
                                    have q7 : ((10 ^ 8 * (a - b) ^ 2 + 1 :) : (NSA.Obj.El (fixed ℝ))) < (1 + 1) := ((not_le.mp q1) :); have q8 : (b : (NSA.Obj.El (fixed ℝ))) ≤ grain := ((And.right h) :);
                                    have q9 : ((-grain) : (NSA.Obj.El (fixed ℝ))) ≤ b := ((And.left h) :); have q10 : (b : (NSA.Obj.El (fixed ℝ))) ≤ grain := ((And.right h) :);
                                    have q11 : ((-grain) : (NSA.Obj.El (fixed ℝ))) ≤ b := ((And.left h) :); have q12 : (b : (NSA.Obj.El (fixed ℝ))) ≤ grain := ((And.right h) :);
                                    have q13 : ((-grain) : (NSA.Obj.El (fixed ℝ))) ≤ b := ((And.left h) :);
                                    (lt_irrefl _ (by linear_combination q3 + 500 * (mul_nonneg (sub_nonneg.mpr qi1) (sub_nonneg.mpr q4)) + 500 * (mul_nonneg (sub_nonneg.mpr qi1) (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
                                                       (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ (1001 / 2)) (sub_nonneg.mpr q5)) (mul_pos (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) < 1000)
                                                       (sub_pos.mpr this))) (mul_nonneg (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ (999 / 2)) (sub_nonneg.mpr q6))) (sub_nonneg.mpr qi1)))) + (499 / 1000000) * q7 + (1 / 2) * (mul_pos
                                                       (sub_pos.mpr this) (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ 1000000) (sub_nonneg.mpr q8))
                                                       (mul_pos (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) < 2000000) (sub_pos.mpr this))) (mul_nonneg (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ 1000000) (sub_nonneg.mpr q9))) (mul_nonneg
                                                       (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ 1000) (sub_nonneg.mpr qi1)))) + 49400 * (mul_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg
                                                       (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ (1001 / 2)) (sub_nonneg.mpr q10)) (mul_pos (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) < 1000) (sub_pos.mpr this))) (mul_nonneg
                                                       (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ (999 / 2)) (sub_nonneg.mpr q11))) (sub_nonneg.mpr qi1)) (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
                                                       (mul_nonneg (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ (1001 / 2)) (sub_nonneg.mpr q12)) (mul_pos (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) < 1000) (sub_pos.mpr this))) (mul_nonneg
                                                       (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ (999 / 2)) (sub_nonneg.mpr q13))) (sub_nonneg.mpr qi1))) + 500 * (mul_self_nonneg b) + (999 / 2000) * qi1 : (0 : (NSA.Obj.El
                                                       (fixed ℝ))) < 0) :)
                                  exact Classical.byContradiction q15)
                               | (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 qi2
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                  have q3 : (a : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := (not_le.mp qi2)
                                  have q4 := lt_irrefl _ (by linear_combination qi1 + q3 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                  have q5 := fun (q1 : (¬1 + 1 ≤ 10 ^ 8 * (a - b) ^ 2 + 0 :)) => q4
                                  exact Classical.byContradiction q5)
                               | (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                  have q5 := fun (q1 : (¬0 + 1 ≤ 10 ^ 8 * (a - b) ^ 2 + 1 :)) => have q3 : ((10 ^ 8 * (a - b) ^ 2 + 1 :) : (NSA.Obj.El (fixed ℝ))) < (0 + 1) := ((not_le.mp q1) :);
                                    (lt_irrefl _ (by linear_combination (mul_self_nonneg (b + -1 * a)) + (1 / 100000000) * q3 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                  exact Classical.byContradiction q5)
                               | (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                  have q20 := fun (q1 : (¬0 + 1 ≤ 10 ^ 8 * (a - b) ^ 2 + 0 :)) => have q3 : (a : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := ((not_le.mp qi1) :);
                                    have q4 : ((-grain) : (NSA.Obj.El (fixed ℝ))) ≤ b := ((And.left h) :); have q5 : (a : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := ((not_le.mp qi1) :);
                                    have q6 : (b : (NSA.Obj.El (fixed ℝ))) ≤ grain := ((And.right h) :); have q7 : ((-grain) : (NSA.Obj.El (fixed ℝ))) ≤ b := ((And.left h) :);
                                    have q8 : (a : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := ((not_le.mp qi1) :); have q9 : ((10 ^ 8 * (a - b) ^ 2 + 0 :) : (NSA.Obj.El (fixed ℝ))) < (0 + 1) := ((not_le.mp q1) :);
                                    have q10 : (a : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := ((not_le.mp qi1) :); have q11 : ((-grain) : (NSA.Obj.El (fixed ℝ))) ≤ b := ((And.left h) :);
                                    have q12 : (b : (NSA.Obj.El (fixed ℝ))) ≤ grain := ((And.right h) :); have q13 : ((-grain) : (NSA.Obj.El (fixed ℝ))) ≤ b := ((And.left h) :);
                                    have q14 : (a : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := ((not_le.mp qi1) :); have q15 : (b : (NSA.Obj.El (fixed ℝ))) ≤ grain := ((And.right h) :);
                                    have q16 : ((-grain) : (NSA.Obj.El (fixed ℝ))) ≤ b := ((And.left h) :); have q17 : (a : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := ((not_le.mp qi1) :);
                                    have q18 : (a : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := ((not_le.mp qi1) :);
                                    (lt_irrefl _ (by linear_combination this + 500 * (mul_nonneg (le_of_lt (sub_pos.mpr q3)) (sub_nonneg.mpr q4)) + 500 * (mul_pos (sub_pos.mpr q5) (add_pos (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
                                                       (mul_nonneg (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ (999 / 2)) (sub_nonneg.mpr q6)) (mul_pos (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) < 1000) (sub_pos.mpr this))) (mul_nonneg
                                                       (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ (1001 / 2)) (sub_nonneg.mpr q7))) (sub_pos.mpr q8))) + (499 / 1000000) * q9 + 500 * (mul_pos (sub_pos.mpr this)
                                                       (sub_pos.mpr q10)) + q11 + 49400 * (mul_pos (add_pos (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ (999 / 2))
                                                       (sub_nonneg.mpr q12)) (mul_pos (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) < 1000) (sub_pos.mpr this))) (mul_nonneg (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ (1001 / 2))
                                                       (sub_nonneg.mpr q13))) (sub_pos.mpr q14)) (add_pos (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ (999 / 2))
                                                       (sub_nonneg.mpr q15)) (mul_pos (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) < 1000) (sub_pos.mpr this))) (mul_nonneg (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) ≤ (1001 / 2))
                                                       (sub_nonneg.mpr q16))) (sub_pos.mpr q17))) + 500 * (mul_self_nonneg b) + (999 / 2000) * q18 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                  exact Classical.byContradiction q20))

theorem signal (x y z : V.Flag) (u : z.Within (-grain) grain) :
    d.hit x y ≤ 10^8 * e ((g.part q y i).see x) ((g.part q y i).see z) :=
  (k.hit_le q x y).trans (detect _ _ (u.map _))

theorem mass_low (x y : V.Flag) : d.hit x y ≤ (g.part q y i).obj.dim :=
  (k.hit_le q x y).trans (by
    (suffices qqq0 : ∀ (x12 : NSA.Obj.El (fixed ℝ)), ∀ (x13 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x12) → (Scale.Mod G x13) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
       (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (strip ≤ x12) (Classical.propDecidable (strip ≤ x12)) 1 0) 1) (@ite (NSA.Obj.El (fixed ℝ)) (-strip ≤ x12)
       (Classical.propDecidable (-strip ≤ x12)) 1 0)) 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have qq1 := @Stage.Eval.x G κ C (Sector.obj (Bins.part g q y i)) (Sector.see (Bins.part g q y i) x) (Sector.see (Bins.part g q y i) x) (stageOf (Sector.see (Bins.part g q y i) x) (Sector.see (Bins.part g q y i) x))
        have qq2 := @Stage.dim G κ C (Sector.obj (Bins.part g q y i)) (Sector.see (Bins.part g q y i) x) (Sector.see (Bins.part g q y i) x) (stageOf (Sector.see (Bins.part g q y i) x) (Sector.see (Bins.part g q y i) x))
        have qq3 := Stage.Val.add (Stage.Mark.dim (Stage.Eval.cut qq1 strip)) qq2
        have qq4 := Stage.Val.sub qq3 (Stage.Mark.dim (Stage.Eval.cut qq1 (-strip)))
        exact Stage.finish _ (Stage.le qq4 qq2) qqq0))
    intros; simp [strip]; split_ifs <;> (first
                                         | (set_option backward.isDefEq.respectTransparency false in
                                            have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 1) (1 + 1))) => have qq2 : ((1 + 1) : (NSA.Obj.El (fixed ℝ))) < (1 + 1) := ((not_le.mp qq1) :);
                                              (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                            exact Classical.byContradiction qq4)
                                         | (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qqi1 _ _ _ qqi2 qqi3
                                            have qq2 : (qqi1 : (NSA.Obj.El (fixed ℝ))) < (-(1000)⁻¹) := (not_le.mp qqi3)
                                            have qq3 := lt_irrefl _ (by linear_combination qqi2 + qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0)
                                            have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + 1) (1 + 0))) => qq3
                                            exact Classical.byContradiction qq4)
                                         | (set_option backward.isDefEq.respectTransparency false in
                                            have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 1) (1 + 1))) => have qq2 : ((1 + 1) : (NSA.Obj.El (fixed ℝ))) < (0 + 1) := ((not_le.mp qq1) :);
                                              (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                            exact Classical.byContradiction qq4)
                                         | (set_option backward.isDefEq.respectTransparency false in
                                            have qq4 := fun (qq1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (0 + 1) (1 + 0))) => have qq2 : ((1 + 0) : (NSA.Obj.El (fixed ℝ))) < (0 + 1) := ((not_le.mp qq1) :);
                                              (lt_irrefl _ (by linear_combination qq2 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                            exact Classical.byContradiction qq4)))

theorem mass_high (y z : V.Flag) (u : z.Within (-grain) grain) :
    (g.part q y i).obj.dim ≤ 10^10 * y.excess z (1/1000000) := by
  rw [Sector.dim_obj,k.lo,k.hi]
  have l := k.line q
  have : grain < 1/1000000 := by (set_option backward.isDefEq.respectTransparency false in
                                  have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                  let qq3 : (NSA.Obj.El (fixed ℝ)) := 1 / 1000000
                                  have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                  let qq7 := Tropic.Step.one qq6
                                  have qq9 := fun (qq4 : Tropic.Good qq6 false false qq7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq4)
                                  let qq10 := Tropic.Step.two qq6
                                  let qq11 := Q 509999970
                                  let qq12 := 1 / qq11
                                  have qq13 := Tropic.spot_intro qq6 ({ base := 10000003, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq7) (Tropic.fork qq6 1 (fun h => qq11) fun h => Tropic.Op.inv qq6 qq11)) (Tropic.fork qq6 4
                                    (Tropic.fork qq6 3 (fun h => qq12) fun h => Tropic.Op.inv qq6 1000000) (Tropic.fork qq6 5 (fun h => qq3) fun h => Tropic.Op.sub qq6 qq3 qq12)) }) 0 qq7 10000003 rfl rfl
                                  have qq14 := Tropic.Mag.ofUnit _ _ qq10 _ (Tropic.Mag.ofOne _ _ _ qq13)
                                  have qq16 := Tropic.Step.inv_good qq6 qq11 (Tropic.Op.inv qq6 qq11) rfl true true
                                  have qq19 := fun (qq15 : Tropic.Good qq6 false false qq11) => have qq17 := (Iff.mpr (@Tropic.Step.inv_good qq6 qq11 _ rfl _ _) qq15 :);
                                    (@Iff.mp (0 < qq11) (¬Tropic.Good qq6 true true qq11) (Tropic.Op.ltNot qq6 (Tropic.Step.zero qq6) qq11) (@And.left _ _ (@Q_large _)) (Iff.mp qq16 (Tropic.Step.of_zero _ _ true qq17)) :)
                                  have qq20 := Tropic.spot_intro qq6 ({ base := 10000003, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq7) (Tropic.fork qq6 1 (fun h => qq11) fun h => Tropic.Op.inv qq6 qq11)) (Tropic.fork qq6 4
                                    (Tropic.fork qq6 3 (fun h => qq12) fun h => Tropic.Op.inv qq6 1000000) (Tropic.fork qq6 5 (fun h => qq3) fun h => Tropic.Op.sub qq6 qq3 qq12)) }) 1 qq11 10000003 rfl rfl
                                  have qq21 := Tropic.spot_intro qq6 ({ base := 10000003, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq7) (Tropic.fork qq6 1 (fun h => qq11) fun h => Tropic.Op.inv qq6 qq11)) (Tropic.fork qq6 4
                                    (Tropic.fork qq6 3 (fun h => qq12) fun h => Tropic.Op.inv qq6 1000000) (Tropic.fork qq6 5 (fun h => qq3) fun h => Tropic.Op.sub qq6 qq3 qq12)) }) 2 (Tropic.Op.inv qq6 qq11) 10000003 rfl rfl
                                  have qq22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.inv qq6 qq11)
                                  have qq23 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ qq20 _ _ qq21 qq22 qq19)
                                  have qq25 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale qq6 _ qq12 _ (@Tropic.spot_intro qq6 _ 3 qq12 10000003 rfl rfl) _ _ qq21 1 1 (@Tropic.Op.scaleMul qq6 qq7 _ qq12 1 1 (@Tropic.Op.divRow qq6 qq7 qq11)
                                    (@Tropic.Op.oneRow qq6)))
                                  have qq26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ qq25 1000000) _ (@Tropic.Lin.rscale qq6 _ _ _ (@Tropic.spot_intro qq6 _ 4 _ 10000003 rfl rfl) qq7 _ qq13 1000000 1
                                    (@Tropic.Op.scaleInv qq6 _ 0 999999 (@Tropic.Op.castRow qq6 1000000)))
                                  have qq27 := Tropic.Op.scaleMul _ _ _ qq3 _ _ (Tropic.Op.divRow qq6 qq7 1000000) (Tropic.Op.oneRow qq6)
                                  have qq28 := Tropic.spot_intro qq6 ({ base := 10000003, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq7) (Tropic.fork qq6 1 (fun h => qq11) fun h => Tropic.Op.inv qq6 qq11)) (Tropic.fork qq6 4
                                    (Tropic.fork qq6 3 (fun h => qq12) fun h => Tropic.Op.inv qq6 1000000) (Tropic.fork qq6 5 (fun h => qq3) fun h => Tropic.Op.sub qq6 qq3 qq12)) }) 5 qq3 10000003 rfl rfl
                                  have qq29 := Tropic.spot_intro qq6 ({ base := 10000003, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq7) (Tropic.fork qq6 1 (fun h => qq11) fun h => Tropic.Op.inv qq6 qq11)) (Tropic.fork qq6 4
                                    (Tropic.fork qq6 3 (fun h => qq12) fun h => Tropic.Op.inv qq6 1000000) (Tropic.fork qq6 5 (fun h => qq3) fun h => Tropic.Op.sub qq6 qq3 qq12)) }) 4 (Tropic.Op.inv qq6 1000000) 10000003 rfl rfl
                                  have qq30 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ qq28 _ _ qq29 _ _ qq27) 1000000
                                  have qq31 := Tropic.Lin.rzPlus _ _ _ qq30 _ (@Tropic.Lin.rzTimes qq6 _ _ (@Tropic.Lin.radd qq6 _ _ _ (@Tropic.spot_intro qq6 _ 6 _ 10000003 rfl rfl) qq12 _
                                    (@Tropic.spot_intro qq6 _ 3 qq12 10000003 rfl rfl) qq3 _ qq28 (@Tropic.Op.subRow qq6 qq3 qq12)) 1000000)
                                  have qq32 := Tropic.Lin.ofZero _ _ true qq7 _ (Tropic.Lin.rzPlus _ _ _ qq26 _ qq31)
                                  have qq37 := Tropic.spot_intro qq6 ({ base := 10000003, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq7) (Tropic.fork qq6 1 (fun h => qq11) fun h => Tropic.Op.inv qq6 qq11)) (Tropic.fork qq6 4
                                    (Tropic.fork qq6 3 (fun h => qq12) fun h => Tropic.Op.inv qq6 1000000) (Tropic.fork qq6 5 (fun h => qq3) fun h => Tropic.Op.sub qq6 qq3 qq12)) }) 6 (Tropic.Op.sub qq6 qq3 qq12) 10000003 rfl rfl
                                  have qq46 := @Iff.mp _ (¬Tropic.Cmp qq6 qq10 qq11 qq7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                  have qq47 := Tropic.checked qq6 ({ base := 10000003, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq7) (Tropic.fork qq6 1 (fun h => qq11) fun h => Tropic.Op.inv qq6 qq11)) (Tropic.fork qq6 4
                                    (Tropic.fork qq6 3 (fun h => qq12) fun h => Tropic.Op.inv qq6 1000000) (Tropic.fork qq6 5 (fun h => qq3) fun h => Tropic.Op.sub qq6 qq3 qq12)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 10000003 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10000003 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10000003 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10000003 1)) (Tropic.Pack.spot (Nat.pow 10000003 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10000003 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 10000003 0))))))) 10000003 rfl rfl
                                  have qq49 := fun (qq1 : ¬grain < qq3) => have qq35 := (fun (qq33 : ¬Tropic.Op.le qq6 qq3 qq12) => qq1 (@Iff.mpr _ _ (@Tropic.Op.ltNot qq6 qq12 qq3) qq33) :); have qq36 := (@Iff.mp _
                                    (Tropic.Good qq6 true true (Tropic.Op.sub qq6 qq3 qq12)) (Tropic.Op.leSub qq6 qq3 qq12) (Classical.byContradiction qq35) :); have qq38 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 10000003 6))) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq37 qq36) 1000000 :); have qq42 := (fun (qq24 : ¬Tropic.Cmp qq6 qq10 qq7 (Tropic.Op.inv qq6 qq11)) => have qq39 := (Tropic.Lin.times _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10000003 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq21 qq24) 1000000 :); have qq40 := (Tropic.Lin.plus _ _ _ _ _ qq32 _
                                    (Tropic.Lin.plus _ _ _ _ _ qq39 _ qq38) :); (Tropic.Lin.finish qq6 ({ base := 10000003, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq7) (Tropic.fork qq6 1 (fun h => qq11) fun h =>
                                                                                                            Tropic.Op.inv qq6 qq11)) (Tropic.fork qq6 4 (Tropic.fork qq6 3 (fun h => qq12) fun h => Tropic.Op.inv qq6 1000000)
                                    (Tropic.fork qq6 5 (fun h => qq3) fun h => Tropic.Op.sub qq6 qq3 qq12)) }) true qq7 true (Tropic.Pack.spot (Nat.pow 10000003 0)) qq13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10000003 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 10000003 2)) 1)))) 1000000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10000003 4)) 1000000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 10000003 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10000003 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 10000003 4)) 1))) 1000000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10000003 6)) (Tropic.Pack.spot (Nat.pow 10000003 3))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 10000003 5)))) 1000000))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10000003 2))) 1000000) (Tropic.Pack.times (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 10000003 6))) 1000000))) qq40 0 (@Tropic.checked qq6 _ _ 10000003 rfl rfl) (Tropic.Step.pos_one qq6) :) :); have qq43 := (Tropic.Mag.weak _ _ _ _ _ _ qq13 _ _ qq21
                                    (Classical.byContradiction qq42) qq9 (Tropic.Mag.rootMark qq6 qq10) :); have qq44 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq10 _ qq23) _ qq43 :); have qq45 := (Tropic.Mag.plus _ _ _ _
                                    (Tropic.Mag.times _ _ _ _ qq14 2) _ qq44 :); have qq48 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq13 _ _ qq20 qq46 qq9 _ qq45 qq47 :); (Tropic.Mag.finish _ _ qq48 :)
                                  exact Classical.byContradiction qq49)
  cases d <;> simp only [Side.start] at * <;>
    unfold Flag.excess <;> (first
                            | (suffices qqq0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (x18 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G x18) → (-grain ≤ x18 ∧ x18 ≤ grain) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (Bins.line g q 0 ≤ x) (Classical.propDecidable (Bins.line g q 0 ≤ x)) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) False (Classical.propDecidable False) 1 0)) (10 ^ 10 * (max (x + -(1 / 1000000) - x18) 0 ^ 2 + max (x18 + -(1 / 1000000) - x) 0 ^ 2)) from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have qq1 := Stage.Eval.cut (@Stage.Eval.x G κ C V y z (stageOf y z)) (Bins.line g q 0)
                                  have qq2 := Stage.Mark.dim (@Stage.Mark.bot G κ C V y z (stageOf y z))
                                  have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                  have qq4 := Stage.Scalar.neg (@Stage.scalar_default G (1 / 1000000))
                                  have qq5 := Stage.Eval.tail (@Stage.Eval.x G κ C V y z (stageOf y z)) (@Stage.Eval.y G κ C V y z (stageOf y z)) qq4
                                  have qq6 := Stage.Eval.tail (@Stage.Eval.y G κ C V y z (stageOf y z)) (@Stage.Eval.x G κ C V y z (stageOf y z)) qq4
                                  have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                  have qq8 := Stage.Val.mul_l (Stage.Val.add qq5 qq6) (Stage.Scalar.pow (@Stage.scalar_default G 10) 10)
                                  have qq9 := Stage.le (Stage.Val.sub (Stage.Mark.dim qq1) qq2) qq8
                                  have qq10 := Stage.usingHyp _ qq9 (@Stage.Two.hyp G κ C V y z _ _ _ (@Stage.Eval.within_iff G κ C V y z _ z _ (@Stage.Eval.y G κ C V y z (stageOf y z)) _ _)) u
                                  have qq11 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (x29 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G x29) → (-grain ≤ x29 ∧ x29 ≤ grain) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El
                                    (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (if Bins.line g q 0 ≤ x then 1 else 0) (@ite (NSA.Obj.El (fixed ℝ)) False (Classical.propDecidable False) 1 0)) (@HMul.hMul (NSA.Obj.El
                                    (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 10) 10) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                                    (NSA.Obj.El (fixed ℝ)) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                                    (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ x (@Neg.neg (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 1000000)))) x29) 0) 2) (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ
                                    (NSA.Obj.El (fixed ℝ)) _ (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                                    (NSA.Obj.El (fixed ℝ)) _ x29 (@Neg.neg (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 1000000)))) x) 0) 2)))) qqq0
                                  exact Stage.finish _ qq10 qq11))
                            | (suffices qqq0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (x18 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G x18) → (-grain ≤ x18 ∧ x18 ≤ grain) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) True (Classical.propDecidable True) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) (Bins.line g q 0 ≤ x) (Classical.propDecidable (Bins.line g q 0 ≤ x)) 1 0)) (10 ^ 10 * (max (x + -(1 / 1000000) - x18) 0 ^ 2 + max (x18 + -(1 / 1000000) - x) 0 ^ 2)) from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have qq1 := Stage.Mark.dim (@Stage.Mark.top G κ C V y z (stageOf y z))
                                  have qq2 := Stage.Eval.cut (@Stage.Eval.x G κ C V y z (stageOf y z)) (Bins.line g q 0)
                                  have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                  have qq4 := Stage.Scalar.neg (@Stage.scalar_default G (1 / 1000000))
                                  have qq5 := Stage.Eval.tail (@Stage.Eval.x G κ C V y z (stageOf y z)) (@Stage.Eval.y G κ C V y z (stageOf y z)) qq4
                                  have qq6 := Stage.Eval.tail (@Stage.Eval.y G κ C V y z (stageOf y z)) (@Stage.Eval.x G κ C V y z (stageOf y z)) qq4
                                  have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                  have qq8 := Stage.Val.mul_l (Stage.Val.add qq5 qq6) (Stage.Scalar.pow (@Stage.scalar_default G 10) 10)
                                  have qq9 := Stage.le (Stage.Val.sub qq1 (Stage.Mark.dim qq2)) qq8
                                  have qq10 := Stage.usingHyp _ qq9 (@Stage.Two.hyp G κ C V y z _ _ _ (@Stage.Eval.within_iff G κ C V y z _ z _ (@Stage.Eval.y G κ C V y z (stageOf y z)) _ _)) u
                                  have qq11 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (x29 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G x29) → (-grain ≤ x29 ∧ x29 ≤ grain) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El
                                    (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) True (Classical.propDecidable True) 1 0) (if Bins.line g q 0 ≤ x then 1 else 0)) (@HMul.hMul (NSA.Obj.El (fixed ℝ))
                                    (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 10) 10) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                    (fixed ℝ)) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd
                                    (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ x (@Neg.neg (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 1000000)))) x29) 0) 2) (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El
                                    (fixed ℝ)) _ (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                    (fixed ℝ)) _ x29 (@Neg.neg (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 1000000)))) x) 0) 2)))) qqq0
                                  exact Stage.finish _ qq10 qq11))) <;> intros <;> simp <;> split_ifs <;> (first
                                                                                                           | (set_option backward.isDefEq.respectTransparency false in
                                                                                                              rename_i qqi1 qqi2 _ _ qqi3 qqi4
                                                                                                              let qq2 := fixed ℝ
                                                                                                              have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                                              have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                                                              let qq5 := qqi1 + -(1000000)⁻¹ - qqi2
                                                                                                              let qq6 := max qq5 0
                                                                                                              let qq7 := max (qqi2 + -(1000000)⁻¹ - qqi1) 0
                                                                                                              have qq8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                              let qq9 : (Cash.Proof.Setup (NSA.Obj.El qq2)) := { f := instFieldHy, o := instLinearOrderHy, h := qq8 }
                                                                                                              let qq10 := Cash.Proof.pre qqi2 1 Cash.Proof.eps
                                                                                                              have qq11 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qqi2) qq11
                                                                                                              let qq13 := Cash.Proof.pre grain 1 Cash.Proof.eps
                                                                                                              let qq14 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
                                                                                                              let qq15 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq10
                                                                                                              have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 grain) qq12 (@Cash.Proof.ajs
                                                                                                                (NSA.Obj.El qq2) qq9 qq14 qq15)
                                                                                                              have qq17 := @Cash.Proof.certify _ qq9 Cash.Proof.Kind.ge _ _ _ qq16 (And.right qqi3)
                                                                                                              let qq18 := Bins.line g q 0
                                                                                                              let qq19 := Cash.Proof.pre qq18 1 Cash.Proof.eps
                                                                                                              have qq20 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qq18) qq20
                                                                                                              let qq22 := Cash.Proof.pre qqi1 1 Cash.Proof.eps
                                                                                                              let qq23 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq22
                                                                                                              let qq24 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq19
                                                                                                              have qq25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qqi1) qq21 (@Cash.Proof.ajs
                                                                                                                (NSA.Obj.El qq2) qq9 qq23 qq24)
                                                                                                              have qq26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq25 qqi4
                                                                                                              have qq27 := Cash.Proof.preR qqi1 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10)
                                                                                                              have qq28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq27 rfl
                                                                                                              have qq29 := Cash.Proof.preR qq18 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10)
                                                                                                              have qq30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq29 rfl
                                                                                                              let qq31 := Cash.Proof.pre qq18 1 qq10
                                                                                                              let qq32 := Cash.Proof.pre qqi1 1 qq10
                                                                                                              have qq33 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq31) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq32)
                                                                                                              have qq34 := Cash.Proof.preR qqi1 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq13)
                                                                                                              have qq35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq34 rfl
                                                                                                              have qq36 := Cash.Proof.preR qq18 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq13)
                                                                                                              have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq36 rfl
                                                                                                              let qq38 := Cash.Proof.pre qq18 1 qq13
                                                                                                              let qq39 := Cash.Proof.pre qqi1 1 qq13
                                                                                                              have qq40 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq38) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq39)
                                                                                                              have qq41 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq30 qq28 qq33) (Cash.Proof.mulR _ _ _ _ _ _ qq37 qq35 qq40)
                                                                                                                (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                                                                                              have qq42 := @Cash.Rules.div_rule (NSA.Obj.El qq2) qq9 1 1000000
                                                                                                              have qq43 := @Cash.Proof.epsL (NSA.Obj.El qq2) qq9 Cash.Proof.eps
                                                                                                              have qq44 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq43 rfl
                                                                                                              have qq45 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (NSA.Obj.El qq2) qq9 1000000) qq44
                                                                                                              have qq46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq43 rfl
                                                                                                              have qq47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne (NSA.Obj.El qq2) qq9) qq45 qq46
                                                                                                              have qq48 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 grain) qq48
                                                                                                              let qq50 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq13
                                                                                                              have qq51 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨1, 0, 999999⟩ Cash.Proof.eps) qq50
                                                                                                              have qq52 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq42 qq47) qq49 qq51
                                                                                                              have qq53 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq52 this
                                                                                                              have qq54 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨1, 0, 4999⟩) rfl
                                                                                                              have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1, 0, 4999⟩) (⟨1, 0, 4999999999⟩) qq43 rfl
                                                                                                              have qq56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4999⟩) (⟨0, 1, 4999⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq13) rfl
                                                                                                              let qq57 := Cash.Proof.leaf ⟨0, 1, 4999⟩ qq13
                                                                                                              have qq58 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨1, 0, 4999999999⟩ Cash.Proof.eps) qq57
                                                                                                              have qq59 := Cash.Proof.hmul _ _ _ _ _ qq53 qq54 (Cash.Proof.mulL _ _ _ _ _ _ qq55 qq56 qq58)
                                                                                                              have qq60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq43 rfl
                                                                                                              have qq61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10000, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq19) rfl
                                                                                                              have qq62 := Cash.Proof.mulR _ _ _ _ _ _ qq60 qq61 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq63 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq19) rfl
                                                                                                              have qq64 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨0, 10000, 0⟩) (⟨100000000, 0, 0⟩) (Cash.Proof.preB qq18 _ _ _ 1 1 qq43) rfl
                                                                                                              have qq65 := Cash.Proof.mulR _ _ _ _ _ _ qq63 qq64 (@Cash.Proof.ajs _ _ _ _)
                                                                                                              have qq66 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq19 (⟨0, 10000, 0⟩) (⟨0, 10000, 0⟩) (⟨0, 20000, 0⟩) rfl
                                                                                                              let qq67 : (NSA.Obj.El qq2) := Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps
                                                                                                              let qq68 := Cash.Proof.pre qq18 2 Cash.Proof.eps
                                                                                                              let qq69 := Cash.Proof.leaf ⟨100000000, 0, 0⟩ qq68
                                                                                                              have qq70 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq67 qq69) (Cash.Proof.leaf ⟨0, 20000, 0⟩ qq19)
                                                                                                              have qq71 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq67 qq69) qq66 qq70
                                                                                                              have qq72 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq62 qq65 qq71)
                                                                                                              have qq73 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨1, 0, 199999999⟩) rfl
                                                                                                              have qq74 := Cash.Proof.mLeaf _ _ _ (⟨0, 20000, 0⟩) (⟨1, 0, 199999999⟩) (⟨0, 1, 9999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq19) rfl
                                                                                                              have qq75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 199999999⟩) (⟨1, 0, 199999999⟩) qq43 rfl
                                                                                                              have qq76 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 199999999⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq68) rfl
                                                                                                              have qq77 := Cash.Proof.mulL _ _ _ _ _ _ qq75 qq76 (@Cash.Proof.aj _ _ _ _)
                                                                                                              let qq78 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq68
                                                                                                              let qq79 := Cash.Proof.leaf ⟨0, 1, 9999⟩ qq19
                                                                                                              have qq80 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 199999999⟩ Cash.Proof.eps) qq78) qq79
                                                                                                              have qq81 := Cash.Proof.hmul _ _ _ _ _ qq72 qq73 (Cash.Proof.mulL _ _ _ _ _ _ qq77 qq74 qq80)
                                                                                                              have qq82 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨1, 0, 4999999999⟩) (⟨1, 0, 199999999⟩)
                                                                                                                (⟨13, 0, 2499999999⟩) rfl
                                                                                                              have qq83 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨13, 0, 2499999999⟩ Cash.Proof.eps) qq78
                                                                                                              let qq84 := Cash.Proof.node (Cash.Proof.leaf ⟨13, 0, 2499999999⟩ Cash.Proof.eps) qq78
                                                                                                              have qq85 := @Cash.Proof.right0 (NSA.Obj.El qq2) _ (Cash.Proof.leaf ⟨1, 0, 199999999⟩ Cash.Proof.eps) qq78 (Cash.Proof.leaf
                                                                                                                ⟨1, 0, 4999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨13, 0, 2499999999⟩ Cash.Proof.eps) qq84 qq82 qq83
                                                                                                              have qq86 := Cash.Proof.right0 _ _ _ _ _ qq85 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq84 qq79)
                                                                                                              have qq87 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq84 qq79) qq57
                                                                                                              have qq88 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq59 qq81 (Cash.Proof.left0 _ _ _ _ _ qq86 qq87)
                                                                                                              have qq89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qq18 _ _ _ 1 1 qq43) rfl
                                                                                                              have qq90 := Cash.Proof.preL qq18 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq22)
                                                                                                              have qq91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq90 rfl
                                                                                                              let qq92 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq68
                                                                                                              let qq93 := Cash.Proof.pre qq18 1 qq22
                                                                                                              let qq94 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq93
                                                                                                              have qq95 := Cash.Proof.mulR _ _ _ _ _ _ qq89 qq91 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq92 qq94)
                                                                                                              have qq96 := Cash.Proof.preR qq18 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq22)
                                                                                                              have qq97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq96 rfl
                                                                                                              have qq98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qqi1 _ _ _ 1 1 qq43) rfl
                                                                                                              let qq99 := Cash.Proof.pre qqi1 2 Cash.Proof.eps
                                                                                                              let qq100 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq99
                                                                                                              let qq101 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq19
                                                                                                              have qq102 := @Cash.Proof.mulR (NSA.Obj.El qq2) _ qq101 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq22) (Cash.Proof.leaf
                                                                                                                ⟨0, 1, 0⟩ qq22) qq94 qq100 (Cash.Proof.node qq100 qq94) qq97 qq98 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq94 qq100)
                                                                                                              have qq103 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq93 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                              have qq104 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq92 qq100) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq93)
                                                                                                              have qq105 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq92 qq100) qq103 qq104
                                                                                                              have qq106 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq95 qq102 qq105)
                                                                                                              have qq107 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨1, 0, 1⟩) rfl
                                                                                                              have qq108 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq93)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              have qq109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq68) rfl
                                                                                                              have qq110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq99) rfl
                                                                                                              let qq111 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq99
                                                                                                              have qq112 := Cash.Proof.mulL _ _ _ _ _ _ qq109 qq110 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq78 qq111)
                                                                                                              have qq113 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq78 qq111) qq94
                                                                                                              have qq114 := Cash.Proof.hmul _ _ _ _ _ qq106 qq107 (Cash.Proof.mulL _ _ _ _ _ _ qq112 qq108 qq113)
                                                                                                              have qq115 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat (NSA.Obj.El qq2) qq9 10)
                                                                                                              have qq116 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq43 rfl
                                                                                                              have qq117 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) qq43 rfl
                                                                                                              have qq118 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq115 qq116) qq117
                                                                                                              have qq119 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) qq43 rfl
                                                                                                              have qq120 := Cash.Proof.powSucc _ _ _ _ _ qq118 (@Cash.Proof.normNat (NSA.Obj.El qq2) qq9 10) qq119
                                                                                                              have qq121 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) qq43 rfl
                                                                                                              have qq122 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qq6)
                                                                                                              have qq123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qq6 _ _ _ 1 1 qq43) rfl
                                                                                                              have qq124 := @Cash.Proof.normPowOne (NSA.Obj.El qq2) _ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 1 Cash.Proof.eps))
                                                                                                                (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qq7)
                                                                                                              have qq125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qq7 _ _ _ 1 1 qq43) (@Eq.refl Bool true)
                                                                                                              let qq126 := Cash.Proof.pre qq6 2 Cash.Proof.eps
                                                                                                              let qq127 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq126
                                                                                                              let qq128 := Cash.Proof.pre qq7 2 Cash.Proof.eps
                                                                                                              have qq129 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq127 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq128)
                                                                                                              have qq130 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq122 qq123)
                                                                                                                (Cash.Proof.powDouble _ _ _ _ qq124 qq125) qq129
                                                                                                              have qq131 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL
                                                                                                                (NSA.Obj.El qq2) qq9 qq128) (@Eq.refl Bool true)
                                                                                                              have qq132 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL
                                                                                                                (NSA.Obj.El qq2) qq9 qq126) (@Eq.refl Bool true)
                                                                                                              have qq133 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨10000000000, 0, 0⟩ qq128) (Cash.Proof.leaf
                                                                                                                ⟨10000000000, 0, 0⟩ qq126)
                                                                                                              have qq134 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq120 qq121) qq130
                                                                                                                (Cash.Proof.mulR _ _ _ _ _ _ qq131 qq132 qq133)
                                                                                                              have qq135 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq128 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                                                                                              have qq136 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq126 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                                                                                              have qq137 := @Cash.Proof.azl (NSA.Obj.El qq2) qq9 Cash.Proof.z
                                                                                                              have qq138 := @Cash.Proof.both (NSA.Obj.El qq2) _ (Cash.Proof.leaf ⟨10000000000, 0, 0⟩ qq128) (Cash.Proof.leaf
                                                                                                                ⟨10000000000, 0, 0⟩ qq126) (Cash.Proof.leaf ⟨0, 10000000000, 0⟩ qq128) (Cash.Proof.leaf
                                                                                                                ⟨0, 10000000000, 0⟩ qq126) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq135 qq136 qq137
                                                                                                              have qq139 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (NSA.Obj.El qq2) qq9) (Cash.Proof.normNeg _ _ _ qq134 qq138)
                                                                                                                (@Cash.Proof.right0 _ _ _ _ qq67 _ _ (@Cash.Proof.aj _ _ qq67 _) (@Cash.Proof.aj _ _ _ _))
                                                                                                              have qq141 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨9401, 0, 1999999999999⟩) rfl
                                                                                                              have qq142 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨9401, 0, 1999999999999⟩) (⟨0, 9401, 199⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq126) (@Eq.refl Bool true)
                                                                                                              have qq143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9401, 0, 1999999999999⟩) (⟨9401, 0, 1999999999999⟩) qq43 rfl
                                                                                                              have qq144 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨9401, 0, 1999999999999⟩) (⟨0, 9401, 199⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq128) (@Eq.refl Bool true)
                                                                                                              let qq145 := Cash.Proof.leaf ⟨0, 9401, 199⟩ qq128
                                                                                                              have qq146 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨9401, 0, 1999999999999⟩ Cash.Proof.eps) qq145
                                                                                                              let qq147 := Cash.Proof.leaf ⟨0, 9401, 199⟩ qq126
                                                                                                              have qq148 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node (Cash.Proof.leaf
                                                                                                                ⟨9401, 0, 1999999999999⟩ Cash.Proof.eps) qq145) qq147
                                                                                                              have qq149 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq143 qq144 qq146) qq142 qq148
                                                                                                              have qq150 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                                                                              have qq151 := @Cash.Rules.div_rule (NSA.Obj.El qq2) qq9 1 10000
                                                                                                              have qq152 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) qq43 rfl
                                                                                                              have qq153 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (NSA.Obj.El qq2) qq9 10000) qq152
                                                                                                              have qq154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) qq43 rfl
                                                                                                              have qq155 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne (NSA.Obj.El qq2) qq9) qq153 qq154
                                                                                                              have qq156 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) rfl
                                                                                                              have qq157 := Cash.Proof.normNeg _ _ _ (Eq.trans qq151 qq155) qq156
                                                                                                              have qq158 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq101 (Cash.Proof.leaf ⟨0, 1, 9999⟩ Cash.Proof.eps)
                                                                                                              have qq159 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qq18) qq157 qq158
                                                                                                              have qq160 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq159 (And.left l)
                                                                                                              have qq161 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨99, 0, 999999⟩) rfl
                                                                                                              have qq162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999⟩) (⟨99, 0, 999999⟩) (⟨0, 99, 9999999999⟩) qq43 rfl
                                                                                                              have qq163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 999999⟩) (⟨99, 0, 999999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq19) rfl
                                                                                                              have qq164 := Cash.Proof.mulL _ _ _ _ _ _ qq162 qq163 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq165 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨9401, 0, 1999999999999⟩) (⟨0, 99, 9999999999⟩)
                                                                                                                (⟨0, 10399, 1999999999999⟩) rfl
                                                                                                              let qq166 := Cash.Proof.leaf ⟨99, 0, 999999⟩ qq19
                                                                                                              let qq167 : (NSA.Obj.El qq2) := Cash.Proof.leaf ⟨0, 10399, 1999999999999⟩ Cash.Proof.eps
                                                                                                              let qq168 := Cash.Proof.node qq145 qq166
                                                                                                              have qq169 := Cash.Proof.both _ _ _ _ _ _ _ qq165 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq145 qq166) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq167 qq168)
                                                                                                              have qq170 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq167 qq168) qq147
                                                                                                              let qq172 := Cash.Proof.node qq167 qq78
                                                                                                              have qq173 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq78 qq167) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq172 qq168)
                                                                                                              let qq174 := Cash.Proof.node qq172 qq168
                                                                                                              let qq175 := Cash.Proof.node qq147 qq111
                                                                                                              have qq176 := Cash.Proof.both _ _ _ _ _ _ _ qq173 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq111 qq147) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq174 qq175)
                                                                                                              have qq177 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq174 qq175) qq94
                                                                                                              have qq179 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨13, 0, 2499999999⟩) (⟨0, 10399, 1999999999999⟩)
                                                                                                                (⟨1, 0, 1999999999999⟩) rfl
                                                                                                              have qq180 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq68 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              have qq181 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨1, 0, 1999999999999⟩ Cash.Proof.eps) qq92
                                                                                                              have qq182 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq19 (⟨0, 1, 9999⟩) (⟨99, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
                                                                                                              let qq183 := Cash.Proof.leaf ⟨0, 1, 999999⟩ qq19
                                                                                                              have qq184 := Cash.Proof.right1 _ _ _ _ _ qq182 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq145 qq183)
                                                                                                              let qq185 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1999999999999⟩ Cash.Proof.eps) qq92
                                                                                                              let qq186 := Cash.Proof.node qq145 qq183
                                                                                                              have qq187 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq179 qq180 qq181) qq184 (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq185 qq186)
                                                                                                              let qq188 := Cash.Proof.node qq185 qq186
                                                                                                              have qq189 := Cash.Proof.right0 _ _ _ _ _ qq187 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq188 qq175)
                                                                                                              have qq190 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq188 qq175) (Cash.Proof.node qq94 qq57)
                                                                                                              have qq191 := Cash.Proof.both _ _ _ _ _ _ _ qq189 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq57 qq94) qq190
                                                                                                              have qq193 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨50, 0, 0⟩) rfl
                                                                                                              have qq194 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq13) rfl
                                                                                                              let qq196 := Cash.Proof.leaf ⟨0, 50, 0⟩ qq10
                                                                                                              have qq197 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq196 (Cash.Proof.leaf ⟨50, 0, 0⟩ qq13)
                                                                                                              have qq198 := Cash.Proof.hmul _ _ _ _ _ qq17 qq193 (Cash.Proof.mulL _ _ _ _ _ _ qq194 qq195 qq197)
                                                                                                              let qq199 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 9999⟩ Cash.Proof.eps) qq101
                                                                                                              have qq200 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq199 qq196) (Cash.Proof.leaf ⟨50, 0, 0⟩ qq13)
                                                                                                              have qq201 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq196 qq199) qq200
                                                                                                              have qq202 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq198 qq160 qq201
                                                                                                              have qq203 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              let qq204 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
                                                                                                              have qq205 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qqi2) (Cash.Proof.normNeg _ _ _ qq49 qq203)
                                                                                                                (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq204 qq14)
                                                                                                              have qq206 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq205 (And.left qqi3)
                                                                                                              have qq207 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨49, 0, 0⟩) rfl
                                                                                                              have qq208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49, 0, 0⟩) (⟨49, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49, 0, 0⟩) (⟨49, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq13) rfl
                                                                                                              have qq210 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨49, 0, 0⟩ qq10) (Cash.Proof.leaf ⟨49, 0, 0⟩ qq13)
                                                                                                              have qq211 := Cash.Proof.hmul _ _ _ _ _ qq206 qq207 (Cash.Proof.mulL _ _ _ _ _ _ qq208 qq209 qq210)
                                                                                                              have qq212 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq13 (⟨50, 0, 0⟩) (⟨49, 0, 0⟩) (⟨99, 0, 0⟩) rfl
                                                                                                              have qq213 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨0, 50, 0⟩) (⟨49, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq214 := @Cash.Proof.left1 (NSA.Obj.El qq2) _ qq199 qq196 (Cash.Proof.leaf ⟨49, 0, 0⟩ qq10) qq15
                                                                                                                (Cash.Proof.node qq199 qq15) qq213 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq199 qq15)
                                                                                                              have qq215 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq199 qq15) (Cash.Proof.leaf ⟨99, 0, 0⟩ qq13)
                                                                                                              have qq216 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq202 qq211
                                                                                                                (Cash.Proof.both _ _ _ _ _ _ _ qq214 qq212 qq215)
                                                                                                              have qq217 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
                                                                                                              have qq218 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq23 (Cash.Proof.leaf ⟨0, 1, 999999⟩ Cash.Proof.eps)
                                                                                                              have qq219 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qqi1)
                                                                                                                (Cash.Proof.normNeg _ _ _ qq45 qq217) qq218
                                                                                                              have qq220 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨0, 1, 999999⟩ Cash.Proof.eps) qq15
                                                                                                              let qq221 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 999999⟩ Cash.Proof.eps) qq15
                                                                                                              have qq222 := Cash.Proof.left0 _ _ _ _ _ qq220 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq221 qq23)
                                                                                                              have qq223 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                                                              have qq224 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              have qq225 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq226 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq223 qq224 qq137) qq225 qq137
                                                                                                              have qq227 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq219 qq12 qq222) qq226
                                                                                                              have qq228 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qq6) qq227 (@Cash.Proof.right1 _ _ _ _ _ _ _
                                                                                                                (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                                                                                              have qq229 := And.left (@Cash.Rules.max_rule (NSA.Obj.El qq2) qq9 qq5 0)
                                                                                                              have qq230 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq228 qq229
                                                                                                              have qq231 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨99, 0, 0⟩) rfl
                                                                                                              have qq232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨99, 0, 0⟩) (⟨99, 0, 999999⟩) qq43 rfl
                                                                                                              have qq233 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 0⟩) (⟨0, 99, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq13) rfl
                                                                                                              let qq234 := Cash.Proof.leaf ⟨0, 99, 0⟩ qq13
                                                                                                              have qq235 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨99, 0, 999999⟩ Cash.Proof.eps) qq234
                                                                                                              have qq236 := Cash.Proof.hmul _ _ _ _ _ qq53 qq231 (Cash.Proof.mulL _ _ _ _ _ _ qq232 qq233 qq235)
                                                                                                              have qq237 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq24 (Cash.Proof.leaf ⟨99, 0, 999999⟩ Cash.Proof.eps)
                                                                                                              have qq238 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 999999⟩ Cash.Proof.eps) qq24)
                                                                                                                (Cash.Proof.node qq23 qq234)
                                                                                                              have qq239 := Cash.Proof.both _ _ _ _ _ _ _ qq237 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq23 qq234) qq238
                                                                                                              have qq240 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq26 qq236 qq239
                                                                                                              have qq241 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨99, 0, 999999⟩) (⟨1, 0, 9999⟩) rfl
                                                                                                              have qq242 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨1, 0, 9999⟩ Cash.Proof.eps) qq24
                                                                                                              let qq243 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9999⟩ Cash.Proof.eps) qq24
                                                                                                              have qq244 := @Cash.Proof.right0 (NSA.Obj.El qq2) _ (Cash.Proof.leaf ⟨99, 0, 999999⟩ Cash.Proof.eps) qq24 (Cash.Proof.leaf
                                                                                                                ⟨1, 0, 999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9999⟩ Cash.Proof.eps) qq243 qq241 qq242
                                                                                                              have qq245 := Cash.Proof.left0 _ _ _ _ _ qq244 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq243 qq204)
                                                                                                              have qq246 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              have qq247 := Cash.Proof.right0 _ _ _ _ _ qq246 (@Cash.Proof.azl (NSA.Obj.El qq2) qq9 qq234)
                                                                                                              let qq248 := Cash.Proof.pre qq6 1 Cash.Proof.eps
                                                                                                              let qq249 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq248
                                                                                                              have qq250 := Cash.Proof.left1 _ _ _ _ _ qq247 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq249 qq234)
                                                                                                              have qq251 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq243 qq204) (Cash.Proof.node qq249 qq234)
                                                                                                              have qq252 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq230 qq240 (Cash.Proof.both _ _ _ _ _ _ _ qq245 qq250 qq251)
                                                                                                              have qq253 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨0, 1, 9999⟩) (⟨1, 0, 9999⟩) rfl
                                                                                                              have qq254 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq199 qq15 qq243 qq204 Cash.Proof.z Cash.Proof.z Cash.Proof.z
                                                                                                                (Cash.Proof.both _ _ _ _ _ _ _ qq253 qq20 qq137) qq224 qq137
                                                                                                              have qq255 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq13 (⟨99, 0, 0⟩) (⟨0, 99, 0⟩) rfl
                                                                                                              have qq256 := @Cash.Proof.right1 (NSA.Obj.El qq2) _ qq249 qq234 (Cash.Proof.leaf ⟨99, 0, 0⟩ qq13) Cash.Proof.z qq249 qq255
                                                                                                                (@Cash.Proof.azr (NSA.Obj.El qq2) qq9 qq249)
                                                                                                              have qq257 := @Cash.Proof.both (NSA.Obj.El qq2) _ (Cash.Proof.node qq199 qq15) (Cash.Proof.leaf ⟨99, 0, 0⟩ qq13)
                                                                                                                (Cash.Proof.node qq243 qq204) (Cash.Proof.node qq249 qq234) Cash.Proof.z qq249 qq249 qq254 qq256 (@Cash.Proof.azl
                                                                                                                (NSA.Obj.El qq2) qq9 qq249)
                                                                                                              have qq258 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq216 qq252 qq257
                                                                                                              have qq259 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq258 qq258 qq123
                                                                                                              have qq260 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨9301, 0, 199⟩) rfl
                                                                                                              have qq261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9301, 0, 199⟩) (⟨9301, 0, 199⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq126) rfl
                                                                                                              have qq262 := @Cash.Proof.hmul (NSA.Obj.El qq2) _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt qq127 (Cash.Proof.leaf
                                                                                                                ⟨9301, 0, 199⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨9301, 0, 199⟩ qq126) qq259 qq260 qq261
                                                                                                              have qq263 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 4999⟩) rfl
                                                                                                              have qq264 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans qq151 qq155) (Eq.trans qq151 qq155) qq263
                                                                                                              have qq265 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨1, 0, 4999⟩ Cash.Proof.eps) qq24
                                                                                                              have qq266 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq264 qq21 qq265) (And.right l)
                                                                                                              have qq267 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨5000, 0, 0⟩) rfl
                                                                                                              have qq268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4999⟩) (⟨5000, 0, 0⟩) (⟨1, 0, 0⟩) qq43 rfl
                                                                                                              have qq269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5000, 0, 0⟩) (⟨0, 5000, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq19) rfl
                                                                                                              have qq270 := Cash.Proof.mulL _ _ _ _ _ _ qq268 qq269 (@Cash.Proof.aj _ _ qq67 _)
                                                                                                              have qq271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq272 := Cash.Proof.preL qq18 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq10)
                                                                                                              have qq273 := Cash.Proof.mLeaf _ _ _ (⟨0, 5000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5000, 0⟩) qq272 rfl
                                                                                                              have qq274 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq204 (Cash.Proof.leaf ⟨0, 5000, 0⟩ qq31)
                                                                                                              have qq275 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq13) rfl
                                                                                                              have qq276 := Cash.Proof.preL qq18 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq13)
                                                                                                              have qq277 := Cash.Proof.mLeaf _ _ _ (⟨0, 5000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5000, 0⟩) qq276 rfl
                                                                                                              have qq278 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq14 (Cash.Proof.leaf ⟨0, 5000, 0⟩ qq38)
                                                                                                              have qq279 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq271 qq273 qq274)
                                                                                                                (Cash.Proof.mulL _ _ _ _ _ _ qq275 qq277 qq278) (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq280 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq266 qq267 qq270) qq206 qq279
                                                                                                              have qq281 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨1, 0, 9999⟩) rfl
                                                                                                              have qq282 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq283 := Cash.Proof.mLeaf _ _ _ (⟨0, 5000, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq31)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              let qq284 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq31
                                                                                                              have qq285 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨1, 0, 9999⟩ qq10) qq284
                                                                                                              have qq286 := Cash.Proof.mLeaf _ _ _ (⟨0, 5000, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq38)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              have qq287 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq13) rfl
                                                                                                              let qq288 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq38
                                                                                                              have qq289 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq288 (Cash.Proof.leaf ⟨1, 0, 9999⟩ qq13)
                                                                                                              have qq290 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9999⟩ qq10) qq284)
                                                                                                                (Cash.Proof.node qq288 (Cash.Proof.leaf ⟨1, 0, 9999⟩ qq13))
                                                                                                              have qq291 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq282 qq283 qq285)
                                                                                                                (Cash.Proof.mulL _ _ _ _ _ _ qq286 qq287 qq289) qq290
                                                                                                              have qq292 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq280 qq281 qq291
                                                                                                              have qq293 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq262 qq292 (@Cash.Proof.right0 _ _ _ _ _ _ _
                                                                                                                (@Cash.Proof.right1 _ _ _ qq284 _ _ _ (@Cash.Proof.aj _ _ _ qq284) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                                                                                                              have qq294 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨10000, 0, 0⟩) rfl
                                                                                                              have qq295 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999⟩) (⟨10000, 0, 0⟩) (⟨0, 1, 0⟩) qq43 rfl
                                                                                                              have qq296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq19) rfl
                                                                                                              have qq297 := Cash.Proof.mulL _ _ _ _ _ _ qq295 qq296 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq298 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq299 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 10000, 0⟩) qq272 rfl
                                                                                                              let qq300 := Cash.Proof.leaf ⟨0, 10000, 0⟩ qq31
                                                                                                              have qq301 := Cash.Proof.mulL _ _ _ _ _ _ qq298 qq299 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq204 qq300)
                                                                                                              have qq302 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq13) rfl
                                                                                                              have qq303 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) qq276 rfl
                                                                                                              let qq304 := Cash.Proof.leaf ⟨10000, 0, 0⟩ qq38
                                                                                                              have qq305 := Cash.Proof.mulL _ _ _ _ _ _ qq302 qq303 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq50 qq304)
                                                                                                              have qq306 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq204 qq300) (Cash.Proof.node qq304 qq50)
                                                                                                              have qq307 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq160 qq294 qq297) qq17
                                                                                                                (Cash.Proof.mulR _ _ _ _ _ _ qq301 qq305 qq306)
                                                                                                              have qq308 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨1, 0, 19999⟩) rfl
                                                                                                              have qq309 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19999⟩) (⟨1, 0, 19999⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq310 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨1, 0, 19999⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq31) rfl
                                                                                                              have qq311 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨1, 0, 19999⟩ qq10) qq284
                                                                                                              have qq312 := @Cash.Proof.mulL (NSA.Obj.El qq2) _ qq204 qq300 (Cash.Proof.leaf ⟨1, 0, 19999⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                                                                ⟨1, 0, 19999⟩ qq10) qq284 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 19999⟩ qq10) qq284) qq309 qq310 qq311
                                                                                                              have qq313 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 19999⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq38) rfl
                                                                                                              have qq314 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 19999⟩) (⟨0, 1, 19999⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq13) rfl
                                                                                                              let qq315 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq38
                                                                                                              let qq316 := Cash.Proof.leaf ⟨0, 1, 19999⟩ qq13
                                                                                                              have qq317 := Cash.Proof.mulL _ _ _ _ _ _ qq313 qq314 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq315 qq316)
                                                                                                              have qq318 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 19999⟩ qq10) qq284)
                                                                                                                (Cash.Proof.node qq315 qq316)
                                                                                                              have qq319 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq307 qq308 (Cash.Proof.mulL _ _ _ _ _ _ qq312 qq317 qq318)
                                                                                                              let qq321 := max qq5 0
                                                                                                              have qq322 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq248 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              let qq323 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq248
                                                                                                              have qq324 := @Cash.Proof.normNeg (NSA.Obj.El qq2) _ qq6 qq249 qq323 (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qq6) qq322
                                                                                                              have qq325 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq221 (Cash.Proof.node qq323 qq23)
                                                                                                              have qq326 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq23 qq323) qq325
                                                                                                              have qq327 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq219 qq12 qq222) qq324 qq326
                                                                                                              have qq329 := fun (qq320 : qq321 = qq5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq327 qq320
                                                                                                              have qq331 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El qq2) qq9) qq324 (@Cash.Proof.azl
                                                                                                                (NSA.Obj.El qq2) qq9 qq323)
                                                                                                              have qq333 := fun (qq330 : qq321 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq331 qq330
                                                                                                              have qq334 := And.right (@Cash.Rules.max_rule (NSA.Obj.El qq2) qq9 qq5 0)
                                                                                                              have qq336 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq248 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              have qq338 := fun (qq335 : Cash.Proof.Holds Cash.Proof.Kind.eq qq323) =>
                                                                                                                have qq337 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq335 qq258 qq336 :); (Cash.Proof.hfalse qq337 :)
                                                                                                              have qq339 := Or.resolve_right (Or.imp qq329 qq333 (And.right qq334)) qq338
                                                                                                              have qq340 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999999⟩) (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) qq43 rfl
                                                                                                              have qq341 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              let qq342 := Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq10
                                                                                                              have qq343 := Cash.Proof.mulL _ _ _ _ _ _ qq340 qq341 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq67 qq342)
                                                                                                              have qq344 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq248)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              have qq345 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq22) rfl
                                                                                                              let qq346 := Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq248
                                                                                                              have qq347 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq346 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq22)
                                                                                                              let qq348 := Cash.Proof.node qq346 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq22)
                                                                                                              have qq349 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq67 qq342) qq348
                                                                                                              have qq350 := Cash.Proof.mulL _ _ _ _ _ _ qq343 (Cash.Proof.mulL _ _ _ _ _ _ qq344 qq345 qq347) qq349
                                                                                                              have qq351 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL
                                                                                                                (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq352 := Cash.Proof.mulR _ _ _ _ _ _ qq60 qq351 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq67 qq342)
                                                                                                              have qq353 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq354 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩)
                                                                                                                (Cash.Proof.preB qqi2 _ _ _ 1 1 qq43) rfl
                                                                                                              let qq355 := Cash.Proof.pre qqi2 2 Cash.Proof.eps
                                                                                                              let qq356 := Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq355
                                                                                                              have qq357 := Cash.Proof.mulR _ _ _ _ _ _ qq353 qq354 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq342 qq356)
                                                                                                              have qq358 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨2000000, 0, 0⟩) rfl
                                                                                                              have qq359 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq67 qq356) qq358 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq360 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq248)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              have qq361 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL
                                                                                                                (NSA.Obj.El qq2) qq9 qq22) rfl
                                                                                                              have qq362 := @Cash.Proof.mulR (NSA.Obj.El qq2) _ qq346 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq22) qq67 qq346 (Cash.Proof.leaf
                                                                                                                ⟨0, 1000000, 0⟩ qq22) qq348 qq360 qq361 qq347
                                                                                                              have qq363 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000000000, 0⟩) qq27 rfl
                                                                                                              have qq364 := Cash.Proof.preR qq6 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10)
                                                                                                              have qq365 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) qq364 rfl
                                                                                                              let qq366 := Cash.Proof.pre qq6 1 qq10
                                                                                                              let qq367 := Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq366
                                                                                                              let qq368 := Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq32
                                                                                                              have qq369 := Cash.Proof.mulR _ _ _ _ _ _ qq365 qq363 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq367 qq368)
                                                                                                              have qq370 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq348 (Cash.Proof.node qq368 qq367)
                                                                                                              have qq371 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq352 qq357 qq359)
                                                                                                                (Cash.Proof.mulL _ _ _ _ _ _ qq362 qq369 qq370) (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq372 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq248) rfl
                                                                                                              have qq373 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq22) rfl
                                                                                                              have qq374 := @Cash.Proof.mulL (NSA.Obj.El qq2) _ qq346 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq22) qq67 qq346 (Cash.Proof.leaf
                                                                                                                ⟨0, 1000000, 0⟩ qq22) qq348 qq372 qq373 qq347
                                                                                                              have qq375 := Cash.Proof.preL qq6 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq10)
                                                                                                              have qq376 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) qq375 rfl
                                                                                                              have qq377 := Cash.Proof.preL qqi1 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq10)
                                                                                                              have qq378 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) qq377 rfl
                                                                                                              have qq379 := @Cash.Proof.mulL (NSA.Obj.El qq2) _ qq346 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq22) qq342 qq367 qq368
                                                                                                                (Cash.Proof.node qq368 qq367) qq376 qq378 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq367 qq368)
                                                                                                              have qq380 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩)
                                                                                                                (Cash.Proof.preB qq6 _ _ _ 1 1 qq43) rfl
                                                                                                              have qq381 := Cash.Proof.preL qq6 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq22)
                                                                                                              have qq382 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000000000, 0⟩) qq381 rfl
                                                                                                              let qq383 := Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq126
                                                                                                              let qq384 := Cash.Proof.pre qq6 1 qq22
                                                                                                              let qq385 := Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq384
                                                                                                              have qq386 := Cash.Proof.mulR _ _ _ _ _ _ qq380 qq382 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq383 qq385)
                                                                                                              have qq387 := Cash.Proof.preR qq6 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq22)
                                                                                                              have qq388 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) qq387 rfl
                                                                                                              have qq389 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000000000, 0, 0⟩)
                                                                                                                (Cash.Proof.preB qqi1 _ _ _ 1 1 qq43) rfl
                                                                                                              let qq390 := Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq99
                                                                                                              have qq391 := @Cash.Proof.mulR (NSA.Obj.El qq2) _ qq346 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq22) (Cash.Proof.leaf
                                                                                                                ⟨0, 1000000, 0⟩ qq22) qq385 qq390 (Cash.Proof.node qq390 qq385) qq388 qq389 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq385 qq390)
                                                                                                              have qq392 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq384 (⟨0, 1000000000000, 0⟩) (⟨0, 1000000000000, 0⟩)
                                                                                                                (⟨0, 2000000000000, 0⟩) rfl
                                                                                                              let qq393 := Cash.Proof.node qq383 qq390
                                                                                                              let qq394 := Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ qq384
                                                                                                              have qq395 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq383 qq390) qq392 (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq393 qq394)
                                                                                                              have qq396 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq374 qq379 qq370)
                                                                                                                (Cash.Proof.mulL _ _ _ _ _ _ qq386 qq391 qq395) (@Cash.Proof.ajs _ _ _ _)
                                                                                                              let qq397 := Cash.Proof.node qq393 qq394
                                                                                                              have qq398 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨2000000, 0, 0⟩ qq10) qq397
                                                                                                              let qq399 := Cash.Proof.node qq67 qq356
                                                                                                              let qq400 := Cash.Proof.node (Cash.Proof.leaf ⟨2000000, 0, 0⟩ qq10) qq397
                                                                                                              have qq401 := Cash.Proof.left1 _ _ _ _ _ qq398 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq399 qq400)
                                                                                                              have qq402 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq32 (⟨0, 1000000000000, 0⟩) (⟨0, 1000000000000, 0⟩)
                                                                                                                (⟨0, 2000000000000, 0⟩) rfl
                                                                                                              have qq403 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq366 (⟨1000000000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩)
                                                                                                                (⟨2000000000000, 0, 0⟩) rfl
                                                                                                              let qq404 := Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ qq32
                                                                                                              let qq405 := Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ qq366
                                                                                                              have qq406 := Cash.Proof.both _ _ _ _ _ _ _ qq402 qq403 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq404 qq405)
                                                                                                              have qq407 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq248 (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨2000000, 0, 0⟩) rfl
                                                                                                              have qq408 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq22 (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 2000000, 0⟩) rfl
                                                                                                              let qq409 := Cash.Proof.leaf ⟨2000000, 0, 0⟩ qq248
                                                                                                              have qq410 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq409 (Cash.Proof.leaf ⟨0, 2000000, 0⟩ qq22)
                                                                                                              let qq411 := Cash.Proof.node qq404 qq405
                                                                                                              let qq412 := Cash.Proof.node qq409 (Cash.Proof.leaf ⟨0, 2000000, 0⟩ qq22)
                                                                                                              have qq413 := Cash.Proof.both _ _ _ _ _ _ _ qq406 (Cash.Proof.both _ _ _ _ _ _ _ qq407 qq408 qq410) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq411 qq412)
                                                                                                              have qq414 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq399 qq400) (Cash.Proof.node qq411 qq412)
                                                                                                              have qq415 := Cash.Proof.mulL _ _ _ _ _ _ qq371 qq396 (Cash.Proof.both _ _ _ _ _ _ _ qq401 qq413 qq414)
                                                                                                              have qq416 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq339 qq350) qq415
                                                                                                              have qq417 := Cash.Proof.mLeaf _ _ _ (⟨2000000, 0, 0⟩) (⟨0, 1, 1999999999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq418 := Cash.Proof.mLeaf _ _ _ (⟨0, 2000000000000, 0⟩) (⟨0, 1, 1999999999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq384) (@Eq.refl Bool true)
                                                                                                              have qq419 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨0, 1, 1999999999999⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq126) rfl
                                                                                                              have qq420 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨0, 1, 1999999999999⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq99) rfl
                                                                                                              let qq421 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq126
                                                                                                              let qq422 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq99
                                                                                                              have qq423 := Cash.Proof.mulL _ _ _ _ _ _ qq419 qq420 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq421 qq422)
                                                                                                              let qq424 := Cash.Proof.node qq421 qq422
                                                                                                              let qq425 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq384
                                                                                                              have qq426 := Cash.Proof.mulL _ _ _ _ _ _ qq423 qq418 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq424 qq425)
                                                                                                              let qq427 := Cash.Proof.leaf ⟨0, 1, 999999⟩ qq10
                                                                                                              let qq428 := Cash.Proof.node qq424 qq425
                                                                                                              have qq429 := Cash.Proof.mulL _ _ _ _ _ _ qq417 qq426 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq427 qq428)
                                                                                                              have qq430 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1999999999999⟩) (⟨0, 1, 1999999999999⟩) qq43 rfl
                                                                                                              have qq431 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨0, 1, 1999999999999⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq355) rfl
                                                                                                              let qq432 : (NSA.Obj.El qq2) := Cash.Proof.leaf ⟨0, 1, 1999999999999⟩ Cash.Proof.eps
                                                                                                              have qq433 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq432 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq355)
                                                                                                              have qq434 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq432 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq355))
                                                                                                                (Cash.Proof.node qq427 qq428)
                                                                                                              have qq435 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq430 qq431 qq433) qq429 qq434
                                                                                                              have qq436 := Cash.Proof.mLeaf _ _ _ (⟨0, 2000000000000, 0⟩) (⟨0, 1, 1999999999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq32) rfl
                                                                                                              have qq437 := Cash.Proof.mLeaf _ _ _ (⟨2000000000000, 0, 0⟩) (⟨0, 1, 1999999999999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq366) (@Eq.refl Bool true)
                                                                                                              let qq438 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq32
                                                                                                              let qq439 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq366
                                                                                                              have qq440 := Cash.Proof.mulL _ _ _ _ _ _ qq436 qq437 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq438 qq439)
                                                                                                              have qq441 := Cash.Proof.mLeaf _ _ _ (⟨2000000, 0, 0⟩) (⟨0, 1, 1999999999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq248) rfl
                                                                                                              have qq442 := Cash.Proof.mLeaf _ _ _ (⟨0, 2000000, 0⟩) (⟨0, 1, 1999999999999⟩) (⟨1, 0, 999999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq22) rfl
                                                                                                              let qq443 := Cash.Proof.leaf ⟨0, 1, 999999⟩ qq248
                                                                                                              let qq444 := Cash.Proof.leaf ⟨1, 0, 999999⟩ qq22
                                                                                                              have qq445 := Cash.Proof.mulL _ _ _ _ _ _ qq441 qq442 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq443 qq444)
                                                                                                              let qq446 := Cash.Proof.node qq443 qq444
                                                                                                              have qq447 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq438 qq439) qq446
                                                                                                              have qq448 := Cash.Proof.mulL _ _ _ _ _ _ qq435 (Cash.Proof.mulL _ _ _ _ _ _ qq440 qq445 qq447) (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq449 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qqi2 _ _ _ 1 1 qq43) rfl
                                                                                                              have qq450 := Cash.Proof.preR grain _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10)
                                                                                                              have qq451 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq450 rfl
                                                                                                              have qq452 := Cash.Proof.mulR _ _ _ _ _ _ qq449 qq451 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq453 := Cash.Proof.preL grain _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq10)
                                                                                                              have qq454 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq453 rfl
                                                                                                              have qq455 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB grain _ _ _ 1 1 qq43) rfl
                                                                                                              have qq456 := Cash.Proof.mulR _ _ _ _ _ _ qq454 qq455 (@Cash.Proof.ajs _ _ _ _)
                                                                                                              let qq457 := Cash.Proof.pre grain 2 Cash.Proof.eps
                                                                                                              have qq458 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq355) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq457)
                                                                                                              let qq459 := Cash.Proof.pre grain 1 qq10
                                                                                                              have qq460 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq459 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                              have qq461 := Cash.Proof.both _ _ _ _ _ _ _ qq458 qq460 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq462 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq452 qq456 qq461)
                                                                                                              have qq463 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨1, 0, 7⟩) rfl
                                                                                                              have qq464 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq459) rfl
                                                                                                              have qq465 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq355) rfl
                                                                                                              have qq466 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq457) rfl
                                                                                                              let qq467 := Cash.Proof.leaf ⟨1, 0, 7⟩ qq457
                                                                                                              have qq468 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨1, 0, 7⟩ qq355) qq467
                                                                                                              let qq469 := Cash.Proof.leaf ⟨0, 1, 3⟩ qq459
                                                                                                              have qq470 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 7⟩ qq355) qq467) qq469
                                                                                                              have qq471 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq465 qq466 qq468) qq464 qq470
                                                                                                              let qq472 := Cash.Proof.node qq422 qq467
                                                                                                              have qq473 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq422 qq467) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq421 qq472)
                                                                                                              let qq474 := Cash.Proof.node qq421 qq472
                                                                                                              have qq475 := Cash.Proof.left0 _ _ _ _ _ qq473 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq474 qq425)
                                                                                                              let qq476 := Cash.Proof.node qq474 qq425
                                                                                                              have qq477 := Cash.Proof.left1 _ _ _ _ _ qq475 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq427 qq476)
                                                                                                              have qq478 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq355 (⟨0, 1, 1⟩) (⟨1, 0, 7⟩) (⟨0, 3, 7⟩) rfl
                                                                                                              let qq479 := Cash.Proof.leaf ⟨0, 3, 7⟩ qq355
                                                                                                              have qq480 := Cash.Proof.left1 _ _ _ _ _ qq478 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq432 qq479)
                                                                                                              let qq481 := Cash.Proof.node qq432 qq479
                                                                                                              let qq482 := Cash.Proof.node qq427 qq476
                                                                                                              have qq483 := Cash.Proof.both _ _ _ _ _ _ _ qq480 qq477 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq481 qq482)
                                                                                                              let qq484 := Cash.Proof.node qq438 qq469
                                                                                                              have qq485 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq438 qq469) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq484 qq439)
                                                                                                              let qq486 := Cash.Proof.node qq484 qq439
                                                                                                              have qq487 := Cash.Proof.left0 _ _ _ _ _ qq485 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq486 qq446)
                                                                                                              have qq488 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq481 qq482) (Cash.Proof.node qq486 qq446)
                                                                                                              have qq489 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq416 qq448)
                                                                                                                (Cash.Proof.hmul _ _ _ _ _ qq462 qq463 qq471) (Cash.Proof.both _ _ _ _ _ _ _ qq483 qq487 qq488)
                                                                                                              have qq490 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨1, 0, 19999⟩) (⟨0, 1, 999999⟩) (⟨49, 0, 999999⟩) rfl
                                                                                                              let qq491 := Cash.Proof.node qq421 qq284
                                                                                                              have qq492 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq284 qq421) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq491 qq472)
                                                                                                              let qq493 := Cash.Proof.node qq491 qq472
                                                                                                              have qq494 := Cash.Proof.right0 _ _ _ _ _ qq492 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq493 qq425)
                                                                                                              let qq495 := Cash.Proof.node qq493 qq425
                                                                                                              have qq496 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨49, 0, 999999⟩ qq10) qq495
                                                                                                              have qq497 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq481 (Cash.Proof.node (Cash.Proof.leaf ⟨49, 0, 999999⟩ qq10) qq495)
                                                                                                              have qq498 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq490 qq494 qq496) qq497
                                                                                                              let qq499 := Cash.Proof.node qq444 qq316
                                                                                                              have qq500 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq316 qq444) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq443 qq499)
                                                                                                              let qq501 := Cash.Proof.node qq443 qq499
                                                                                                              have qq502 := Cash.Proof.left1 _ _ _ _ _ qq500 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq315 qq501)
                                                                                                              have qq503 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq486 (Cash.Proof.node qq315 qq501)
                                                                                                              have qq504 := Cash.Proof.both _ _ _ _ _ _ _ qq498 (Cash.Proof.right1 _ _ _ _ _ qq502 qq503) (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq505 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq319 qq489 qq504
                                                                                                              have qq506 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨1, 0, 9999⟩) (⟨49, 0, 999999⟩) (⟨149, 0, 999999⟩) rfl
                                                                                                              have qq507 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq126 (⟨9301, 0, 199⟩) (⟨0, 1, 1⟩) (⟨9201, 0, 199⟩) rfl
                                                                                                              have qq508 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq31 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              let qq509 := Cash.Proof.leaf ⟨9201, 0, 199⟩ qq126
                                                                                                              let qq510 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq31
                                                                                                              have qq511 := Cash.Proof.both _ _ _ _ _ _ _ qq507 qq508 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq509 qq510)
                                                                                                              let qq512 := Cash.Proof.node qq509 qq510
                                                                                                              have qq513 := Cash.Proof.right0 _ _ _ _ _ qq511 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq512 qq472)
                                                                                                              let qq514 := Cash.Proof.node qq512 qq472
                                                                                                              have qq515 := Cash.Proof.right0 _ _ _ _ _ qq513 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq514 qq425)
                                                                                                              have qq516 := Cash.Proof.both _ _ _ _ _ _ _ qq506 qq515 (@Cash.Proof.aj _ _ _ _)
                                                                                                              let qq517 := Cash.Proof.node qq514 qq425
                                                                                                              have qq518 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq481 (Cash.Proof.node (Cash.Proof.leaf ⟨149, 0, 999999⟩ qq10) qq517)
                                                                                                              have qq519 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq38 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                                              have qq520 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq13 (⟨1, 0, 9999⟩) (⟨0, 1, 19999⟩) (⟨1, 0, 19999⟩) rfl
                                                                                                              have qq521 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq444 (Cash.Proof.leaf ⟨1, 0, 19999⟩ qq13)
                                                                                                              let qq522 := Cash.Proof.node qq444 (Cash.Proof.leaf ⟨1, 0, 19999⟩ qq13)
                                                                                                              have qq523 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq520 qq521) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq443 qq522)
                                                                                                              let qq524 := Cash.Proof.node qq443 qq522
                                                                                                              have qq525 := Cash.Proof.both _ _ _ _ _ _ _ qq519 qq523 (@Cash.Proof.azl (NSA.Obj.El qq2) qq9 qq524)
                                                                                                              have qq526 := @Cash.Proof.right1 (NSA.Obj.El qq2) _ qq486 (Cash.Proof.node qq315 qq501) (Cash.Proof.node qq288 (Cash.Proof.leaf
                                                                                                                ⟨1, 0, 9999⟩ qq13)) qq524 (Cash.Proof.node qq486 qq524) qq525 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq486 qq524)
                                                                                                              have qq527 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq516 qq518) qq526 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq528 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq293 qq505 qq527
                                                                                                              have qq529 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq13 (⟨299, 0, 1999999⟩) (⟨1, 0, 19999⟩) (⟨399, 0, 1999999⟩) rfl
                                                                                                              have qq530 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq444 (Cash.Proof.leaf ⟨399, 0, 1999999⟩ qq13)
                                                                                                              let qq531 := Cash.Proof.node qq444 (Cash.Proof.leaf ⟨399, 0, 1999999⟩ qq13)
                                                                                                              have qq532 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq529 qq530) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq443 qq531)
                                                                                                              let qq533 := Cash.Proof.node qq443 qq531
                                                                                                              have qq534 := Cash.Proof.right1 _ _ _ _ _ qq532 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq486 qq533)
                                                                                                              have qq535 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨0, 299, 1999999⟩) (⟨149, 0, 999999⟩) (⟨0, 1, 1999999⟩) rfl
                                                                                                              let qq536 := Cash.Proof.leaf ⟨0, 1, 1999999⟩ qq10
                                                                                                              let qq537 := Cash.Proof.node qq536 qq517
                                                                                                              have qq538 := @Cash.Proof.right0 (NSA.Obj.El qq2) _ (Cash.Proof.leaf ⟨149, 0, 999999⟩ qq10) qq517 (Cash.Proof.leaf
                                                                                                                ⟨0, 299, 1999999⟩ qq10) qq536 qq537 qq535 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq536 qq517)
                                                                                                              have qq539 := Cash.Proof.right1 _ _ _ _ _ qq538 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq481 qq537)
                                                                                                              have qq540 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq481 qq537) (Cash.Proof.node qq486 qq533)
                                                                                                              have qq541 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨299, 0, 1999999⟩) rfl
                                                                                                              have qq542 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨299, 0, 1999999⟩) (⟨0, 299, 1999999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq543 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨299, 0, 1999999⟩) (⟨299, 0, 1999999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq13) rfl
                                                                                                              have qq544 := Cash.Proof.mulL _ _ _ _ _ _ qq542 qq543 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq545 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq17 qq541 qq544) qq528
                                                                                                                (Cash.Proof.both _ _ _ _ _ _ _ qq539 qq534 qq540)
                                                                                                              have qq546 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq99 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                                              have qq547 := Cash.Proof.right0 _ _ _ _ _ qq546 (@Cash.Proof.azl (NSA.Obj.El qq2) qq9 qq467)
                                                                                                              have qq548 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq126 (⟨0, 9401, 199⟩) (⟨9201, 0, 199⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              let qq549 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq126
                                                                                                              have qq550 := Cash.Proof.right0 _ _ _ _ _ qq548 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq549 qq510)
                                                                                                              let qq551 := Cash.Proof.node qq549 qq510
                                                                                                              have qq552 := Cash.Proof.both _ _ _ _ _ _ _ qq550 qq547 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq551 qq467)
                                                                                                              let qq553 := Cash.Proof.node qq551 qq467
                                                                                                              have qq554 := Cash.Proof.right0 _ _ _ _ _ qq552 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq553 qq425)
                                                                                                              let qq555 := Cash.Proof.node qq553 qq425
                                                                                                              have qq556 := Cash.Proof.right1 _ _ _ _ _ qq554 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq536 qq555)
                                                                                                              have qq557 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨1, 0, 1999999999999⟩) (⟨0, 1, 1999999999999⟩) rfl
                                                                                                              have qq558 := @Cash.Proof.left0 (NSA.Obj.El qq2) _ (Cash.Proof.leaf
                                                                                                                ⟨1, 0, 1999999999999⟩ Cash.Proof.eps) qq92 qq432 Cash.Proof.z qq92 qq557 (@Cash.Proof.azl (NSA.Obj.El qq2) qq9 qq92)
                                                                                                              let qq559 := Cash.Proof.node qq479 qq186
                                                                                                              have qq560 := Cash.Proof.both _ _ _ _ _ _ _ qq558 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq186 qq479) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq92 qq559)
                                                                                                              have qq561 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq92 qq559) (Cash.Proof.node qq536 qq555)
                                                                                                              have qq562 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq13 (⟨0, 1, 4999⟩) (⟨399, 0, 1999999⟩) (⟨0, 1, 1999999⟩) rfl
                                                                                                              have qq563 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq444 (Cash.Proof.leaf ⟨0, 1, 1999999⟩ qq13)
                                                                                                              let qq564 := Cash.Proof.node qq444 (Cash.Proof.leaf ⟨0, 1, 1999999⟩ qq13)
                                                                                                              have qq565 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq562 qq563) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq443 qq564)
                                                                                                              let qq566 := Cash.Proof.node qq443 qq564
                                                                                                              have qq567 := Cash.Proof.left1 _ _ _ _ _ qq565 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq94 qq566)
                                                                                                              have qq568 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq486 (Cash.Proof.node qq94 qq566)
                                                                                                              have qq569 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq560 qq556 qq561)
                                                                                                                (Cash.Proof.right1 _ _ _ _ _ qq567 qq568) (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq571 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨1000000, 0, 0⟩) rfl
                                                                                                              have qq572 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq43 rfl
                                                                                                              have qq573 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq13) rfl
                                                                                                              have qq574 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq67 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq13)
                                                                                                              have qq575 := Cash.Proof.hmul _ _ _ _ _ qq53 qq571 (Cash.Proof.mulL _ _ _ _ _ _ qq572 qq573 qq574)
                                                                                                              have qq576 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq19) rfl
                                                                                                              have qq577 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq22) rfl
                                                                                                              have qq578 := Cash.Proof.mulR _ _ _ _ _ _ qq576 qq577 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq24 qq23)
                                                                                                              have qq579 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) qq36 rfl
                                                                                                              have qq580 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq34 rfl
                                                                                                              let qq581 := Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq38
                                                                                                              let qq582 := Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq39
                                                                                                              have qq583 := Cash.Proof.mulR _ _ _ _ _ _ qq579 qq580 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq581 qq582)
                                                                                                              have qq584 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq24 qq582) (Cash.Proof.node qq581 qq23)
                                                                                                              have qq585 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq24 qq582) (@Cash.Proof.ajs
                                                                                                                (NSA.Obj.El qq2) qq9 qq23 qq581) qq584
                                                                                                              have qq586 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq575 qq26 (Cash.Proof.mulL _ _ _ _ _ _ qq578 qq583 qq585)
                                                                                                              have qq587 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨1, 0, 999999⟩) rfl
                                                                                                              have qq588 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq19) rfl
                                                                                                              have qq589 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq39) rfl
                                                                                                              have qq590 := Cash.Proof.mulL _ _ _ _ _ _ qq588 qq589 (@Cash.Proof.aj _ _ qq183 _)
                                                                                                              have qq591 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq38) rfl
                                                                                                              have qq592 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq22) rfl
                                                                                                              let qq593 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq38
                                                                                                              have qq594 := Cash.Proof.mulL _ _ _ _ _ _ qq591 qq592 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq593 qq444)
                                                                                                              let qq595 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq39
                                                                                                              have qq596 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq183 qq595) (Cash.Proof.node qq593 qq444)
                                                                                                              have qq597 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq586 qq587 (Cash.Proof.mulL _ _ _ _ _ _ qq590 qq594 qq596)
                                                                                                              have qq598 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq450 rfl
                                                                                                              have qq599 := Cash.Proof.mulR _ _ _ _ _ _ qq449 qq598 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq600 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq453 rfl
                                                                                                              have qq601 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB grain _ _ _ 1 1 qq43) rfl
                                                                                                              have qq602 := Cash.Proof.mulR _ _ _ _ _ _ qq600 qq601 (@Cash.Proof.ajs _ _ _ _)
                                                                                                              have qq603 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq459 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                              have qq604 := Cash.Proof.both _ _ _ _ _ _ _ qq458 qq603 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq605 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq599 qq602 qq604)
                                                                                                              have qq606 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨3, 0, 7⟩) rfl
                                                                                                              have qq607 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨3, 0, 7⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq459) rfl
                                                                                                              have qq608 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 7⟩) (⟨3, 0, 7⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq355) rfl
                                                                                                              have qq609 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 7⟩) (⟨3, 0, 7⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq457) rfl
                                                                                                              let qq610 := Cash.Proof.leaf ⟨3, 0, 7⟩ qq355
                                                                                                              let qq611 := Cash.Proof.leaf ⟨3, 0, 7⟩ qq457
                                                                                                              have qq612 := Cash.Proof.mulL _ _ _ _ _ _ qq608 qq609 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq610 qq611)
                                                                                                              let qq613 := Cash.Proof.leaf ⟨3, 0, 3⟩ qq459
                                                                                                              have qq614 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq610 qq611) qq613
                                                                                                              have qq615 := Cash.Proof.hmul _ _ _ _ _ qq605 qq606 (Cash.Proof.mulL _ _ _ _ _ _ qq612 qq607 qq614)
                                                                                                              have qq616 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq597 qq615 (@Cash.Proof.both _ _ _ _ _ qq613 _ _ _
                                                                                                                (@Cash.Proof.both _ _ qq183 qq595 qq610 qq611 _ _ _ (@Cash.Proof.ajs _ _ qq183 qq610) (@Cash.Proof.aj _ _ qq595 qq611)
                                                                                                                (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.ajs _ _ _ qq613) (@Cash.Proof.aj _ _ _ _))
                                                                                                              have qq617 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq248) rfl
                                                                                                              have qq618 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) qq364 rfl
                                                                                                              let qq619 := Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq366
                                                                                                              have qq620 := Cash.Proof.mulL _ _ _ _ _ _ qq617 qq618 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq249 qq619)
                                                                                                              have qq621 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (Cash.Proof.preB qq6 _ _ _ 1 1 qq43) rfl
                                                                                                              have qq622 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq387 rfl
                                                                                                              let qq623 := Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq126
                                                                                                              let qq624 := Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq384
                                                                                                              have qq625 := Cash.Proof.mulL _ _ _ _ _ _ qq621 qq622 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq623 qq624)
                                                                                                              have qq626 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq619 qq249) (Cash.Proof.node qq623 qq624)
                                                                                                              have qq627 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq339 qq350) (Cash.Proof.mulL _ _ _ _ _ _ qq620 qq625 qq626)
                                                                                                              have qq628 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq126) rfl
                                                                                                              have qq629 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq384) rfl
                                                                                                              let qq630 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq384
                                                                                                              have qq631 := Cash.Proof.mulL _ _ _ _ _ _ qq628 qq629 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq127 qq630)
                                                                                                              have qq632 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq366) rfl
                                                                                                              have qq633 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq248) rfl
                                                                                                              let qq634 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq366
                                                                                                              let qq635 := Cash.Proof.leaf ⟨1, 0, 999999⟩ qq248
                                                                                                              have qq636 := Cash.Proof.mulL _ _ _ _ _ _ qq632 qq633 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq634 qq635)
                                                                                                              have qq637 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq127 qq630) (Cash.Proof.node qq634 qq635)
                                                                                                              have qq638 := Cash.Proof.heqMul _ _ _ qq627 (Cash.Proof.mulL _ _ _ _ _ _ qq631 qq636 qq637)
                                                                                                              let qq639 := Cash.Proof.node qq595 qq611
                                                                                                              let qq640 := Cash.Proof.node qq127 qq639
                                                                                                              have qq641 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq639 qq127) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq640 qq630)
                                                                                                              let qq642 := Cash.Proof.node qq610 qq183
                                                                                                              let qq643 := Cash.Proof.node qq640 qq630
                                                                                                              have qq644 := Cash.Proof.left1 _ _ _ _ _ qq641 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq642 qq643)
                                                                                                              let qq645 := Cash.Proof.node qq635 qq444
                                                                                                              have qq646 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq444 qq635) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq593 qq645)
                                                                                                              let qq647 := Cash.Proof.node qq613 qq634
                                                                                                              let qq648 := Cash.Proof.node qq593 qq645
                                                                                                              have qq649 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq613 qq634) qq646 (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq647 qq648)
                                                                                                              have qq650 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq642 qq643) (Cash.Proof.node qq647 qq648)
                                                                                                              have qq651 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq616 qq638 (Cash.Proof.both _ _ _ _ _ _ _ qq644 qq649 qq650)
                                                                                                              have qq652 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq19) rfl
                                                                                                              have qq653 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 10000, 0⟩) (Cash.Proof.preB qq18 _ _ _ 1 1 qq43) rfl
                                                                                                              have qq654 := Cash.Proof.mulL _ _ _ _ _ _ qq652 qq653 (@Cash.Proof.ajs _ _ qq101 _)
                                                                                                              have qq655 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq22) rfl
                                                                                                              have qq656 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) qq90 rfl
                                                                                                              let qq657 := Cash.Proof.leaf ⟨10000, 0, 0⟩ qq93
                                                                                                              have qq658 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq22) qq657
                                                                                                              have qq659 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10000, 0⟩ qq68) qq101)
                                                                                                                (Cash.Proof.node qq657 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq22))
                                                                                                              have qq660 := Cash.Proof.mulR _ _ _ _ _ _ qq654 (Cash.Proof.mulL _ _ _ _ _ _ qq655 qq656 qq658) qq659
                                                                                                              have qq661 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq160 qq294 qq297) qq26 qq660
                                                                                                              have qq662 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq68) rfl
                                                                                                              have qq663 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq19) rfl
                                                                                                              have qq664 := Cash.Proof.mulL _ _ _ _ _ _ qq662 qq663 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq665 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq93) rfl
                                                                                                              have qq666 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq22) rfl
                                                                                                              let qq667 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq93
                                                                                                              let qq668 := Cash.Proof.leaf ⟨0, 1, 9999⟩ qq22
                                                                                                              have qq669 := Cash.Proof.mulL _ _ _ _ _ _ qq665 qq666 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq667 qq668)
                                                                                                              let qq670 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq68
                                                                                                              let qq671 := Cash.Proof.node qq670 (Cash.Proof.leaf ⟨1, 0, 9999⟩ qq19)
                                                                                                              have qq672 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq671 (Cash.Proof.node qq667 qq668)
                                                                                                              have qq673 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq661 qq281 (Cash.Proof.mulL _ _ _ _ _ _ qq664 qq669 qq672)
                                                                                                              have qq674 := Cash.Proof.mulR _ _ _ _ _ _ qq271 qq275 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq204 qq14)
                                                                                                              have qq675 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq453 rfl
                                                                                                              have qq676 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (Cash.Proof.preB grain _ _ _ 1 1 qq43) rfl
                                                                                                              have qq677 := Cash.Proof.mulR _ _ _ _ _ _ qq675 qq676 (@Cash.Proof.ajs _ _ _ _)
                                                                                                              have qq678 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq204 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq457)
                                                                                                              let qq679 := Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq459
                                                                                                              have qq680 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq204 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq457))
                                                                                                                (Cash.Proof.node qq679 qq14)
                                                                                                              have qq681 := Cash.Proof.both _ _ _ _ _ _ _ qq678 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq14 qq679) qq680
                                                                                                              have qq682 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq575 qq206 (Cash.Proof.mulL _ _ _ _ _ _ qq674 qq677 qq681)
                                                                                                              have qq683 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨1, 0, 1999999⟩) rfl
                                                                                                              have qq684 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1999999⟩) (⟨1, 0, 1999999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq685 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 1999999⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq457) rfl
                                                                                                              let qq686 := Cash.Proof.leaf ⟨1, 0, 1999999⟩ qq10
                                                                                                              have qq687 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq686 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq457)
                                                                                                              have qq688 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 1999999⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq459) rfl
                                                                                                              have qq689 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1999999⟩) (⟨1, 0, 1999999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq13) rfl
                                                                                                              have qq690 := Cash.Proof.mulL _ _ _ _ _ _ qq688 qq689 (@Cash.Proof.aj _ _ _ _)
                                                                                                              let qq691 := Cash.Proof.node qq686 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq457)
                                                                                                              let qq692 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq459
                                                                                                              let qq693 := Cash.Proof.leaf ⟨1, 0, 1999999⟩ qq13
                                                                                                              have qq694 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq691 (Cash.Proof.node qq692 qq693)
                                                                                                              have qq695 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq684 qq685 qq687) qq690 qq694
                                                                                                              have qq696 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq682 qq683 qq695
                                                                                                              let qq697 := Cash.Proof.node qq668 qq693
                                                                                                              have qq698 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq668 qq693) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq667 qq697)
                                                                                                              let qq699 := Cash.Proof.node qq667 qq697
                                                                                                              have qq700 := Cash.Proof.right1 _ _ _ _ _ qq698 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq692 qq699)
                                                                                                              have qq701 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq671 qq691) (Cash.Proof.node qq692 qq699)
                                                                                                              have qq702 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq671 qq691) qq700 qq701
                                                                                                              have qq703 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq673 qq696 qq702
                                                                                                              have qq704 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨49, 0, 499999⟩) rfl
                                                                                                              have qq705 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨49, 0, 499999⟩) (⟨0, 49, 499999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq19) rfl
                                                                                                              have qq706 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49, 0, 499999⟩) (⟨49, 0, 499999⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq22) rfl
                                                                                                              have qq707 := Cash.Proof.mulL _ _ _ _ _ _ qq705 qq706 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq708 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨9401, 0, 199⟩) rfl
                                                                                                              have qq709 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9401, 0, 199⟩) (⟨9401, 0, 199⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq128) rfl
                                                                                                              have qq710 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.hsq _ _ qq125) qq708 qq709
                                                                                                              let qq711 := Cash.Proof.leaf ⟨0, 49, 499999⟩ qq19
                                                                                                              let qq712 := Cash.Proof.leaf ⟨9401, 0, 199⟩ qq128
                                                                                                              have qq713 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq712 qq711) (Cash.Proof.leaf ⟨49, 0, 499999⟩ qq22)
                                                                                                              have qq714 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq711 qq712) qq713
                                                                                                              have qq715 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq26 qq704 qq707) qq710 qq714
                                                                                                              have qq716 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq19 (⟨1, 0, 9999⟩) (⟨0, 49, 499999⟩) (⟨1, 0, 499999⟩) rfl
                                                                                                              let qq717 := Cash.Proof.leaf ⟨1, 0, 499999⟩ qq19
                                                                                                              have qq718 := Cash.Proof.right1 _ _ _ _ _ qq716 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq712 qq717)
                                                                                                              let qq719 := Cash.Proof.node qq712 qq717
                                                                                                              have qq720 := Cash.Proof.left1 _ _ _ _ _ qq718 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq670 qq719)
                                                                                                              have qq721 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq670 qq719) qq691
                                                                                                              have qq722 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq22 (⟨0, 1, 9999⟩) (⟨49, 0, 499999⟩) (⟨0, 1, 499999⟩) rfl
                                                                                                              have qq723 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨0, 1, 499999⟩ qq22) qq693
                                                                                                              let qq724 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 499999⟩ qq22) qq693
                                                                                                              have qq725 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq722 qq723) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq667 qq724)
                                                                                                              have qq726 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq692 (Cash.Proof.node qq667 qq724)
                                                                                                              have qq727 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq720 qq721) (Cash.Proof.left1 _ _ _ _ _ qq725 qq726)
                                                                                                                (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq728 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq703 qq715 qq727
                                                                                                              have qq729 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq19 (⟨0, 1, 999999⟩) (⟨1, 0, 499999⟩) (⟨1, 0, 999999⟩) rfl
                                                                                                              let qq730 := Cash.Proof.leaf ⟨1, 0, 999999⟩ qq19
                                                                                                              have qq731 := Cash.Proof.right1 _ _ _ _ _ qq729 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq712 qq730)
                                                                                                              let qq732 := Cash.Proof.node qq712 qq730
                                                                                                              have qq733 := Cash.Proof.left1 _ _ _ _ _ qq731 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq610 qq732)
                                                                                                              have qq734 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq670 (Cash.Proof.node qq610 qq732)
                                                                                                              have qq735 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq457 (⟨3, 0, 7⟩) (⟨0, 1, 1⟩) (⟨0, 1, 7⟩) rfl
                                                                                                              have qq736 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq595 (Cash.Proof.leaf ⟨0, 1, 7⟩ qq457)
                                                                                                              let qq737 := Cash.Proof.node qq595 (Cash.Proof.leaf ⟨0, 1, 7⟩ qq457)
                                                                                                              have qq738 := @Cash.Proof.left1 (NSA.Obj.El qq2) _ qq595 qq611 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq457) (Cash.Proof.leaf
                                                                                                                ⟨0, 1, 7⟩ qq457) qq737 qq735 qq736
                                                                                                              have qq739 := Cash.Proof.left1 _ _ _ _ _ qq738 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq127 qq737)
                                                                                                              let qq740 := Cash.Proof.node qq127 qq737
                                                                                                              have qq741 := Cash.Proof.left0 _ _ _ _ _ qq739 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq740 qq630)
                                                                                                              have qq742 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq686 (Cash.Proof.node qq740 qq630)
                                                                                                              have qq743 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq733 qq734) (Cash.Proof.right1 _ _ _ _ _ qq741 qq742)
                                                                                                                (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq744 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq22 (⟨1, 0, 999999⟩) (⟨0, 1, 499999⟩) (⟨0, 1, 999999⟩) rfl
                                                                                                              have qq745 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq22) qq693
                                                                                                              let qq746 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq22) qq693
                                                                                                              have qq747 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq744 qq745) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq635 qq746)
                                                                                                              let qq748 := Cash.Proof.node qq667 qq593
                                                                                                              let qq749 := Cash.Proof.node qq635 qq746
                                                                                                              have qq750 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq593 qq667) qq747 (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq748 qq749)
                                                                                                              have qq751 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq459 (⟨3, 0, 3⟩) (⟨0, 1, 1⟩) (⟨1, 0, 3⟩) rfl
                                                                                                              let qq752 := Cash.Proof.leaf ⟨1, 0, 3⟩ qq459
                                                                                                              have qq753 := Cash.Proof.left0 _ _ _ _ _ qq751 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq752 qq634)
                                                                                                              have qq754 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq752 qq634) (Cash.Proof.node qq748 qq749)
                                                                                                              have qq755 := Cash.Proof.both _ _ _ _ _ _ _ qq743 (Cash.Proof.both _ _ _ _ _ _ _ qq753 qq750 qq754) (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq756 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq651 qq728 qq755
                                                                                                              have qq757 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq758 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq355 (⟨0, 3, 7⟩) (⟨3, 0, 7⟩) rfl
                                                                                                              have qq759 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq128 (⟨0, 9401, 199⟩) (⟨9401, 0, 199⟩) rfl
                                                                                                              have qq760 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq19 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                                                              have qq761 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq145 qq183 qq712 qq730 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq759 qq760 qq137
                                                                                                              have qq762 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq479 qq186 qq610 qq732 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq758 qq761 qq137
                                                                                                              have qq763 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq92 qq559 qq670
                                                                                                                (Cash.Proof.node qq610 qq732) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq757 qq762 qq137
                                                                                                              have qq764 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨0, 1, 1999999⟩) (⟨1, 0, 1999999⟩) rfl
                                                                                                              have qq765 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq384 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq766 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              have qq767 := @Cash.Proof.left0 (NSA.Obj.El qq2) _ qq549 qq510 qq127 Cash.Proof.z qq510 qq766 (@Cash.Proof.azl
                                                                                                                (NSA.Obj.El qq2) qq9 qq510)
                                                                                                              have qq768 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq457 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
                                                                                                              have qq769 := @Cash.Proof.right1 (NSA.Obj.El qq2) _ qq595 (Cash.Proof.leaf ⟨0, 1, 7⟩ qq457) qq467 Cash.Proof.z qq595 qq768
                                                                                                                (@Cash.Proof.azr (NSA.Obj.El qq2) qq9 qq595)
                                                                                                              have qq770 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq551 qq467 qq127 qq737 qq510 qq595 (Cash.Proof.node qq510 qq595) qq767 qq769
                                                                                                                (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq510 qq595)
                                                                                                              have qq771 := @Cash.Proof.azr (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq510 qq595)
                                                                                                              have qq772 := Cash.Proof.both _ _ _ _ _ _ _ qq764 (Cash.Proof.both _ _ _ _ _ _ _ qq770 qq765 qq771) (@Cash.Proof.azl _ _ _)
                                                                                                              have qq773 := Cash.Proof.both _ _ _ _ _ _ _ qq763 qq772 (@Cash.Proof.azl _ _ _)
                                                                                                              have qq774 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq459 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                                                                                              have qq775 := @Cash.Proof.left1 (NSA.Obj.El qq2) _ qq438 qq469 qq752 Cash.Proof.z qq438 qq774 (@Cash.Proof.azr
                                                                                                                (NSA.Obj.El qq2) qq9 qq438)
                                                                                                              have qq776 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq366 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              have qq777 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq484 qq439 qq752 qq634 qq438 Cash.Proof.z qq438 qq775 qq776 (@Cash.Proof.azr
                                                                                                                (NSA.Obj.El qq2) qq9 qq438)
                                                                                                              have qq778 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              have qq779 := @Cash.Proof.right0 (NSA.Obj.El qq2) _ qq667 qq593 qq94 Cash.Proof.z qq593 qq778 (@Cash.Proof.azl
                                                                                                                (NSA.Obj.El qq2) qq9 qq593)
                                                                                                              have qq780 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq248 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                                                              have qq781 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq22 (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
                                                                                                              have qq782 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq13 (⟨0, 1, 1999999⟩) (⟨1, 0, 1999999⟩) rfl
                                                                                                              have qq783 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq443 qq564 qq635 qq746 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq780
                                                                                                                (Cash.Proof.both _ _ _ _ _ _ _ qq781 qq782 qq137) qq137
                                                                                                              have qq784 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq94 qq566 qq748 qq749 qq593 Cash.Proof.z qq593 qq779 qq783 (@Cash.Proof.azr
                                                                                                                (NSA.Obj.El qq2) qq9 qq593)
                                                                                                              have qq785 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq486 (Cash.Proof.node qq94 qq566) (Cash.Proof.node qq752 qq634)
                                                                                                                (Cash.Proof.node qq748 qq749) qq438 qq593 (Cash.Proof.node qq438 qq593) qq777 qq784 (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq438 qq593)
                                                                                                              have qq786 := Cash.Proof.both _ _ _ _ _ _ _ qq773 qq785 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq789 := fun (qq1 : (¬1 ≤ 10 ^ 10 * (qq6 ^ 2 + qq7 ^ 2) :)) =>
                                                                                                                have qq140 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq139 (@Cash.Proof.negLE _ _ _ _ qq1) :);
                                                                                                                have qq171 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq140 qq141 qq149)
                                                                                                                (Cash.Proof.hmul _ _ _ _ _ qq160 qq161 qq164) (Cash.Proof.left0 _ _ _ _ _ qq169 qq170) :);
                                                                                                                have qq178 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq114 qq171
                                                                                                                (Cash.Proof.left0 _ _ _ _ _ qq176 qq177) :);
                                                                                                                have qq192 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq88 qq178 qq191 :);
                                                                                                                have qq570 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq192 qq545 qq569 :);
                                                                                                                have qq787 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq570 qq756 qq786 :);
                                                                                                                have qq788 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq17 qq26 qq41) qq787
                                                                                                                (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ qq510 qq595 _ _ _ (@Cash.Proof.cLeaf _ _ qq31 _ _
                                                                                                                (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ qq39 _ _ (@Eq.refl Bool true)) qq137) (@Cash.Proof.both _ _ _ _ qq438 qq593 _ _ _
                                                                                                                (@Cash.Proof.cLeaf _ _ qq32 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ qq38 _ _ (@Eq.refl Bool true)) qq137) qq137) :);
                                                                                                                (Cash.Proof.hfalse qq788 :)
                                                                                                              exact Classical.byContradiction qq789)
                                                                                                           | (set_option backward.isDefEq.respectTransparency false in
                                                                                                              rename_i qqi1 qqi2 _ _ _ _
                                                                                                              have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                                              have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                                                              have qq6 := fun (qq1 : (¬0 ≤ 10 ^ 10 * (max (qqi1 + -(1000000)⁻¹ - qqi2) 0 ^ 2 + max (qqi2 + -(1000000)⁻¹ - qqi1) 0 ^ 2) :)) =>
                                                                                                                have qq4 : ((10 ^ 10 * (max (qqi1 + -(1000000)⁻¹ - qqi2) 0 ^ 2 + max (qqi2 + -(1000000)⁻¹ - qqi1) 0 ^ 2) :) : (NSA.Obj.El
                                                                                                                  (fixed ℝ))) < 0 := ((not_le.mp qq1) :);
                                                                                                                (lt_irrefl _ (by linear_combination (mul_self_nonneg (max
                                                                                                                                   (qqi1 + -(1000000)⁻¹ - qqi2) 0)) + (1 / 10000000000) * qq4 + (mul_self_nonneg (max
                                                                                                                                   (qqi2 + -(1000000)⁻¹ - qqi1) 0)) : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                              exact Classical.byContradiction qq6)
                                                                                                           | (set_option backward.isDefEq.respectTransparency false in
                                                                                                              rename_i qqi1 qqi2 _ _ _ _
                                                                                                              have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                                              have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                                                              have qq6 := fun (qq1 : (¬1 ≤ 10 ^ 10 * (max (qqi1 + -(1000000)⁻¹ - qqi2) 0 ^ 2 + max
                                                                                                                (qqi2 + -(1000000)⁻¹ - qqi1) 0 ^ 2) + 1 :)) =>
                                                                                                                have qq4 : ((10 ^ 10 * (max (qqi1 + -(1000000)⁻¹ - qqi2) 0 ^ 2 + max (qqi2 + -(1000000)⁻¹ - qqi1) 0 ^ 2) + 1 :) : (NSA.Obj.El
                                                                                                                  (fixed ℝ))) < 1 := ((not_le.mp qq1) :);
                                                                                                                (lt_irrefl _ (by linear_combination (mul_self_nonneg (max
                                                                                                                                   (qqi1 + -(1000000)⁻¹ - qqi2) 0)) + (1 / 10000000000) * qq4 + (mul_self_nonneg (max
                                                                                                                                   (qqi2 + -(1000000)⁻¹ - qqi1) 0)) : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                              exact Classical.byContradiction qq6)
                                                                                                           | (set_option backward.isDefEq.respectTransparency false in
                                                                                                              rename_i qqi1 qqi2 _ _ qqi3 qqi4
                                                                                                              let qq2 := fixed ℝ
                                                                                                              have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                                              have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                                                              let qq5 := max (qqi1 + -(1000000)⁻¹ - qqi2) 0
                                                                                                              let qq6 := qqi2 + -(1000000)⁻¹ - qqi1
                                                                                                              let qq7 := max qq6 0
                                                                                                              have qq8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                              let qq9 : (Cash.Proof.Setup (NSA.Obj.El qq2)) := { f := instFieldHy, o := instLinearOrderHy, h := qq8 }
                                                                                                              let qq10 := Cash.Proof.pre grain 1 Cash.Proof.eps
                                                                                                              have qq11 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 grain) qq11
                                                                                                              have qq13 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              let qq14 := Cash.Proof.pre qqi2 1 Cash.Proof.eps
                                                                                                              let qq15 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq14
                                                                                                              let qq16 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
                                                                                                              have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qqi2) (Cash.Proof.normNeg _ _ _ qq12 qq13)
                                                                                                                (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq15 qq16)
                                                                                                              have qq18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq17 (And.left qqi3)
                                                                                                              have qq19 := @Cash.Rules.div_rule (NSA.Obj.El qq2) qq9 1 1000000
                                                                                                              have qq20 := @Cash.Proof.epsL (NSA.Obj.El qq2) qq9 Cash.Proof.eps
                                                                                                              have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq20 rfl
                                                                                                              have qq22 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (NSA.Obj.El qq2) qq9 1000000) qq21
                                                                                                              have qq23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq20 rfl
                                                                                                              have qq24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne (NSA.Obj.El qq2) qq9) qq22 qq23
                                                                                                              let qq25 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq10
                                                                                                              have qq26 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨1, 0, 999999⟩ Cash.Proof.eps) qq25
                                                                                                              have qq27 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq19 qq24) qq12 qq26
                                                                                                              have qq28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq27 this
                                                                                                              have qq29 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨398, 0, 296⟩) rfl
                                                                                                              have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨398, 0, 296⟩) (⟨199, 0, 148499999⟩) qq20 rfl
                                                                                                              have qq31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨398, 0, 296⟩) (⟨0, 398, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              let qq32 := Cash.Proof.leaf ⟨0, 398, 296⟩ qq10
                                                                                                              have qq33 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨199, 0, 148499999⟩ Cash.Proof.eps) qq32
                                                                                                              have qq34 := Cash.Proof.hmul _ _ _ _ _ qq28 qq29 (Cash.Proof.mulL _ _ _ _ _ _ qq30 qq31 qq33)
                                                                                                              let qq36 := max qq6 0
                                                                                                              let qq37 := Cash.Proof.pre qqi1 1 Cash.Proof.eps
                                                                                                              have qq38 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qqi1) qq38
                                                                                                              have qq40 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
                                                                                                              have qq41 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq15 (Cash.Proof.leaf ⟨0, 1, 999999⟩ Cash.Proof.eps)
                                                                                                              have qq42 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qqi2)
                                                                                                                (Cash.Proof.normNeg _ _ _ qq22 qq40) qq41
                                                                                                              let qq43 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq37
                                                                                                              have qq44 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨0, 1, 999999⟩ Cash.Proof.eps) qq43
                                                                                                              let qq45 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 999999⟩ Cash.Proof.eps) qq43
                                                                                                              have qq46 := Cash.Proof.left0 _ _ _ _ _ qq44 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq45 qq15)
                                                                                                              let qq47 := Cash.Proof.pre qq7 1 Cash.Proof.eps
                                                                                                              have qq48 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qq7) qq48
                                                                                                              let qq50 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq47
                                                                                                              have qq51 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq45 (Cash.Proof.node qq15 qq50)
                                                                                                              have qq52 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq15 qq50) qq51
                                                                                                              have qq53 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq42 qq39 qq46) qq49 qq52
                                                                                                              have qq55 := fun (qq35 : qq36 = qq6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq53 qq35
                                                                                                              have qq57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El qq2) qq9) qq49 (@Cash.Proof.azl
                                                                                                                (NSA.Obj.El qq2) qq9 qq50)
                                                                                                              have qq59 := fun (qq56 : qq36 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq57 qq56
                                                                                                              have qq60 := And.right (@Cash.Rules.max_rule (NSA.Obj.El qq2) qq9 qq6 0)
                                                                                                              have qq62 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qqi2) qq62
                                                                                                              let qq64 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq14
                                                                                                              have qq65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 grain) qq63 (@Cash.Proof.ajs
                                                                                                                (NSA.Obj.El qq2) qq9 qq16 qq64)
                                                                                                              have qq66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq65 (And.right qqi3)
                                                                                                              have qq67 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨49, 0, 0⟩) rfl
                                                                                                              have qq68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨49, 0, 0⟩) (⟨0, 49, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq14) rfl
                                                                                                              have qq69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49, 0, 0⟩) (⟨49, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq70 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨0, 49, 0⟩ qq14) (Cash.Proof.leaf ⟨49, 0, 0⟩ qq10)
                                                                                                              have qq71 := Cash.Proof.hmul _ _ _ _ _ qq66 qq67 (Cash.Proof.mulL _ _ _ _ _ _ qq68 qq69 qq70)
                                                                                                              have qq72 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                              have qq73 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                                                                              have qq74 := @Cash.Rules.div_rule (NSA.Obj.El qq2) qq9 (-2) 10000
                                                                                                              have qq75 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                              have qq76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat (NSA.Obj.El qq2) qq9 2) qq75
                                                                                                              have qq77 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) qq20 rfl
                                                                                                              have qq78 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (NSA.Obj.El qq2) qq9 10000) qq77
                                                                                                              have qq79 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 4999⟩) qq20 rfl
                                                                                                              have qq80 := Eq.trans qq74 (Cash.Proof.normMul _ _ _ _ _ qq76 qq78 qq79)
                                                                                                              have qq81 := @Cash.Rules.div_rule (NSA.Obj.El qq2) qq9 1 10000
                                                                                                              have qq82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) qq20 rfl
                                                                                                              have qq83 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne (NSA.Obj.El qq2) qq9) qq78 qq82
                                                                                                              have qq84 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨0, 1, 4999⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) rfl
                                                                                                              have qq85 := Cash.Proof.normAdd _ _ _ _ _ qq80 (Eq.trans qq81 qq83) qq84
                                                                                                              let qq86 := Bins.line g q 0
                                                                                                              let qq87 := Cash.Proof.pre qq86 1 Cash.Proof.eps
                                                                                                              have qq88 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq89 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qq86) qq88
                                                                                                              let qq90 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq87
                                                                                                              have qq91 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨0, 1, 9999⟩ Cash.Proof.eps) qq90
                                                                                                              have qq92 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq85 qq89 qq91) (And.right l)
                                                                                                              have qq93 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq71 qq92 (@Cash.Proof.both _ _ _ _ _ qq90 _ _ _ (@Cash.Proof.ajs _ _ _ _)
                                                                                                                (@Cash.Proof.ajs _ _ _ qq90) (@Cash.Proof.aj _ _ _ _))
                                                                                                              have qq94 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                                                              have qq95 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              have qq96 := @Cash.Proof.azl (NSA.Obj.El qq2) qq9 Cash.Proof.z
                                                                                                              have qq97 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq94 qq95 qq96) qq62 qq96
                                                                                                              have qq98 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq42 qq39 qq46) qq97
                                                                                                              have qq99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qq7) qq98
                                                                                                                (@Cash.Proof.right1 _ _ _ qq64 _ _ _ (@Cash.Proof.ajs _ _ _ qq64) (@Cash.Proof.aj _ _ _ _))
                                                                                                              have qq100 := And.left (@Cash.Rules.max_rule (NSA.Obj.El qq2) qq9 qq6 0)
                                                                                                              have qq101 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq99 qq100
                                                                                                              have qq102 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq14 (⟨50, 0, 0⟩) (⟨0, 1, 0⟩) (⟨49, 0, 0⟩) rfl
                                                                                                              let qq103 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq47
                                                                                                              have qq104 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨49, 0, 0⟩ qq14) qq103
                                                                                                              let qq105 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq37
                                                                                                              let qq106 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 999999⟩ Cash.Proof.eps) qq105
                                                                                                              let qq107 := Cash.Proof.node (Cash.Proof.leaf ⟨49, 0, 0⟩ qq14) qq103
                                                                                                              have qq108 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq102 qq104) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq106 qq107)
                                                                                                              have qq109 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq106 qq107) (Cash.Proof.leaf ⟨50, 0, 0⟩ qq10)
                                                                                                              have qq110 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨50, 0, 0⟩) rfl
                                                                                                              have qq111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq14) rfl
                                                                                                              have qq112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq113 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨50, 0, 0⟩ qq14) (Cash.Proof.leaf ⟨50, 0, 0⟩ qq10)
                                                                                                              have qq114 := Cash.Proof.hmul _ _ _ _ _ qq18 qq110 (Cash.Proof.mulL _ _ _ _ _ _ qq111 qq112 qq113)
                                                                                                              have qq115 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq114 qq101 (Cash.Proof.left0 _ _ _ _ _ qq108 qq109)
                                                                                                              have qq116 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq14 (⟨0, 49, 0⟩) (⟨49, 0, 0⟩) rfl
                                                                                                              have qq117 := @Cash.Proof.right0 (NSA.Obj.El qq2) _ (Cash.Proof.leaf ⟨49, 0, 0⟩ qq14) qq103 (Cash.Proof.leaf
                                                                                                                ⟨0, 49, 0⟩ qq14) Cash.Proof.z qq103 qq116 (@Cash.Proof.azl (NSA.Obj.El qq2) qq9 qq103)
                                                                                                              have qq118 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨0, 1, 9999⟩) (⟨1, 0, 999999⟩) (⟨0, 99, 999999⟩) rfl
                                                                                                              have qq119 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨0, 99, 999999⟩ Cash.Proof.eps) qq105
                                                                                                              let qq120 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 999999⟩ Cash.Proof.eps) qq105
                                                                                                              have qq121 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq118 qq119) qq117 (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq120 qq103)
                                                                                                              have qq122 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨49, 0, 0⟩) (⟨50, 0, 0⟩) (⟨99, 0, 0⟩) rfl
                                                                                                              have qq123 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq90 (Cash.Proof.leaf ⟨99, 0, 0⟩ qq10)
                                                                                                              have qq124 := @Cash.Proof.left1 (NSA.Obj.El qq2) _ qq90 (Cash.Proof.leaf ⟨49, 0, 0⟩ qq10) (Cash.Proof.leaf ⟨50, 0, 0⟩ qq10)
                                                                                                                (Cash.Proof.leaf ⟨99, 0, 0⟩ qq10) (Cash.Proof.node qq90 (Cash.Proof.leaf ⟨99, 0, 0⟩ qq10)) qq122 qq123
                                                                                                              have qq125 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq120 qq103) (Cash.Proof.node qq90 (Cash.Proof.leaf
                                                                                                                ⟨99, 0, 0⟩ qq10))
                                                                                                              have qq126 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq93 qq115
                                                                                                                (Cash.Proof.both _ _ _ _ _ _ _ qq121 qq124 qq125)
                                                                                                              have qq127 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ qq86 qqi1 _ qq43 _ (@Cash.Proof.normAtom
                                                                                                                (NSA.Obj.El qq2) qq9 qq86) qq39 (@Cash.Proof.ajs _ _ _ qq43)) (Cash.Proof.negLE _ _ _ qqi4)
                                                                                                              have qq128 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨99, 0, 0⟩) rfl
                                                                                                              have qq129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨99, 0, 0⟩) (⟨99, 0, 999999⟩) qq20 rfl
                                                                                                              have qq130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 0⟩) (⟨0, 99, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              let qq131 := Cash.Proof.leaf ⟨0, 99, 0⟩ qq10
                                                                                                              have qq132 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨99, 0, 999999⟩ Cash.Proof.eps) qq131
                                                                                                              have qq133 := Cash.Proof.hmul _ _ _ _ _ qq28 qq128 (Cash.Proof.mulL _ _ _ _ _ _ qq129 qq130 qq132)
                                                                                                              have qq134 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq43 (Cash.Proof.leaf ⟨99, 0, 999999⟩ Cash.Proof.eps)
                                                                                                              let qq135 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq87
                                                                                                              have qq136 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 999999⟩ Cash.Proof.eps) qq43)
                                                                                                                (Cash.Proof.node qq135 qq131)
                                                                                                              have qq137 := Cash.Proof.both _ _ _ _ _ _ _ qq134 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq135 qq131) qq136
                                                                                                              have qq138 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq127 qq133 qq137
                                                                                                              have qq139 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              have qq140 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨99, 0, 0⟩) (⟨0, 99, 0⟩) rfl
                                                                                                              have qq141 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨0, 99, 999999⟩) (⟨99, 0, 999999⟩) rfl
                                                                                                              have qq142 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq141 qq38 qq96) (@Cash.Proof.azl
                                                                                                                (NSA.Obj.El qq2) qq9 qq103)
                                                                                                              have qq143 := Cash.Proof.both _ _ _ _ _ _ _ qq142 (Cash.Proof.both _ _ _ _ _ _ _ qq139 qq140 qq96) (@Cash.Proof.azr
                                                                                                                (NSA.Obj.El qq2) qq9 qq103)
                                                                                                              have qq144 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq126 qq138 qq143
                                                                                                              have qq145 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              have qq147 := fun (qq61 : Cash.Proof.Holds Cash.Proof.Kind.eq qq50) =>
                                                                                                                have qq146 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq61 qq144 qq145 :); (Cash.Proof.hfalse qq146 :)
                                                                                                              have qq148 := Or.resolve_right (Or.imp qq55 qq59 (And.right qq60)) qq147
                                                                                                              have qq149 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999999⟩) (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) qq20 rfl
                                                                                                              have qq150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq37) rfl
                                                                                                              let qq151 : (NSA.Obj.El qq2) := Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps
                                                                                                              let qq152 := Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq37
                                                                                                              have qq153 := Cash.Proof.mulL _ _ _ _ _ _ qq149 qq150 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq151 qq152)
                                                                                                              have qq154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq14) rfl
                                                                                                              have qq155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq47)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              let qq156 := Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq14
                                                                                                              let qq157 := Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq47
                                                                                                              have qq158 := Cash.Proof.mulL _ _ _ _ _ _ qq154 qq155 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq156 qq157)
                                                                                                              have qq159 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq151 qq152) (Cash.Proof.node qq156 qq157)
                                                                                                              have qq160 := Cash.Proof.heqMul _ _ _ qq148 (Cash.Proof.mulL _ _ _ _ _ _ qq153 qq158 qq159)
                                                                                                              have qq161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq47)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              have qq162 := Cash.Proof.preR qq7 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq37)
                                                                                                              have qq163 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) qq162 rfl
                                                                                                              let qq164 := Cash.Proof.pre qq7 1 qq37
                                                                                                              let qq165 := Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq164
                                                                                                              have qq166 := Cash.Proof.mulL _ _ _ _ _ _ qq161 qq163 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq103 qq165)
                                                                                                              have qq167 := Cash.Proof.preR qq7 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq14)
                                                                                                              have qq168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq167 rfl
                                                                                                              have qq169 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (Cash.Proof.preB qq7 _ _ _ 1 1 qq20) rfl
                                                                                                              let qq170 := Cash.Proof.pre qq7 1 qq14
                                                                                                              let qq171 := Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq170
                                                                                                              let qq172 := Cash.Proof.pre qq7 2 Cash.Proof.eps
                                                                                                              let qq173 := Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq172
                                                                                                              have qq174 := Cash.Proof.mulL _ _ _ _ _ _ qq168 qq169 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq171 qq173)
                                                                                                              have qq175 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq165 qq103) (Cash.Proof.node qq171 qq173)
                                                                                                              have qq176 := Cash.Proof.heqMul _ _ _ qq160 (Cash.Proof.mulL _ _ _ _ _ _ qq166 qq174 qq175)
                                                                                                              have qq177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨2, 0, 296⟩) (⟨0, 2000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq170) (@Eq.refl Bool true)
                                                                                                              have qq178 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨2, 0, 296⟩) (⟨2000000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq172) (@Eq.refl Bool true)
                                                                                                              let qq179 := Cash.Proof.leaf ⟨0, 2000000, 296⟩ qq170
                                                                                                              let qq180 := Cash.Proof.leaf ⟨2000000, 0, 296⟩ qq172
                                                                                                              have qq181 := Cash.Proof.mulL _ _ _ _ _ _ qq177 qq178 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq179 qq180)
                                                                                                              have qq182 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨2, 0, 296⟩) (⟨2000000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq164) (@Eq.refl Bool true)
                                                                                                              have qq183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 296⟩) (⟨2, 0, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq47) rfl
                                                                                                              let qq184 := Cash.Proof.leaf ⟨2000000, 0, 296⟩ qq164
                                                                                                              let qq185 := Cash.Proof.leaf ⟨2, 0, 296⟩ qq47
                                                                                                              have qq186 := Cash.Proof.mulL _ _ _ _ _ _ qq182 qq183 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq184 qq185)
                                                                                                              have qq187 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq179 qq180) (Cash.Proof.node qq184 qq185)
                                                                                                              have qq188 := Cash.Proof.heqMul _ _ _ qq176 (Cash.Proof.mulL _ _ _ _ _ _ qq181 qq186 qq187)
                                                                                                              have qq189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq20 rfl
                                                                                                              have qq190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL
                                                                                                                (NSA.Obj.El qq2) qq9 qq37) rfl
                                                                                                              have qq191 := Cash.Proof.mulR _ _ _ _ _ _ qq189 qq190 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq151 qq152)
                                                                                                              have qq192 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq37) rfl
                                                                                                              have qq193 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩)
                                                                                                                (Cash.Proof.preB qqi1 _ _ _ 1 1 qq20) rfl
                                                                                                              let qq194 := Cash.Proof.pre qqi1 2 Cash.Proof.eps
                                                                                                              let qq195 := Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq194
                                                                                                              have qq196 := Cash.Proof.mulR _ _ _ _ _ _ qq192 qq193 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq152 qq195)
                                                                                                              have qq197 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq37 (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨2000000, 0, 0⟩) rfl
                                                                                                              have qq198 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq151 qq195) qq197 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq199 := Cash.Proof.preL qqi1 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq14)
                                                                                                              have qq200 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000000000, 0⟩) qq199 rfl
                                                                                                              have qq201 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) qq162 rfl
                                                                                                              let qq202 := Cash.Proof.pre qqi1 1 qq14
                                                                                                              let qq203 := Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq202
                                                                                                              let qq204 := Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq164
                                                                                                              have qq205 := Cash.Proof.mulR _ _ _ _ _ _ qq200 qq201 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq203 qq204)
                                                                                                              have qq206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL
                                                                                                                (NSA.Obj.El qq2) qq9 qq14) rfl
                                                                                                              have qq207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL
                                                                                                                (NSA.Obj.El qq2) qq9 qq47) rfl
                                                                                                              have qq208 := @Cash.Proof.mulR (NSA.Obj.El qq2) _ qq156 qq157 qq151 qq156 qq157 (Cash.Proof.node qq156 qq157) qq206 qq207
                                                                                                                (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq156 qq157)
                                                                                                              have qq209 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq204 qq156) (Cash.Proof.node qq157 qq203)
                                                                                                              have qq210 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq156 qq204) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq157 qq203) qq209
                                                                                                              have qq211 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq191 qq196 qq198)
                                                                                                                (Cash.Proof.mulL _ _ _ _ _ _ qq208 qq205 qq210) (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq212 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq14) rfl
                                                                                                              have qq213 := Cash.Proof.preR qqi1 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq14)
                                                                                                              have qq214 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) qq213 rfl
                                                                                                              have qq215 := Cash.Proof.mulR _ _ _ _ _ _ qq212 qq214 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq156 qq203)
                                                                                                              have qq216 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq47) rfl
                                                                                                              have qq217 := Cash.Proof.preL qq7 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq37)
                                                                                                              have qq218 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) qq217 rfl
                                                                                                              have qq219 := @Cash.Proof.mulR (NSA.Obj.El qq2) _ qq151 qq152 qq157 qq157 qq204 (Cash.Proof.node qq204 qq157) qq216 qq218
                                                                                                                (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq157 qq204)
                                                                                                              have qq220 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq156 qq204) (@Cash.Proof.ajs
                                                                                                                (NSA.Obj.El qq2) qq9 qq203 qq157) qq209
                                                                                                              have qq221 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000000000, 0, 0⟩)
                                                                                                                (Cash.Proof.preB qqi2 _ _ _ 1 1 qq20) rfl
                                                                                                              have qq222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) qq167 rfl
                                                                                                              let qq223 := Cash.Proof.pre qqi2 2 Cash.Proof.eps
                                                                                                              let qq224 := Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq223
                                                                                                              let qq225 := Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq170
                                                                                                              have qq226 := Cash.Proof.mulR _ _ _ _ _ _ qq221 qq222 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq224 qq225)
                                                                                                              have qq227 := Cash.Proof.preL qq7 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq14)
                                                                                                              have qq228 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000000000, 0⟩) qq227 rfl
                                                                                                              have qq229 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩)
                                                                                                                (Cash.Proof.preB qq7 _ _ _ 1 1 qq20) rfl
                                                                                                              let qq230 := Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq172
                                                                                                              have qq231 := Cash.Proof.mulR _ _ _ _ _ _ qq228 qq229 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq225 qq230)
                                                                                                              have qq232 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq170 (⟨0, 1000000000000, 0⟩) (⟨0, 1000000000000, 0⟩)
                                                                                                                (⟨0, 2000000000000, 0⟩) rfl
                                                                                                              let qq233 := Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ qq170
                                                                                                              have qq234 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq233 (Cash.Proof.node qq224 qq230)
                                                                                                              have qq235 := Cash.Proof.both _ _ _ _ _ _ _ qq232 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq224 qq230) qq234
                                                                                                              have qq236 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq215 qq219 qq220)
                                                                                                                (Cash.Proof.mulL _ _ _ _ _ _ qq226 qq231 qq235) (@Cash.Proof.ajs _ _ _ _)
                                                                                                              let qq237 := Cash.Proof.node qq233 qq195
                                                                                                              have qq238 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq195 qq233) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq151 qq237)
                                                                                                              have qq239 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨2000000, 0, 0⟩ qq37) qq230
                                                                                                              let qq240 := Cash.Proof.node qq230 (Cash.Proof.leaf ⟨2000000, 0, 0⟩ qq37)
                                                                                                              have qq241 := Cash.Proof.right1 _ _ _ _ _ qq239 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq224 qq240)
                                                                                                              let qq242 := Cash.Proof.node qq151 qq237
                                                                                                              let qq243 := Cash.Proof.node qq224 qq240
                                                                                                              have qq244 := Cash.Proof.both _ _ _ _ _ _ _ qq238 qq241 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq242 qq243)
                                                                                                              have qq245 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq164 (⟨1000000000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩)
                                                                                                                (⟨2000000000000, 0, 0⟩) rfl
                                                                                                              have qq246 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq14 (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 2000000, 0⟩) rfl
                                                                                                              let qq247 := Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ qq164
                                                                                                              have qq248 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq247 (Cash.Proof.leaf ⟨0, 2000000, 0⟩ qq14)
                                                                                                              have qq249 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq47 (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨2000000, 0, 0⟩) rfl
                                                                                                              have qq250 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq202 (⟨0, 1000000000000, 0⟩) (⟨0, 1000000000000, 0⟩)
                                                                                                                (⟨0, 2000000000000, 0⟩) rfl
                                                                                                              let qq251 := Cash.Proof.leaf ⟨2000000, 0, 0⟩ qq47
                                                                                                              let qq252 := Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ qq202
                                                                                                              have qq253 := Cash.Proof.both _ _ _ _ _ _ _ qq249 qq250 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq251 qq252)
                                                                                                              let qq254 := Cash.Proof.node qq247 (Cash.Proof.leaf ⟨0, 2000000, 0⟩ qq14)
                                                                                                              let qq255 := Cash.Proof.node qq251 qq252
                                                                                                              have qq256 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq245 qq246 qq248) qq253 (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq254 qq255)
                                                                                                              have qq257 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq242 qq243) (Cash.Proof.node qq254 qq255)
                                                                                                              have qq258 := Cash.Proof.mulL _ _ _ _ _ _ qq211 qq236 (Cash.Proof.both _ _ _ _ _ _ _ qq244 qq256 qq257)
                                                                                                              have qq259 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 296999999⟩) (⟨0, 1, 296999999⟩) qq20 rfl
                                                                                                              have qq260 := Cash.Proof.mLeaf _ _ _ (⟨0, 2000000000000, 0⟩) (⟨0, 1, 296999999⟩) (⟨2000000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq170) rfl
                                                                                                              have qq261 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨0, 1, 296999999⟩) (⟨0, 1000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq194) rfl
                                                                                                              let qq262 := Cash.Proof.leaf ⟨2000000, 0, 296⟩ qq170
                                                                                                              let qq263 := Cash.Proof.leaf ⟨0, 1000000, 296⟩ qq194
                                                                                                              have qq264 := Cash.Proof.mulL _ _ _ _ _ _ qq260 qq261 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq262 qq263)
                                                                                                              let qq265 : (NSA.Obj.El qq2) := Cash.Proof.leaf ⟨0, 1, 296999999⟩ Cash.Proof.eps
                                                                                                              let qq266 := Cash.Proof.node qq262 qq263
                                                                                                              have qq267 := Cash.Proof.mulL _ _ _ _ _ _ qq259 qq264 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq265 qq266)
                                                                                                              have qq268 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨0, 1, 296999999⟩) (⟨0, 1000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq223) rfl
                                                                                                              have qq269 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨0, 1, 296999999⟩) (⟨0, 1000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq172) rfl
                                                                                                              have qq270 := Cash.Proof.mLeaf _ _ _ (⟨2000000, 0, 0⟩) (⟨0, 1, 296999999⟩) (⟨0, 2, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq37) rfl
                                                                                                              let qq271 := Cash.Proof.leaf ⟨0, 1000000, 296⟩ qq172
                                                                                                              let qq272 := Cash.Proof.leaf ⟨0, 2, 296⟩ qq37
                                                                                                              have qq273 := Cash.Proof.mulL _ _ _ _ _ _ qq269 qq270 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq271 qq272)
                                                                                                              let qq274 := Cash.Proof.leaf ⟨0, 1000000, 296⟩ qq223
                                                                                                              let qq275 := Cash.Proof.node qq271 qq272
                                                                                                              have qq276 := Cash.Proof.mulL _ _ _ _ _ _ qq268 qq273 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq274 qq275)
                                                                                                              have qq277 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq265 qq266) (Cash.Proof.node qq274 qq275)
                                                                                                              have qq278 := Cash.Proof.mLeaf _ _ _ (⟨2000000000000, 0, 0⟩) (⟨0, 1, 296999999⟩) (⟨0, 2000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq164) rfl
                                                                                                              have qq279 := Cash.Proof.mLeaf _ _ _ (⟨0, 2000000, 0⟩) (⟨0, 1, 296999999⟩) (⟨2, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq14) rfl
                                                                                                              let qq280 := Cash.Proof.leaf ⟨0, 2000000, 296⟩ qq164
                                                                                                              let qq281 := Cash.Proof.leaf ⟨2, 0, 296⟩ qq14
                                                                                                              have qq282 := Cash.Proof.mulL _ _ _ _ _ _ qq278 qq279 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq280 qq281)
                                                                                                              have qq283 := Cash.Proof.mLeaf _ _ _ (⟨2000000, 0, 0⟩) (⟨0, 1, 296999999⟩) (⟨0, 2, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq47) rfl
                                                                                                              have qq284 := Cash.Proof.mLeaf _ _ _ (⟨0, 2000000000000, 0⟩) (⟨0, 1, 296999999⟩) (⟨2000000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq202) rfl
                                                                                                              let qq285 := Cash.Proof.leaf ⟨0, 2, 296⟩ qq47
                                                                                                              let qq286 := Cash.Proof.leaf ⟨2000000, 0, 296⟩ qq202
                                                                                                              have qq287 := Cash.Proof.mulL _ _ _ _ _ _ qq283 qq284 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq285 qq286)
                                                                                                              have qq288 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq280 qq281) (Cash.Proof.node qq285 qq286)
                                                                                                              have qq289 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq267 qq276 qq277)
                                                                                                                (Cash.Proof.mulL _ _ _ _ _ _ qq282 qq287 qq288) (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq290 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq160 qq258) qq289
                                                                                                              have qq291 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq170 (⟨0, 2000000, 296⟩) (⟨2000000, 0, 296⟩) rfl
                                                                                                              have qq292 := @Cash.Proof.right0 (NSA.Obj.El qq2) _ qq262 qq263 qq179 Cash.Proof.z qq263 qq291 (@Cash.Proof.azl
                                                                                                                (NSA.Obj.El qq2) qq9 qq263)
                                                                                                              let qq293 := Cash.Proof.node qq265 qq263
                                                                                                              have qq294 := @Cash.Proof.right1 (NSA.Obj.El qq2) _ qq265 qq266 qq179 qq263 qq293 qq292 (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq265 qq263)
                                                                                                              have qq295 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq172 (⟨2000000, 0, 296⟩) (⟨0, 1000000, 296⟩) (⟨1000000, 0, 296⟩) rfl
                                                                                                              let qq296 := Cash.Proof.leaf ⟨1000000, 0, 296⟩ qq172
                                                                                                              have qq297 := Cash.Proof.right0 _ _ _ _ _ qq295 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq296 qq272)
                                                                                                              let qq298 := Cash.Proof.node qq296 qq272
                                                                                                              have qq299 := Cash.Proof.right1 _ _ _ _ _ qq297 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq274 qq298)
                                                                                                              let qq300 := Cash.Proof.node qq274 qq298
                                                                                                              have qq301 := Cash.Proof.both _ _ _ _ _ _ _ qq294 qq299 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq293 qq300)
                                                                                                              have qq302 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq164 (⟨2000000, 0, 296⟩) (⟨0, 2000000, 296⟩) rfl
                                                                                                              have qq303 := @Cash.Proof.right0 (NSA.Obj.El qq2) _ qq280 qq281 qq184 Cash.Proof.z qq281 qq302 (@Cash.Proof.azl
                                                                                                                (NSA.Obj.El qq2) qq9 qq281)
                                                                                                              have qq304 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq47 (⟨2, 0, 296⟩) (⟨0, 2, 296⟩) rfl
                                                                                                              have qq305 := @Cash.Proof.right0 (NSA.Obj.El qq2) _ qq285 qq286 qq185 Cash.Proof.z qq286 qq304 (@Cash.Proof.azl
                                                                                                                (NSA.Obj.El qq2) qq9 qq286)
                                                                                                              let qq306 := Cash.Proof.node qq281 qq286
                                                                                                              have qq307 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq184 qq185 (Cash.Proof.node qq280 qq281)
                                                                                                                (Cash.Proof.node qq285 qq286) qq281 qq286 qq306 qq303 qq305 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq281 qq286)
                                                                                                              have qq308 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq293 qq300) qq306
                                                                                                              have qq309 := Cash.Proof.hadd _ _ _ _ _ qq188 qq290 (Cash.Proof.both _ _ _ _ _ _ _ qq301 qq307 qq308)
                                                                                                              have qq310 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨199, 0, 148499999⟩) (⟨0, 1, 296999999⟩)
                                                                                                                (⟨397, 0, 296999999⟩) rfl
                                                                                                              have qq311 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨397, 0, 296999999⟩ Cash.Proof.eps) qq263
                                                                                                              let qq312 := Cash.Proof.node (Cash.Proof.leaf ⟨397, 0, 296999999⟩ Cash.Proof.eps) qq263
                                                                                                              have qq313 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq310 qq311) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq312 qq300)
                                                                                                              let qq314 := Cash.Proof.node qq312 qq300
                                                                                                              have qq315 := Cash.Proof.right0 _ _ _ _ _ qq313 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq314 qq306)
                                                                                                              have qq316 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq314 qq306) qq32
                                                                                                              have qq317 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq34 qq309 (Cash.Proof.left0 _ _ _ _ _ qq315 qq316)
                                                                                                              have qq318 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qqi1 _ _ _ 1 1 qq20) rfl
                                                                                                              have qq319 := Cash.Proof.preL qqi1 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq87)
                                                                                                              have qq320 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq319 rfl
                                                                                                              let qq321 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq194
                                                                                                              let qq322 := Cash.Proof.pre qqi1 1 qq87
                                                                                                              let qq323 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq322
                                                                                                              have qq324 := Cash.Proof.mulR _ _ _ _ _ _ qq318 qq320 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq321 qq323)
                                                                                                              have qq325 := Cash.Proof.preR qqi1 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq87)
                                                                                                              have qq326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq325 rfl
                                                                                                              have qq327 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qq86 _ _ _ 1 1 qq20) rfl
                                                                                                              let qq328 := Cash.Proof.pre qq86 2 Cash.Proof.eps
                                                                                                              let qq329 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq328
                                                                                                              have qq330 := Cash.Proof.mulR _ _ _ _ _ _ qq326 qq327 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq323 qq329)
                                                                                                              have qq331 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq322 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                              have qq332 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq321 qq329) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq322)
                                                                                                              have qq333 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq321 qq329) qq331 qq332
                                                                                                              have qq334 := Cash.Proof.hmul _ _ _ _ _ qq127 qq127 (Cash.Proof.mulL _ _ _ _ _ _ qq324 qq330 qq333)
                                                                                                              have qq335 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨1000000, 0, 296⟩) rfl
                                                                                                              have qq336 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1000000, 0, 296⟩) (⟨0, 2000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq322) (@Eq.refl Bool true)
                                                                                                              have qq337 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 296⟩) (⟨1000000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq194) rfl
                                                                                                              have qq338 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 296⟩) (⟨1000000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq328) rfl
                                                                                                              have qq339 := Cash.Proof.mulL _ _ _ _ _ _ qq337 qq338 (@Cash.Proof.aj _ _ _ _)
                                                                                                              let qq340 := Cash.Proof.leaf ⟨1000000, 0, 296⟩ qq194
                                                                                                              let qq341 := Cash.Proof.leaf ⟨1000000, 0, 296⟩ qq328
                                                                                                              let qq342 := Cash.Proof.leaf ⟨0, 2000000, 296⟩ qq322
                                                                                                              have qq343 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq340 qq341) qq342
                                                                                                              have qq344 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq334 qq335 (Cash.Proof.mulL _ _ _ _ _ _ qq339 qq336 qq343)
                                                                                                              have qq345 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨31010000, 0, 98⟩) rfl
                                                                                                              have qq346 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31010000, 0, 98⟩) (⟨31010000, 0, 98⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq172) rfl
                                                                                                              have qq347 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qq7 _ _ _ 1 1 qq20) rfl
                                                                                                              have qq348 := @Cash.Proof.hmul (NSA.Obj.El qq2) _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt qq103 qq103 (Cash.Proof.leaf
                                                                                                                ⟨1, 0, 0⟩ qq172) qq144 qq144 qq347
                                                                                                              have qq349 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq348 qq345 qq346
                                                                                                              have qq350 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨2, 0, 2⟩) rfl
                                                                                                              have qq351 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999⟩) (⟨2, 0, 2⟩) (⟨0, 1, 14999⟩) qq20 rfl
                                                                                                              have qq352 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq87) rfl
                                                                                                              have qq353 := Cash.Proof.mulL _ _ _ _ _ _ qq351 qq352 (@Cash.Proof.aj _ _ _ _)
                                                                                                              let qq354 := Cash.Proof.leaf ⟨31010000, 0, 98⟩ qq172
                                                                                                              let qq355 : (NSA.Obj.El qq2) := Cash.Proof.leaf ⟨0, 1, 14999⟩ Cash.Proof.eps
                                                                                                              let qq356 := Cash.Proof.leaf ⟨0, 2, 2⟩ qq87
                                                                                                              have qq357 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq355 qq354) qq356
                                                                                                              have qq358 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq354 qq355) qq357
                                                                                                              have qq359 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq349 (Cash.Proof.hmul _ _ _ _ _ qq92 qq350 qq353) qq358
                                                                                                              let qq360 := Cash.Proof.node qq355 qq340
                                                                                                              have qq361 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq340 qq355) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq360 qq354)
                                                                                                              let qq362 := Cash.Proof.node qq360 qq354
                                                                                                              have qq363 := Cash.Proof.left0 _ _ _ _ _ qq361 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq362 qq341)
                                                                                                              have qq364 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq362 qq341) (Cash.Proof.node qq342 qq356)
                                                                                                              have qq365 := Cash.Proof.both _ _ _ _ _ _ _ qq363 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq342 qq356) qq364
                                                                                                              have qq366 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq344 qq359 qq365
                                                                                                              have qq367 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨397, 0, 296999999⟩) (⟨0, 1, 14999⟩)
                                                                                                                (⟨0, 19403, 296999999⟩) rfl
                                                                                                              have qq368 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq194 (⟨0, 1000000, 296⟩) (⟨1000000, 0, 296⟩) rfl
                                                                                                              let qq369 : (NSA.Obj.El qq2) := Cash.Proof.leaf ⟨0, 19403, 296999999⟩ Cash.Proof.eps
                                                                                                              have qq370 := Cash.Proof.both _ _ _ _ _ _ _ qq367 qq368 (@Cash.Proof.azr (NSA.Obj.El qq2) qq9 qq369)
                                                                                                              have qq371 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq172 (⟨1000000, 0, 296⟩) (⟨31010000, 0, 98⟩) (⟨94030000, 0, 296⟩) rfl
                                                                                                              let qq372 := Cash.Proof.leaf ⟨94030000, 0, 296⟩ qq172
                                                                                                              have qq373 := Cash.Proof.left0 _ _ _ _ _ qq371 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq372 qq272)
                                                                                                              let qq374 := Cash.Proof.node qq372 qq272
                                                                                                              have qq375 := Cash.Proof.left1 _ _ _ _ _ qq373 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq274 qq374)
                                                                                                              let qq376 := Cash.Proof.node qq274 qq374
                                                                                                              have qq377 := Cash.Proof.both _ _ _ _ _ _ _ qq370 qq375 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq369 qq376)
                                                                                                              let qq378 := Cash.Proof.node qq286 qq341
                                                                                                              have qq379 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq286 qq341) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq281 qq378)
                                                                                                              let qq380 := Cash.Proof.node qq369 qq376
                                                                                                              let qq381 := Cash.Proof.node qq281 qq378
                                                                                                              have qq382 := Cash.Proof.both _ _ _ _ _ _ _ qq377 qq379 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq380 qq381)
                                                                                                              let qq383 := Cash.Proof.node qq356 qq32
                                                                                                              have qq384 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq32 qq356) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq342 qq383)
                                                                                                              have qq385 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq380 qq381) (Cash.Proof.node qq342 qq383)
                                                                                                              have qq386 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq317 qq366
                                                                                                                (Cash.Proof.both _ _ _ _ _ _ _ qq382 qq384 qq385)
                                                                                                              have qq387 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨0, 1, 4999⟩) (⟨1, 0, 4999⟩) rfl
                                                                                                              have qq388 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq135 (Cash.Proof.leaf ⟨1, 0, 4999⟩ Cash.Proof.eps)
                                                                                                              have qq389 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qq86)
                                                                                                                (Cash.Proof.normNeg _ _ _ qq80 qq387) qq388
                                                                                                              have qq390 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq389 (And.left l)
                                                                                                              have qq391 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨5000, 0, 0⟩) rfl
                                                                                                              have qq392 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4999⟩) (⟨5000, 0, 0⟩) (⟨1, 0, 0⟩) qq20 rfl
                                                                                                              have qq393 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5000, 0, 0⟩) (⟨5000, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq87) rfl
                                                                                                              have qq394 := Cash.Proof.mulL _ _ _ _ _ _ qq392 qq393 (@Cash.Proof.aj _ _ qq151 _)
                                                                                                              have qq395 := Cash.Proof.preL qq86 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq14)
                                                                                                              have qq396 := Cash.Proof.mLeaf _ _ _ (⟨5000, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 5000, 0⟩) qq395 rfl
                                                                                                              have qq397 := Cash.Proof.preL qq86 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq10)
                                                                                                              have qq398 := Cash.Proof.mLeaf _ _ _ (⟨5000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5000, 0, 0⟩) qq397 rfl
                                                                                                              let qq399 := Cash.Proof.pre qq86 1 qq14
                                                                                                              let qq400 := Cash.Proof.leaf ⟨0, 5000, 0⟩ qq399
                                                                                                              let qq401 := Cash.Proof.pre qq86 1 qq10
                                                                                                              let qq402 := Cash.Proof.leaf ⟨5000, 0, 0⟩ qq401
                                                                                                              have qq403 := Cash.Proof.mulR _ _ _ _ _ _ qq396 qq398 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq400 qq402)
                                                                                                              have qq404 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq14) rfl
                                                                                                              have qq405 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq406 := Cash.Proof.mulR _ _ _ _ _ _ qq404 qq405 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq64 qq16)
                                                                                                              have qq407 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq64 qq402) (Cash.Proof.node qq400 qq16)
                                                                                                              have qq408 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq64 qq402) (@Cash.Proof.ajs
                                                                                                                (NSA.Obj.El qq2) qq9 qq16 qq400) qq407
                                                                                                              have qq409 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq390 qq391 qq394) qq66
                                                                                                                (Cash.Proof.mulL _ _ _ _ _ _ qq406 qq403 qq408)
                                                                                                              have qq410 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨200, 0, 296⟩) rfl
                                                                                                              have qq411 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨200, 0, 296⟩) (⟨0, 200, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq14) rfl
                                                                                                              have qq412 := Cash.Proof.mLeaf _ _ _ (⟨5000, 0, 0⟩) (⟨200, 0, 296⟩) (⟨1000000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq401) (@Eq.refl Bool true)
                                                                                                              let qq413 := Cash.Proof.leaf ⟨1000000, 0, 296⟩ qq401
                                                                                                              have qq414 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨0, 200, 296⟩ qq14) qq413
                                                                                                              have qq415 := Cash.Proof.mLeaf _ _ _ (⟨0, 5000, 0⟩) (⟨200, 0, 296⟩) (⟨0, 1000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq399) (@Eq.refl Bool true)
                                                                                                              have qq416 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨200, 0, 296⟩) (⟨200, 0, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              let qq417 := Cash.Proof.leaf ⟨0, 1000000, 296⟩ qq399
                                                                                                              have qq418 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq417 (Cash.Proof.leaf ⟨200, 0, 296⟩ qq10)
                                                                                                              have qq419 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 200, 296⟩ qq14) qq413)
                                                                                                                (Cash.Proof.node qq417 (Cash.Proof.leaf ⟨200, 0, 296⟩ qq10))
                                                                                                              have qq420 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq411 qq412 qq414)
                                                                                                                (Cash.Proof.mulL _ _ _ _ _ _ qq415 qq416 qq418) qq419
                                                                                                              have qq421 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq409 qq410 qq420
                                                                                                              have qq422 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat (NSA.Obj.El qq2) qq9 10)
                                                                                                              have qq423 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq20 rfl
                                                                                                              have qq424 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) qq20 rfl
                                                                                                              have qq425 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq422 qq423) qq424
                                                                                                              have qq426 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) qq20 rfl
                                                                                                              have qq427 := Cash.Proof.powSucc _ _ _ _ _ qq425 (@Cash.Proof.normNat (NSA.Obj.El qq2) qq9 10) qq426
                                                                                                              have qq428 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) qq20 rfl
                                                                                                              have qq429 := @Cash.Proof.normPowOne (NSA.Obj.El qq2) _ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 1 Cash.Proof.eps))
                                                                                                                (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qq5)
                                                                                                              have qq430 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qq5 _ _ _ 1 1 qq20) (@Eq.refl Bool true)
                                                                                                              have qq431 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (NSA.Obj.El qq2) qq9 qq7)
                                                                                                              let qq432 := Cash.Proof.pre qq5 2 Cash.Proof.eps
                                                                                                              have qq433 := @Cash.Proof.ajs (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq432) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq172)
                                                                                                              have qq434 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq429 qq430)
                                                                                                                (Cash.Proof.powDouble _ _ _ _ qq431 qq347) qq433
                                                                                                              have qq435 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL
                                                                                                                (NSA.Obj.El qq2) qq9 qq172) (@Eq.refl Bool true)
                                                                                                              have qq436 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL
                                                                                                                (NSA.Obj.El qq2) qq9 qq432) (@Eq.refl Bool true)
                                                                                                              have qq437 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨10000000000, 0, 0⟩ qq172) (Cash.Proof.leaf
                                                                                                                ⟨10000000000, 0, 0⟩ qq432)
                                                                                                              have qq438 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq427 qq428) qq434
                                                                                                                (Cash.Proof.mulR _ _ _ _ _ _ qq435 qq436 qq437)
                                                                                                              have qq439 := Cash.Proof.normAdd _ _ _ _ _ qq438 (@Cash.Proof.normZero (NSA.Obj.El qq2) qq9) (@Cash.Proof.azr _ _ _)
                                                                                                              have qq440 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq172 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                                                                                              have qq441 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq432 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                                                                                              have qq442 := @Cash.Proof.both (NSA.Obj.El qq2) _ (Cash.Proof.leaf ⟨10000000000, 0, 0⟩ qq172) (Cash.Proof.leaf
                                                                                                                ⟨10000000000, 0, 0⟩ qq432) (Cash.Proof.leaf ⟨0, 10000000000, 0⟩ qq172) (Cash.Proof.leaf
                                                                                                                ⟨0, 10000000000, 0⟩ qq432) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq440 qq441 qq96
                                                                                                              have qq443 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (NSA.Obj.El qq2) qq9) (Cash.Proof.normNeg _ _ _ qq439 qq442)
                                                                                                                (@Cash.Proof.right0 _ _ _ _ qq151 _ _ (@Cash.Proof.aj _ _ qq151 _) (@Cash.Proof.aj _ _ _ _))
                                                                                                              have qq445 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨9403, 0, 296999999⟩) rfl
                                                                                                              have qq446 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨9403, 0, 296999999⟩) (⟨0, 94030000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq432) (@Eq.refl Bool true)
                                                                                                              have qq447 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9403, 0, 296999999⟩) (⟨9403, 0, 296999999⟩) qq20 rfl
                                                                                                              have qq448 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨9403, 0, 296999999⟩) (⟨0, 94030000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq172) rfl
                                                                                                              let qq449 : (NSA.Obj.El qq2) := Cash.Proof.leaf ⟨9403, 0, 296999999⟩ Cash.Proof.eps
                                                                                                              let qq450 := Cash.Proof.leaf ⟨0, 94030000, 296⟩ qq172
                                                                                                              have qq451 := Cash.Proof.mulL _ _ _ _ _ _ qq447 qq448 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq449 qq450)
                                                                                                              let qq452 := Cash.Proof.leaf ⟨0, 94030000, 296⟩ qq432
                                                                                                              have qq453 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq449 qq450) qq452
                                                                                                              have qq455 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq37) rfl
                                                                                                              have qq456 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq87) rfl
                                                                                                              have qq457 := Cash.Proof.mulR _ _ _ _ _ _ qq455 qq456 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq43 qq135)
                                                                                                              have qq458 := Cash.Proof.preR qqi1 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10)
                                                                                                              have qq459 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) qq458 rfl
                                                                                                              have qq460 := Cash.Proof.preR qq86 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10)
                                                                                                              have qq461 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq460 rfl
                                                                                                              let qq462 := Cash.Proof.pre qqi1 1 qq10
                                                                                                              let qq463 := Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq462
                                                                                                              let qq464 := Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq401
                                                                                                              have qq465 := Cash.Proof.mulR _ _ _ _ _ _ qq459 qq461 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq463 qq464)
                                                                                                              have qq466 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq43 qq464) (Cash.Proof.node qq463 qq135)
                                                                                                              have qq467 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq43 qq464) (@Cash.Proof.ajs
                                                                                                                (NSA.Obj.El qq2) qq9 qq135 qq463) qq466
                                                                                                              have qq468 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨1000000, 0, 0⟩) rfl
                                                                                                              have qq469 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq20 rfl
                                                                                                              have qq470 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq471 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq151 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq10)
                                                                                                              have qq472 := Cash.Proof.hmul _ _ _ _ _ qq28 qq468 (Cash.Proof.mulL _ _ _ _ _ _ qq469 qq470 qq471)
                                                                                                              have qq473 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq472 qq127 (Cash.Proof.mulL _ _ _ _ _ _ qq457 qq465 qq467)
                                                                                                              have qq474 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨2, 0, 296⟩) rfl
                                                                                                              have qq475 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 296⟩) (⟨0, 2, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq37) rfl
                                                                                                              have qq476 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨2, 0, 296⟩) (⟨0, 2000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq401) rfl
                                                                                                              let qq477 := Cash.Proof.leaf ⟨0, 2000000, 296⟩ qq401
                                                                                                              have qq478 := Cash.Proof.mulL _ _ _ _ _ _ qq475 qq476 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq272 qq477)
                                                                                                              have qq479 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨2, 0, 296⟩) (⟨2000000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq462) rfl
                                                                                                              have qq480 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 296⟩) (⟨2, 0, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq87) rfl
                                                                                                              have qq481 := Cash.Proof.mulL _ _ _ _ _ _ qq479 qq480 (@Cash.Proof.aj _ _ _ _)
                                                                                                              let qq482 := Cash.Proof.leaf ⟨2000000, 0, 296⟩ qq462
                                                                                                              let qq483 := Cash.Proof.node qq482 (Cash.Proof.leaf ⟨2, 0, 296⟩ qq87)
                                                                                                              have qq484 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq272 qq477) qq483
                                                                                                              have qq485 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq473 qq474 (Cash.Proof.mulL _ _ _ _ _ _ qq478 qq481 qq484)
                                                                                                              let qq486 := Cash.Proof.node qq450 qq272
                                                                                                              have qq487 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq450 qq272) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq449 qq486)
                                                                                                              let qq488 := Cash.Proof.node qq449 qq486
                                                                                                              let qq489 := Cash.Proof.node qq452 qq477
                                                                                                              have qq490 := Cash.Proof.both _ _ _ _ _ _ _ qq487 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq452 qq477) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq488 qq489)
                                                                                                              have qq491 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq488 qq489) qq483
                                                                                                              have qq493 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq14) rfl
                                                                                                              have qq494 := Cash.Proof.mulR _ _ _ _ _ _ qq493 qq405 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq15 qq16)
                                                                                                              have qq495 := Cash.Proof.preL grain _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq14)
                                                                                                              have qq496 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq495 rfl
                                                                                                              have qq497 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (Cash.Proof.preB grain _ _ _ 1 1 qq20) rfl
                                                                                                              have qq498 := Cash.Proof.mulR _ _ _ _ _ _ qq496 qq497 (@Cash.Proof.ajs _ _ _ _)
                                                                                                              let qq499 := Cash.Proof.pre grain 2 Cash.Proof.eps
                                                                                                              have qq500 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq15 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq499)
                                                                                                              let qq501 := Cash.Proof.pre grain 1 qq14
                                                                                                              let qq502 := Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq501
                                                                                                              have qq503 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq15 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq499))
                                                                                                                (Cash.Proof.node qq502 qq16)
                                                                                                              have qq504 := Cash.Proof.both _ _ _ _ _ _ _ qq500 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq16 qq502) qq503
                                                                                                              have qq505 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq472 qq18 (Cash.Proof.mulL _ _ _ _ _ _ qq494 qq498 qq504)
                                                                                                              have qq506 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨1, 0, 296⟩) rfl
                                                                                                              have qq507 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 296⟩) (⟨1, 0, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq14) rfl
                                                                                                              have qq508 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 296⟩) (⟨0, 1000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq499) rfl
                                                                                                              have qq509 := Cash.Proof.mulL _ _ _ _ _ _ qq507 qq508 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq510 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 296⟩) (⟨0, 1000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq501) rfl
                                                                                                              have qq511 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 296⟩) (⟨1, 0, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq512 := Cash.Proof.mulL _ _ _ _ _ _ qq510 qq511 (@Cash.Proof.aj _ _ _ _)
                                                                                                              let qq513 := Cash.Proof.leaf ⟨1, 0, 296⟩ qq14
                                                                                                              let qq514 := Cash.Proof.leaf ⟨1, 0, 296⟩ qq10
                                                                                                              have qq515 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq513 (Cash.Proof.leaf ⟨0, 1000000, 296⟩ qq499))
                                                                                                                (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 296⟩ qq501) qq514)
                                                                                                              have qq516 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq505 qq506 (Cash.Proof.mulL _ _ _ _ _ _ qq509 qq512 qq515)
                                                                                                              have qq517 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨10000, 0, 0⟩) rfl
                                                                                                              have qq518 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999⟩) (⟨10000, 0, 0⟩) (⟨0, 1, 0⟩) qq20 rfl
                                                                                                              have qq519 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq87) rfl
                                                                                                              have qq520 := Cash.Proof.mulL _ _ _ _ _ _ qq518 qq519 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq521 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq37) rfl
                                                                                                              have qq522 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq87) rfl
                                                                                                              have qq523 := Cash.Proof.mulR _ _ _ _ _ _ qq521 qq522 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq105 qq90)
                                                                                                              have qq524 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) qq325 rfl
                                                                                                              have qq525 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10000, 0⟩) (Cash.Proof.preB qq86 _ _ _ 1 1 qq20) rfl
                                                                                                              let qq526 := Cash.Proof.leaf ⟨10000, 0, 0⟩ qq322
                                                                                                              let qq527 := Cash.Proof.leaf ⟨0, 10000, 0⟩ qq328
                                                                                                              have qq528 := Cash.Proof.mulR _ _ _ _ _ _ qq524 qq525 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq526 qq527)
                                                                                                              have qq529 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq105 qq527) (Cash.Proof.node qq526 qq90)
                                                                                                              have qq530 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq105 qq527) (@Cash.Proof.ajs
                                                                                                                (NSA.Obj.El qq2) qq9 qq90 qq526) qq529
                                                                                                              have qq531 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq92 qq517 qq520) qq127
                                                                                                                (Cash.Proof.mulL _ _ _ _ _ _ qq523 qq528 qq530)
                                                                                                              have qq532 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨200, 0, 296⟩) (⟨200, 0, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq37) rfl
                                                                                                              have qq533 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨200, 0, 296⟩) (⟨0, 2000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq328) rfl
                                                                                                              have qq534 := Cash.Proof.mulL _ _ _ _ _ _ qq532 qq533 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq535 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨200, 0, 296⟩) (⟨2000000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq322) rfl
                                                                                                              have qq536 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨200, 0, 296⟩) (⟨0, 200, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq87) rfl
                                                                                                              let qq537 := Cash.Proof.leaf ⟨2000000, 0, 296⟩ qq322
                                                                                                              let qq538 := Cash.Proof.leaf ⟨0, 200, 296⟩ qq87
                                                                                                              have qq539 := Cash.Proof.mulL _ _ _ _ _ _ qq535 qq536 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq537 qq538)
                                                                                                              let qq540 := Cash.Proof.leaf ⟨0, 2000000, 296⟩ qq328
                                                                                                              have qq541 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node (Cash.Proof.leaf ⟨200, 0, 296⟩ qq37) qq540)
                                                                                                                (Cash.Proof.node qq537 qq538)
                                                                                                              have qq542 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq531 qq410 (Cash.Proof.mulL _ _ _ _ _ _ qq534 qq539 qq541)
                                                                                                              have qq543 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qqi2 _ _ _ 1 1 qq20) rfl
                                                                                                              have qq544 := Cash.Proof.preR grain _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq14)
                                                                                                              have qq545 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq544 rfl
                                                                                                              have qq546 := Cash.Proof.mulR _ _ _ _ _ _ qq543 qq545 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq547 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq495 rfl
                                                                                                              have qq548 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB grain _ _ _ 1 1 qq20) rfl
                                                                                                              have qq549 := Cash.Proof.mulR _ _ _ _ _ _ qq547 qq548 (@Cash.Proof.ajs _ _ _ _)
                                                                                                              have qq550 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq223) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq499)
                                                                                                              have qq551 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq501 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                              have qq552 := Cash.Proof.both _ _ _ _ _ _ _ qq550 qq551 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq553 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq546 qq549 qq552)
                                                                                                              have qq554 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨250000, 0, 296⟩) rfl
                                                                                                              have qq555 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨250000, 0, 296⟩) (⟨0, 500000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq501) rfl
                                                                                                              have qq556 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨250000, 0, 296⟩) (⟨250000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq223) rfl
                                                                                                              have qq557 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨250000, 0, 296⟩) (⟨250000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq499) rfl
                                                                                                              have qq558 := Cash.Proof.mulL _ _ _ _ _ _ qq556 qq557 (@Cash.Proof.aj _ _ _ _)
                                                                                                              let qq559 := Cash.Proof.leaf ⟨250000, 0, 296⟩ qq223
                                                                                                              have qq560 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq559 (Cash.Proof.leaf ⟨250000, 0, 296⟩ qq499))
                                                                                                                (Cash.Proof.leaf ⟨0, 500000, 296⟩ qq501)
                                                                                                              have qq561 := Cash.Proof.hmul _ _ _ _ _ qq553 qq554 (Cash.Proof.mulL _ _ _ _ _ _ qq558 qq555 qq560)
                                                                                                              have qq562 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq542 qq561 (@Cash.Proof.both _ _ _ _ _ _ _ _ _
                                                                                                                (@Cash.Proof.both _ _ _ qq540 qq559 _ _ _ _ (@Cash.Proof.ajs _ _ _ qq559) (@Cash.Proof.aj _ _ qq540 _) (@Cash.Proof.aj _ _ _ _))
                                                                                                                (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                                                                                              have qq563 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq499 (⟨0, 1000000, 296⟩) (⟨250000, 0, 296⟩) (⟨0, 250000, 98⟩) rfl
                                                                                                              let qq564 := Cash.Proof.leaf ⟨0, 250000, 98⟩ qq499
                                                                                                              let qq565 := Cash.Proof.node qq540 qq564
                                                                                                              have qq566 := @Cash.Proof.right1 (NSA.Obj.El qq2) _ qq540 (Cash.Proof.leaf ⟨250000, 0, 296⟩ qq499) (Cash.Proof.leaf
                                                                                                                ⟨0, 1000000, 296⟩ qq499) qq564 qq565 qq563 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq540 qq564)
                                                                                                              have qq567 := Cash.Proof.left1 _ _ _ _ _ qq566 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq513 qq565)
                                                                                                              let qq568 := Cash.Proof.node qq559 (Cash.Proof.leaf ⟨200, 0, 296⟩ qq37)
                                                                                                              let qq569 := Cash.Proof.node qq513 qq565
                                                                                                              have qq570 := Cash.Proof.right1 _ _ _ _ _ qq567 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq568 qq569)
                                                                                                              have qq571 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq501 (⟨0, 1000000, 296⟩) (⟨0, 500000, 296⟩) (⟨0, 500000, 98⟩) rfl
                                                                                                              let qq572 := Cash.Proof.node qq538 qq514
                                                                                                              have qq573 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq514 qq538) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq537 qq572)
                                                                                                              let qq574 := Cash.Proof.leaf ⟨0, 500000, 98⟩ qq501
                                                                                                              let qq575 := Cash.Proof.node qq537 qq572
                                                                                                              have qq576 := Cash.Proof.both _ _ _ _ _ _ _ qq571 qq573 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq574 qq575)
                                                                                                              have qq577 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq568 qq569) (Cash.Proof.node qq574 qq575)
                                                                                                              have qq578 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq516 qq562
                                                                                                                (Cash.Proof.both _ _ _ _ _ _ _ qq570 qq576 qq577)
                                                                                                              have qq579 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq37 (⟨0, 2, 296⟩) (⟨200, 0, 296⟩) (⟨2, 0, 2⟩) rfl
                                                                                                              have qq580 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq450 (Cash.Proof.leaf ⟨2, 0, 2⟩ qq37)
                                                                                                              let qq581 := Cash.Proof.node qq450 (Cash.Proof.leaf ⟨2, 0, 2⟩ qq37)
                                                                                                              have qq582 := @Cash.Proof.left1 (NSA.Obj.El qq2) _ qq450 qq272 (Cash.Proof.leaf ⟨200, 0, 296⟩ qq37) (Cash.Proof.leaf
                                                                                                                ⟨2, 0, 2⟩ qq37) qq581 qq579 qq580
                                                                                                              have qq583 := Cash.Proof.right1 _ _ _ _ _ qq582 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq559 qq581)
                                                                                                              let qq584 := Cash.Proof.node qq559 qq581
                                                                                                              have qq585 := Cash.Proof.left1 _ _ _ _ _ qq583 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq449 qq584)
                                                                                                              let qq586 := Cash.Proof.node qq477 qq565
                                                                                                              have qq587 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq477 qq565) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq452 qq586)
                                                                                                              let qq588 := Cash.Proof.node qq452 qq586
                                                                                                              have qq589 := Cash.Proof.right1 _ _ _ _ _ qq587 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq513 qq588)
                                                                                                              let qq590 := Cash.Proof.node qq449 qq584
                                                                                                              have qq591 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq590 (Cash.Proof.node qq513 qq588)
                                                                                                              have qq592 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq87 (⟨2, 0, 296⟩) (⟨0, 200, 296⟩) (⟨0, 2, 2⟩) rfl
                                                                                                              let qq593 := Cash.Proof.node qq356 qq514
                                                                                                              have qq594 := @Cash.Proof.right0 (NSA.Obj.El qq2) _ qq538 qq514 (Cash.Proof.leaf ⟨2, 0, 296⟩ qq87) qq356 qq593 qq592
                                                                                                                (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq356 qq514)
                                                                                                              let qq595 := Cash.Proof.node qq537 qq482
                                                                                                              have qq596 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq482 qq537) qq594 (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq595 qq593)
                                                                                                              have qq597 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq574 (Cash.Proof.node qq595 qq593)
                                                                                                              have qq598 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq585 qq589 qq591)
                                                                                                                (Cash.Proof.right1 _ _ _ _ _ qq596 qq597) (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq600 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq14 (⟨0, 200, 296⟩) (⟨1, 0, 296⟩) (⟨0, 199, 296⟩) rfl
                                                                                                              have qq601 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq401 (⟨1000000, 0, 296⟩) (⟨0, 2000000, 296⟩) (⟨0, 1000000, 296⟩) rfl
                                                                                                              let qq602 := Cash.Proof.leaf ⟨0, 1000000, 296⟩ qq401
                                                                                                              have qq603 := Cash.Proof.right0 _ _ _ _ _ qq601 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq602 qq565)
                                                                                                              let qq604 := Cash.Proof.node qq602 qq565
                                                                                                              have qq605 := Cash.Proof.right1 _ _ _ _ _ qq603 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq452 qq604)
                                                                                                              let qq606 := Cash.Proof.node qq452 qq604
                                                                                                              have qq607 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨0, 199, 296⟩ qq14) qq606
                                                                                                              have qq608 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq590 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 199, 296⟩ qq14) qq606)
                                                                                                              have qq609 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq600 qq605 qq607) qq608
                                                                                                              have qq610 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨200, 0, 296⟩) (⟨1, 0, 296⟩) (⟨67, 0, 98⟩) rfl
                                                                                                              have qq611 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq356 (Cash.Proof.leaf ⟨67, 0, 98⟩ qq10)
                                                                                                              let qq612 := Cash.Proof.node qq356 (Cash.Proof.leaf ⟨67, 0, 98⟩ qq10)
                                                                                                              have qq613 := @Cash.Proof.right1 (NSA.Obj.El qq2) _ qq356 qq514 (Cash.Proof.leaf ⟨200, 0, 296⟩ qq10) (Cash.Proof.leaf
                                                                                                                ⟨67, 0, 98⟩ qq10) qq612 qq610 qq611
                                                                                                              have qq614 := Cash.Proof.right1 _ _ _ _ _ qq613 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq595 qq612)
                                                                                                              let qq615 := Cash.Proof.node qq417 qq574
                                                                                                              have qq616 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq615 (Cash.Proof.node qq595 qq612)
                                                                                                              have qq617 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq417 qq574) qq614 qq616
                                                                                                              have qq618 := Cash.Proof.both _ _ _ _ _ _ _ qq609 qq617 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq620 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨0, 19403, 296999999⟩) (⟨9403, 0, 296999999⟩)
                                                                                                                (⟨0, 1, 29699⟩) rfl
                                                                                                              have qq621 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq223 (⟨0, 1000000, 296⟩) (⟨250000, 0, 296⟩) (⟨0, 250000, 98⟩) rfl
                                                                                                              have qq622 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq172 (⟨94030000, 0, 296⟩) (⟨0, 94030000, 296⟩) rfl
                                                                                                              have qq623 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq37 (⟨0, 2, 296⟩) (⟨2, 0, 2⟩) (⟨196, 0, 296⟩) rfl
                                                                                                              let qq624 := Cash.Proof.leaf ⟨196, 0, 296⟩ qq37
                                                                                                              have qq625 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq372 qq272 qq450 (Cash.Proof.leaf
                                                                                                                ⟨2, 0, 2⟩ qq37) Cash.Proof.z qq624 qq624 qq622 qq623 (@Cash.Proof.azl (NSA.Obj.El qq2) qq9 qq624)
                                                                                                              have qq626 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨0, 250000, 98⟩ qq223) qq624
                                                                                                              have qq627 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq274 qq374 qq559 qq581 (Cash.Proof.leaf ⟨0, 250000, 98⟩ qq223) qq624
                                                                                                                (Cash.Proof.node (Cash.Proof.leaf ⟨0, 250000, 98⟩ qq223) qq624) qq621 qq625 qq626
                                                                                                              have qq628 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.leaf ⟨0, 1, 29699⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
                                                                                                                ⟨0, 250000, 98⟩ qq223) qq624)
                                                                                                              have qq629 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq14 (⟨2, 0, 296⟩) (⟨0, 199, 296⟩) (⟨0, 197, 296⟩) rfl
                                                                                                              have qq630 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq328 (⟨1000000, 0, 296⟩) (⟨0, 2000000, 296⟩) (⟨0, 1000000, 296⟩) rfl
                                                                                                              let qq631 := Cash.Proof.leaf ⟨0, 1000000, 296⟩ qq328
                                                                                                              have qq632 := Cash.Proof.right0 _ _ _ _ _ qq630 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq631 qq564)
                                                                                                              let qq633 := Cash.Proof.node qq631 qq564
                                                                                                              have qq634 := Cash.Proof.right1 _ _ _ _ _ qq632 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq602 qq633)
                                                                                                              have qq635 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq452 qq286) (Cash.Proof.node qq602 qq633)
                                                                                                              have qq636 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq286 qq452) qq634 qq635
                                                                                                              have qq637 := Cash.Proof.both _ _ _ _ _ _ _ qq629 qq636 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq638 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq620 qq627 qq628) qq637 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq639 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq322 (⟨0, 2000000, 296⟩) (⟨2000000, 0, 296⟩) rfl
                                                                                                              have qq640 := @Cash.Proof.right0 (NSA.Obj.El qq2) _ qq537 qq482 qq342 Cash.Proof.z qq482 qq639 (@Cash.Proof.azl
                                                                                                                (NSA.Obj.El qq2) qq9 qq482)
                                                                                                              have qq641 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq87 (⟨0, 2, 2⟩) (⟨0, 2, 2⟩) (⟨0, 4, 2⟩) rfl
                                                                                                              have qq642 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨0, 398, 296⟩) (⟨67, 0, 98⟩) (⟨0, 197, 296⟩) rfl
                                                                                                              have qq643 := Cash.Proof.both _ _ _ _ _ _ _ qq641 qq642 (@Cash.Proof.aj _ _ _ _)
                                                                                                              let qq644 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 2⟩ qq87) (Cash.Proof.leaf ⟨0, 197, 296⟩ qq10)
                                                                                                              have qq645 := Cash.Proof.both _ _ _ _ _ _ _ qq640 qq643 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq482 qq644)
                                                                                                              have qq646 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq615 (Cash.Proof.node qq482 qq644)
                                                                                                              have qq647 := Cash.Proof.both _ _ _ _ _ _ _ qq638 (Cash.Proof.right1 _ _ _ _ _ qq645 qq646) (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq649 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq14) rfl
                                                                                                              have qq650 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              have qq651 := Cash.Proof.mulR _ _ _ _ _ _ qq649 qq650 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq64 qq25)
                                                                                                              have qq652 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10000, 0⟩) qq395 rfl
                                                                                                              have qq653 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10000, 0⟩) qq397 rfl
                                                                                                              let qq654 := Cash.Proof.leaf ⟨0, 10000, 0⟩ qq399
                                                                                                              let qq655 := Cash.Proof.leaf ⟨0, 10000, 0⟩ qq401
                                                                                                              have qq656 := Cash.Proof.mulR _ _ _ _ _ _ qq652 qq653 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq654 qq655)
                                                                                                              have qq657 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq64 qq655) (Cash.Proof.node qq654 qq25)
                                                                                                              have qq658 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq64 qq655) (@Cash.Proof.ajs
                                                                                                                (NSA.Obj.El qq2) qq9 qq25 qq654) qq657
                                                                                                              have qq659 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq92 qq517 qq520) qq18
                                                                                                                (Cash.Proof.mulL _ _ _ _ _ _ qq651 qq656 qq658)
                                                                                                              have qq660 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨100, 0, 296⟩) rfl
                                                                                                              have qq661 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 296⟩) (⟨0, 100, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq14) rfl
                                                                                                              have qq662 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨100, 0, 296⟩) (⟨0, 1000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq401) rfl
                                                                                                              let qq663 := Cash.Proof.leaf ⟨0, 100, 296⟩ qq14
                                                                                                              have qq664 := @Cash.Proof.mulL (NSA.Obj.El qq2) _ qq64 qq655 (Cash.Proof.leaf ⟨100, 0, 296⟩ Cash.Proof.eps) qq663 qq602
                                                                                                                (Cash.Proof.node qq663 qq602) qq661 qq662 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq663 qq602)
                                                                                                              have qq665 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨100, 0, 296⟩) (⟨0, 1000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq399) rfl
                                                                                                              have qq666 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 296⟩) (⟨0, 100, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq10) rfl
                                                                                                              let qq667 := Cash.Proof.leaf ⟨0, 100, 296⟩ qq10
                                                                                                              have qq668 := @Cash.Proof.mulL (NSA.Obj.El qq2) _ qq654 qq25 (Cash.Proof.leaf ⟨100, 0, 296⟩ Cash.Proof.eps) qq417 qq667
                                                                                                                (Cash.Proof.node qq417 qq667) qq665 qq666 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq417 qq667)
                                                                                                              have qq669 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq663 qq602) (Cash.Proof.node qq417 qq667)
                                                                                                              have qq670 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq659 qq660 (Cash.Proof.mulL _ _ _ _ _ _ qq664 qq668 qq669)
                                                                                                              have qq671 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq544 rfl
                                                                                                              have qq672 := Cash.Proof.mulR _ _ _ _ _ _ qq543 qq671 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq673 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq495 rfl
                                                                                                              have qq674 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB grain _ _ _ 1 1 qq20) rfl
                                                                                                              have qq675 := Cash.Proof.mulR _ _ _ _ _ _ qq673 qq674 (@Cash.Proof.ajs _ _ _ _)
                                                                                                              have qq676 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq501 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                              have qq677 := Cash.Proof.both _ _ _ _ _ _ _ qq550 qq676 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq678 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq672 qq675 qq677)
                                                                                                              have qq679 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨250000, 0, 98⟩) rfl
                                                                                                              have qq680 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨250000, 0, 98⟩) (⟨500000, 0, 98⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq501) rfl
                                                                                                              have qq681 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨250000, 0, 98⟩) (⟨250000, 0, 98⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq223) rfl
                                                                                                              have qq682 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨250000, 0, 98⟩) (⟨250000, 0, 98⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq499) rfl
                                                                                                              let qq683 := Cash.Proof.leaf ⟨250000, 0, 98⟩ qq223
                                                                                                              let qq684 := Cash.Proof.leaf ⟨250000, 0, 98⟩ qq499
                                                                                                              have qq685 := Cash.Proof.mulL _ _ _ _ _ _ qq681 qq682 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq683 qq684)
                                                                                                              let qq686 := Cash.Proof.leaf ⟨500000, 0, 98⟩ qq501
                                                                                                              have qq687 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq683 qq684) qq686
                                                                                                              have qq688 := Cash.Proof.hmul _ _ _ _ _ qq678 qq679 (Cash.Proof.mulL _ _ _ _ _ _ qq685 qq680 qq687)
                                                                                                              let qq689 := Cash.Proof.node qq602 qq684
                                                                                                              have qq690 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq602 qq684) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq663 qq689)
                                                                                                              let qq691 := Cash.Proof.node qq663 qq689
                                                                                                              have qq692 := Cash.Proof.right1 _ _ _ _ _ qq690 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq683 qq691)
                                                                                                              let qq693 := Cash.Proof.node qq417 qq686
                                                                                                              have qq694 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq417 qq686) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq693 qq667)
                                                                                                              have qq695 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq683 qq691) (Cash.Proof.node qq693 qq667)
                                                                                                              have qq696 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq670 qq688
                                                                                                                (Cash.Proof.both _ _ _ _ _ _ _ qq692 qq694 qq695)
                                                                                                              have qq697 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El qq2) qq9 qq87) rfl
                                                                                                              have qq698 := Cash.Proof.mulR _ _ _ _ _ _ qq189 qq697 (@Cash.Proof.aj _ _ qq151 _)
                                                                                                              have qq699 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq87) rfl
                                                                                                              have qq700 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨100000000, 0, 0⟩) (Cash.Proof.preB qq86 _ _ _ 1 1 qq20) rfl
                                                                                                              have qq701 := Cash.Proof.mulR _ _ _ _ _ _ qq699 qq700 (@Cash.Proof.ajs _ _ _ _)
                                                                                                              have qq702 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq87 (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨20000, 0, 0⟩) rfl
                                                                                                              let qq703 := Cash.Proof.leaf ⟨100000000, 0, 0⟩ qq328
                                                                                                              have qq704 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq151 qq703) (Cash.Proof.leaf ⟨20000, 0, 0⟩ qq87)
                                                                                                              have qq705 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq151 qq703) qq702 qq704
                                                                                                              have qq706 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq698 qq701 qq705)
                                                                                                              have qq707 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨1, 0, 29699⟩) rfl
                                                                                                              have qq708 := Cash.Proof.mLeaf _ _ _ (⟨20000, 0, 0⟩) (⟨1, 0, 29699⟩) (⟨200, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq87) rfl
                                                                                                              have qq709 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 29699⟩) (⟨1, 0, 29699⟩) qq20 rfl
                                                                                                              have qq710 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 29699⟩) (⟨1000000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq328) rfl
                                                                                                              let qq711 : (NSA.Obj.El qq2) := Cash.Proof.leaf ⟨1, 0, 29699⟩ Cash.Proof.eps
                                                                                                              have qq712 := Cash.Proof.mulL _ _ _ _ _ _ qq709 qq710 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq711 qq341)
                                                                                                              let qq713 := Cash.Proof.leaf ⟨200, 0, 296⟩ qq87
                                                                                                              have qq714 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq711 qq341) qq713
                                                                                                              have qq715 := Cash.Proof.hmul _ _ _ _ _ qq706 qq707 (Cash.Proof.mulL _ _ _ _ _ _ qq712 qq708 qq714)
                                                                                                              have qq716 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq213 rfl
                                                                                                              have qq717 := Cash.Proof.preR qq86 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq14)
                                                                                                              have qq718 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq717 rfl
                                                                                                              let qq719 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq202
                                                                                                              let qq720 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq399
                                                                                                              have qq721 := Cash.Proof.mulR _ _ _ _ _ _ qq716 qq718 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq719 qq720)
                                                                                                              have qq722 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq458 rfl
                                                                                                              have qq723 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq460 rfl
                                                                                                              let qq724 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq462
                                                                                                              let qq725 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq401
                                                                                                              have qq726 := Cash.Proof.mulR _ _ _ _ _ _ qq722 qq723 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq724 qq725)
                                                                                                              have qq727 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq719 qq725) (Cash.Proof.node qq720 qq724)
                                                                                                              have qq728 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq719 qq725) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq720 qq724) qq727
                                                                                                              have qq729 := Cash.Proof.hmul _ _ _ _ _ qq18 qq127 (Cash.Proof.mulL _ _ _ _ _ _ qq721 qq726 qq728)
                                                                                                              have qq730 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨2000000, 0, 296⟩) rfl
                                                                                                              have qq731 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2000000, 0, 296⟩) (⟨0, 2000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq202) rfl
                                                                                                              have qq732 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000000, 0, 296⟩) (⟨2000000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq401) rfl
                                                                                                              let qq733 := Cash.Proof.leaf ⟨0, 2000000, 296⟩ qq202
                                                                                                              let qq734 := Cash.Proof.leaf ⟨2000000, 0, 296⟩ qq401
                                                                                                              have qq735 := Cash.Proof.mulL _ _ _ _ _ _ qq731 qq732 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq733 qq734)
                                                                                                              have qq736 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000000, 0, 296⟩) (⟨2000000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq399) rfl
                                                                                                              have qq737 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2000000, 0, 296⟩) (⟨0, 2000000, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq462) rfl
                                                                                                              let qq738 := Cash.Proof.leaf ⟨2000000, 0, 296⟩ qq399
                                                                                                              let qq739 := Cash.Proof.leaf ⟨0, 2000000, 296⟩ qq462
                                                                                                              have qq740 := Cash.Proof.mulL _ _ _ _ _ _ qq736 qq737 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq738 qq739)
                                                                                                              have qq741 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq733 qq734) (Cash.Proof.node qq738 qq739)
                                                                                                              have qq742 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq729 qq730 (Cash.Proof.mulL _ _ _ _ _ _ qq735 qq740 qq741)
                                                                                                              let qq743 := Cash.Proof.node qq734 qq341
                                                                                                              have qq744 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq341 qq734) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq733 qq743)
                                                                                                              let qq745 := Cash.Proof.node qq733 qq743
                                                                                                              have qq746 := Cash.Proof.left1 _ _ _ _ _ qq744 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq711 qq745)
                                                                                                              let qq747 := Cash.Proof.node qq739 qq713
                                                                                                              have qq748 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq713 qq739) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq738 qq747)
                                                                                                              have qq749 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq711 qq745) (Cash.Proof.node qq738 qq747)
                                                                                                              have qq750 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq715 qq742
                                                                                                                (Cash.Proof.both _ _ _ _ _ _ _ qq746 qq748 qq749)
                                                                                                              have qq751 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨196, 0, 296⟩) rfl
                                                                                                              have qq752 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨196, 0, 296⟩) (⟨0, 196, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq37) rfl
                                                                                                              have qq753 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨196, 0, 296⟩) (⟨196, 0, 296⟩) (@Cash.Proof.epsR (NSA.Obj.El qq2) qq9 qq87) rfl
                                                                                                              have qq754 := Cash.Proof.mulL _ _ _ _ _ _ qq752 qq753 (@Cash.Proof.aj _ _ _ _)
                                                                                                              have qq755 := @Cash.Proof.hpos (NSA.Obj.El qq2) qq9 (⟨94030000, 0, 296⟩) rfl
                                                                                                              have qq756 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨94030000, 0, 296⟩) (⟨94030000, 0, 296⟩) (@Cash.Proof.epsR
                                                                                                                (NSA.Obj.El qq2) qq9 qq432) rfl
                                                                                                              have qq757 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.hsq _ _ qq430) qq755 qq756
                                                                                                              let qq758 := Cash.Proof.leaf ⟨0, 196, 296⟩ qq37
                                                                                                              let qq759 := Cash.Proof.leaf ⟨94030000, 0, 296⟩ qq432
                                                                                                              have qq760 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq758 qq759) (Cash.Proof.leaf ⟨196, 0, 296⟩ qq87)
                                                                                                              have qq761 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq758 qq759) qq760
                                                                                                              have qq762 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _
                                                                                                                (Cash.Proof.hmul _ _ _ _ _ qq127 qq751 qq754) qq757 qq761
                                                                                                              let qq763 := Cash.Proof.node qq759 qq733
                                                                                                              have qq764 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq733 qq759) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq763 qq743)
                                                                                                              let qq765 := Cash.Proof.node qq711 qq758
                                                                                                              let qq766 := Cash.Proof.node qq763 qq743
                                                                                                              have qq767 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq711 qq758) qq764 (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq765 qq766)
                                                                                                              have qq768 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq87 (⟨200, 0, 296⟩) (⟨196, 0, 296⟩) (⟨4, 0, 2⟩) rfl
                                                                                                              let qq769 := Cash.Proof.leaf ⟨4, 0, 2⟩ qq87
                                                                                                              have qq770 := Cash.Proof.left1 _ _ _ _ _ qq768 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq739 qq769)
                                                                                                              let qq771 := Cash.Proof.node qq739 qq769
                                                                                                              have qq772 := Cash.Proof.left1 _ _ _ _ _ qq770 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq738 qq771)
                                                                                                              have qq773 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq765 qq766) (Cash.Proof.node qq738 qq771)
                                                                                                              have qq774 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq750 qq762
                                                                                                                (Cash.Proof.both _ _ _ _ _ _ _ qq767 qq772 qq773)
                                                                                                              have qq775 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq401 (⟨0, 1000000, 296⟩) (⟨2000000, 0, 296⟩) (⟨1000000, 0, 296⟩) rfl
                                                                                                              let qq776 := Cash.Proof.node qq341 qq684
                                                                                                              have qq777 := Cash.Proof.both _ _ _ _ _ _ _ qq775 (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq684 qq341) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq413 qq776)
                                                                                                              let qq778 := Cash.Proof.node qq413 qq776
                                                                                                              have qq779 := Cash.Proof.right1 _ _ _ _ _ qq777 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq763 qq778)
                                                                                                              let qq780 := Cash.Proof.node qq763 qq778
                                                                                                              have qq781 := Cash.Proof.left1 _ _ _ _ _ qq779 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq663 qq780)
                                                                                                              let qq782 := Cash.Proof.node qq683 qq758
                                                                                                              have qq783 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq683 qq758) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq711 qq782)
                                                                                                              let qq784 := Cash.Proof.node qq711 qq782
                                                                                                              let qq785 := Cash.Proof.node qq663 qq780
                                                                                                              have qq786 := Cash.Proof.both _ _ _ _ _ _ _ qq783 qq781 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq784 qq785)
                                                                                                              have qq787 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq399 (⟨0, 1000000, 296⟩) (⟨2000000, 0, 296⟩) (⟨1000000, 0, 296⟩) rfl
                                                                                                              let qq788 := Cash.Proof.leaf ⟨1000000, 0, 296⟩ qq399
                                                                                                              have qq789 := Cash.Proof.left0 _ _ _ _ _ qq787 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq788 qq686)
                                                                                                              let qq790 := Cash.Proof.node qq769 qq667
                                                                                                              have qq791 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El qq2) qq9 qq667 qq769) (@Cash.Proof.aj
                                                                                                                (NSA.Obj.El qq2) qq9 qq739 qq790)
                                                                                                              let qq792 := Cash.Proof.node qq788 qq686
                                                                                                              let qq793 := Cash.Proof.node qq739 qq790
                                                                                                              have qq794 := Cash.Proof.both _ _ _ _ _ _ _ qq789 qq791 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq792 qq793)
                                                                                                              have qq795 := @Cash.Proof.aj (NSA.Obj.El qq2) qq9 (Cash.Proof.node qq784 qq785) (Cash.Proof.node qq792 qq793)
                                                                                                              have qq796 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq696 qq774
                                                                                                                (Cash.Proof.both _ _ _ _ _ _ _ qq786 qq794 qq795)
                                                                                                              have qq797 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq14 (⟨0, 197, 296⟩) (⟨0, 100, 296⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq798 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq432 (⟨0, 94030000, 296⟩) (⟨94030000, 0, 296⟩) rfl
                                                                                                              have qq799 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq202 (⟨2000000, 0, 296⟩) (⟨0, 2000000, 296⟩) rfl
                                                                                                              have qq800 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq452 qq286 qq759 qq733 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq798 qq799 qq96
                                                                                                              have qq801 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq401 (⟨0, 1000000, 296⟩) (⟨1000000, 0, 296⟩) rfl
                                                                                                              have qq802 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq328 (⟨0, 1000000, 296⟩) (⟨1000000, 0, 296⟩) rfl
                                                                                                              have qq803 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq499 (⟨0, 250000, 98⟩) (⟨250000, 0, 98⟩) rfl
                                                                                                              have qq804 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq602 qq633 qq413 qq776 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq801
                                                                                                                (Cash.Proof.both _ _ _ _ _ _ _ qq802 qq803 qq96) qq96
                                                                                                              have qq805 := @Cash.Proof.both (NSA.Obj.El qq2) _ (Cash.Proof.node qq452 qq286)
                                                                                                                (Cash.Proof.node qq602 qq633) qq763 qq778 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq800 qq804 qq96
                                                                                                              have qq806 := Cash.Proof.both _ _ _ _ _ _ _ qq797 qq805 (@Cash.Proof.azr (NSA.Obj.El qq2) qq9 qq64)
                                                                                                              have qq807 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 Cash.Proof.eps (⟨0, 1, 29699⟩) (⟨1, 0, 29699⟩) rfl
                                                                                                              have qq808 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq223 (⟨0, 250000, 98⟩) (⟨250000, 0, 98⟩) rfl
                                                                                                              have qq809 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq37 (⟨196, 0, 296⟩) (⟨0, 196, 296⟩) rfl
                                                                                                              have qq810 := Cash.Proof.both _ _ _ _ _ _ _ qq807 (Cash.Proof.both _ _ _ _ _ _ _ qq808 qq809 qq96) qq96
                                                                                                              have qq811 := Cash.Proof.both _ _ _ _ _ _ _ qq810 qq806 (@Cash.Proof.azl (NSA.Obj.El qq2) qq9 qq64)
                                                                                                              have qq812 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq399 (⟨0, 1000000, 296⟩) (⟨1000000, 0, 296⟩) rfl
                                                                                                              have qq813 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq501 (⟨0, 500000, 98⟩) (⟨500000, 0, 98⟩) rfl
                                                                                                              have qq814 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq417 qq574 qq788 qq686 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq812 qq813 qq96
                                                                                                              have qq815 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq462 (⟨2000000, 0, 296⟩) (⟨0, 2000000, 296⟩) rfl
                                                                                                              have qq816 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) qq9 qq87 (⟨0, 4, 2⟩) (⟨4, 0, 2⟩) rfl
                                                                                                              have qq817 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) qq9 qq10 (⟨0, 197, 296⟩) (⟨0, 100, 296⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have qq818 := Cash.Proof.both _ _ _ _ _ _ _ qq816 qq817 (@Cash.Proof.azl (NSA.Obj.El qq2) qq9 qq25)
                                                                                                              have qq819 := Cash.Proof.both _ _ _ _ _ _ _ qq815 qq818 (@Cash.Proof.azl (NSA.Obj.El qq2) qq9 qq25)
                                                                                                              have qq820 := @Cash.Proof.both (NSA.Obj.El qq2) _ qq615
                                                                                                                (Cash.Proof.node qq482 qq644) qq792 qq793 Cash.Proof.z qq25 qq25 qq814 qq819 (@Cash.Proof.azl (NSA.Obj.El qq2) qq9 qq25)
                                                                                                              have qq821 := Cash.Proof.both _ _ _ _ _ _ _ qq811 qq820 (@Cash.Proof.aj (NSA.Obj.El qq2) qq9 qq64 qq25)
                                                                                                              have qq824 := fun (qq1 : (¬1 ≤ 10 ^ 10 * (qq5 ^ 2 + qq7 ^ 2) + 0 :)) =>
                                                                                                                have qq444 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq443 (@Cash.Proof.negLE _ _ _ _ qq1) :);
                                                                                                                have qq454 := (Cash.Proof.hmul _ _ _ _ _ qq444 qq445 (Cash.Proof.mulL _ _ _ _ _ _ qq451 qq446 qq453) :);
                                                                                                                have qq492 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq454 qq485
                                                                                                                (Cash.Proof.right0 _ _ _ _ _ qq490 qq491) :);
                                                                                                                have qq599 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq492 qq578 qq598 :);
                                                                                                                have qq619 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq421 qq599 qq618 :);
                                                                                                                have qq648 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq386 qq619 qq647 :);
                                                                                                                have qq822 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq648 qq796 qq821 :);
                                                                                                                have qq823 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq18 qq822 (Cash.Proof.both _ _ _ _ _ _ _ qq62 qq11 qq96) :);
                                                                                                                (Cash.Proof.hfalse qq823 :)
                                                                                                              exact Classical.byContradiction qq824))

theorem near (x y : V.Flag) (u : x.Within (-grain) grain) :
    x.excess (g.trim y) 2 = 0 := by
  have : grain < 1/1000000 := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                  let q3 : (NSA.Obj.El (fixed ℝ)) := 1 / 1000000
                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                  let q7 := Tropic.Step.one q6
                                  have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                  let q10 := Tropic.Step.two q6
                                  let q11 := Q 509999970
                                  let q12 := 1 / q11
                                  have q13 := Tropic.spot_intro q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) 0 q7 10000003 rfl rfl
                                  have q14 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.ofOne _ _ _ q13)
                                  have q16 := Tropic.Step.inv_good q6 q11 (Tropic.Op.inv q6 q11) rfl true true
                                  have q19 := fun (q15 : Tropic.Good q6 false false q11) => have q17 := (Iff.mpr (@Tropic.Step.inv_good q6 q11 _ rfl _ _) q15 :);
                                    (@Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _)) (Iff.mp q16 (Tropic.Step.of_zero _ _ true q17)) :)
                                  have q20 := Tropic.spot_intro q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) 1 q11 10000003 rfl rfl
                                  have q21 := Tropic.spot_intro q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) 2 (Tropic.Op.inv q6 q11) 10000003 rfl rfl
                                  have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.inv q6 q11)
                                  have q23 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q20 _ _ q21 q22 q19)
                                  have q25 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 _ q12 _ (@Tropic.spot_intro q6 _ 3 q12 10000003 rfl rfl) _ _ q21 1 1 (@Tropic.Op.scaleMul q6 q7 _ q12 1 1 (@Tropic.Op.divRow q6 q7 q11)
                                    (@Tropic.Op.oneRow q6)))
                                  have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q25 1000000) _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 10000003 rfl rfl) q7 _ q13 1000000 1 (@Tropic.Op.scaleInv q6 _ 0 999999
                                    (@Tropic.Op.castRow q6 1000000)))
                                  have q27 := Tropic.Op.scaleMul _ _ _ q3 _ _ (Tropic.Op.divRow q6 q7 1000000) (Tropic.Op.oneRow q6)
                                  have q28 := Tropic.spot_intro q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) 5 q3 10000003 rfl rfl
                                  have q29 := Tropic.spot_intro q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) 4 (Tropic.Op.inv q6 1000000) 10000003 rfl rfl
                                  have q30 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ q28 _ _ q29 _ _ q27) 1000000
                                  have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzTimes q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 6 _ 10000003 rfl rfl) q12 _
                                    (@Tropic.spot_intro q6 _ 3 q12 10000003 rfl rfl) q3 _ q28 (@Tropic.Op.subRow q6 q3 q12)) 1000000)
                                  have q32 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q31)
                                  have q37 := Tropic.spot_intro q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) 6 (Tropic.Op.sub q6 q3 q12) 10000003 rfl rfl
                                  have q46 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q11 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                  have q47 := Tropic.checked q6 ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4
                                    (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 10000003 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10000003 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10000003 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10000003 1)) (Tropic.Pack.spot (Nat.pow 10000003 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10000003 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 10000003 0))))))) 10000003 rfl rfl
                                  have q49 := fun (q1 : ¬grain < q3) => have q35 := (fun (q33 : ¬Tropic.Op.le q6 q3 q12) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 q12 q3) q33) :); have q36 := (@Iff.mp _ (Tropic.Good q6 true true
                                    (Tropic.Op.sub q6 q3 q12)) (Tropic.Op.leSub q6 q3 q12) (Classical.byContradiction q35) :); have q38 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10000003 6)))
                                    (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q37 q36) 1000000 :); have q42 := (fun (q24 : ¬Tropic.Cmp q6 q10 q7 (Tropic.Op.inv q6 q11)) => have q39 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 10000003 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q24) 1000000 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ q32 _ (Tropic.Lin.plus _ _ _ _ _ q39 _ q38) :); (Tropic.Lin.finish q6
                                    ({ base := 10000003, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.inv q6 q11)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q12) fun h =>
                                    Tropic.Op.inv q6 1000000) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q12)) }) true q7 true (Tropic.Pack.spot (Nat.pow 10000003 0)) q13 (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10000003 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 10000003 2)) 1)))) 1000000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10000003 4)) 1000000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 10000003 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10000003 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 10000003 4)) 1))) 1000000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10000003 6)) (Tropic.Pack.spot (Nat.pow 10000003 3))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 10000003 5)))) 1000000))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10000003 2))) 1000000) (Tropic.Pack.times (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 10000003 6))) 1000000))) q40 0 (@Tropic.checked q6 _ _ 10000003 rfl rfl) (Tropic.Step.pos_one q6) :) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q21
                                    (Classical.byContradiction q42) q9 (Tropic.Mag.rootMark q6 q10) :); have q44 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q23) _ q43 :); have q45 := (Tropic.Mag.plus _ _ _ _
                                    (Tropic.Mag.times _ _ _ _ q14 2) _ q44 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q20 q46 q9 _ q45 q47 :); (Tropic.Mag.finish _ _ q48 :)
                                  exact Classical.byContradiction q49)
  unfold Bins.trim Flag.excess
  (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → -grain ≤ x ∧ x ≤ grain → max (x + -2 - min (max y g.a) (Bins.b g)) 0 ^ 2 + max (min (max y g.a) (Bins.b g) + -2 - x) 0 ^ 2 = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stage.Eval.clamp (@Stage.Eval.y G κ C V x y (stageOf x y)) _ _ (@Bins.ma G g) (@Bins.mb G g)
      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q3 := Stage.Eval.tail (@Stage.Eval.x G κ C V x y (stageOf x y)) q1 (Stage.Scalar.neg (@Stage.scalar_default G 2))
      have q4 := Stage.Eval.tail q1 (@Stage.Eval.x G κ C V x y (stageOf x y)) (Stage.Scalar.neg (@Stage.scalar_default G 2))
      have q5 := Stage.eq (Stage.Val.add q3 q4) (@Stage.zero G κ C V x y (stageOf x y))
      have q6 := Stage.usingHyp _ q5 (@Stage.Two.hyp G κ C V x y _ _ _ (@Stage.Eval.within_iff G κ C V x y _ x _ (@Stage.Eval.x G κ C V x y (stageOf x y)) _ _)) u
      have q7 := @id (∀ (x20 : NSA.Obj.El (fixed ℝ)), ∀ (x21 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x20) → (Scale.Mod G x21) → (-grain ≤ x20 ∧ x20 ≤ grain) → @Eq (NSA.Obj.El (fixed ℝ)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
        (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd
        (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ x20 (@Neg.neg (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2))) (min (max x21 g.a) (Bins.b g))) 0) 2) (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _
        (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (min (max x21 g.a) (Bins.b g))
        (@Neg.neg (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2))) x20) 0) 2)) 0) q0
      exact Stage.finish _ q6 q7)); intros
  simp [Bins.b,k.n,k.a,k.h]; cases d <;> simp [Side.start] <;> (first
                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1 qi2 _ _ qi3
                                                                   let q2 := fixed ℝ
                                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                                   let q5 := max qi2 10000⁻¹
                                                                   let q6 : (NSA.Obj.El q2) := (10000)⁻¹ + 10000⁻¹
                                                                   let q7 := min q5 q6
                                                                   let q8 := qi1 + -2 - q7
                                                                   let q9 := max q8 0
                                                                   let q10 := q7 + -2 - qi1
                                                                   let q11 := max q10 0
                                                                   let q12 := q9 ^ 2 + q11 ^ 2
                                                                   have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q15 : (Cash.Proof.Setup (NSA.Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q14 }
                                                                   let q16 := min q5 q6
                                                                   let q17 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                                                   have q18 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 q7) q18
                                                                   let q20 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                                   let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                                                                   let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                                                                   have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 q5) q19 (@Cash.Proof.aj (NSA.Obj.El q2) q15 q21 q22)
                                                                   have q25 := fun (q13 : q16 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q13
                                                                   have q27 := @Cash.Proof.epsL (NSA.Obj.El q2) q15 Cash.Proof.eps
                                                                   have q28 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) q27 rfl
                                                                   have q29 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q15 10000) q28
                                                                   have q30 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q15 Cash.Proof.eps (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 4999⟩) rfl
                                                                   have q31 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨1, 0, 4999⟩ Cash.Proof.eps) q22
                                                                   have q32 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q29 q29 q30) q19 q31
                                                                   have q34 := fun (q26 : q16 = q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q26
                                                                   have q35 := And.right (@Cash.Rules.min_rule (NSA.Obj.El q2) q15 q5 q6)
                                                                   let q38 := max q8 0
                                                                   have q39 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                   have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q15 2) q39
                                                                   let q41 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                                   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
                                                                   let q43 : (NSA.Obj.El q2) := Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps
                                                                   have q44 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 qi1) q40 (@Cash.Proof.ajs (NSA.Obj.El q2) q15 q42 q43)
                                                                   let q45 := Cash.Proof.node q42 q22
                                                                   have q46 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q15 q42 q22) (@Cash.Proof.aj (NSA.Obj.El q2) q15 q43 q45)
                                                                   let q47 := Cash.Proof.pre q9 1 Cash.Proof.eps
                                                                   have q48 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 q9) q48
                                                                   let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
                                                                   let q51 := Cash.Proof.node q50 q45
                                                                   have q52 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q15 q45 q50) (@Cash.Proof.aj (NSA.Obj.El q2) q15 q43 q51)
                                                                   have q53 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q44 q19 q46) q49 q52
                                                                   have q55 := fun (q37 : q38 = q8) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q53 q37
                                                                   have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q15) q49 (@Cash.Proof.azl (NSA.Obj.El q2) q15 q50)
                                                                   have q59 := fun (q56 : q38 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q57 q56
                                                                   have q60 := And.right (@Cash.Rules.max_rule (NSA.Obj.El q2) q15 q8 0)
                                                                   let q62 := Cash.Proof.node q43 q51
                                                                   have q63 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 qi1) q63
                                                                   let q65 := Cash.Proof.pre grain 1 Cash.Proof.eps
                                                                   have q66 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
                                                                   have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 grain) q64 q66
                                                                   have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 (And.right qi3)
                                                                   have q69 := @Cash.Proof.hpos (NSA.Obj.El q2) q15 (⟨2000101, 0, 3⟩) rfl
                                                                   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000101, 0, 3⟩) (⟨2000101, 0, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q65) rfl
                                                                   have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2000101, 0, 3⟩) (⟨0, 2000101, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q41) rfl
                                                                   let q72 := Cash.Proof.leaf ⟨0, 2000101, 3⟩ q41
                                                                   have q73 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨2000101, 0, 3⟩ q65) q72
                                                                   have q74 := Cash.Proof.hmul _ _ _ _ _ q68 q69 (Cash.Proof.mulL _ _ _ _ _ _ q70 q71 q73)
                                                                   have q75 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                   have q76 := @Cash.Rules.div_rule (NSA.Obj.El q2) q15 1 1000000
                                                                   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q27 rfl
                                                                   have q78 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q15 1000000) q77
                                                                   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q27 rfl
                                                                   have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne (NSA.Obj.El q2) q15) q78 q79
                                                                   have q81 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 grain) q81
                                                                   have q83 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨1, 0, 999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
                                                                   have q84 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q76 q80) q82 q83
                                                                   have q85 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q84 this
                                                                   have q86 := @Cash.Proof.hpos (NSA.Obj.El q2) q15 (⟨1000050, 0, 0⟩) rfl
                                                                   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000050, 0, 0⟩) (⟨20001, 0, 19999⟩) q27 rfl
                                                                   have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000050, 0, 0⟩) (⟨0, 1000050, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q65) rfl
                                                                   let q89 : (NSA.Obj.El q2) := Cash.Proof.leaf ⟨20001, 0, 19999⟩ Cash.Proof.eps
                                                                   have q90 := @Cash.Proof.aj (NSA.Obj.El q2) q15 q89 (Cash.Proof.leaf ⟨0, 1000050, 0⟩ q65)
                                                                   have q91 := Cash.Proof.hmul _ _ _ _ _ q85 q86 (Cash.Proof.mulL _ _ _ _ _ _ q87 q88 q90)
                                                                   have q92 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q15 q65 (⟨2000101, 0, 3⟩) (⟨0, 1000050, 0⟩) (⟨0, 2000099, 3⟩) rfl
                                                                   let q93 := Cash.Proof.leaf ⟨0, 2000099, 3⟩ q65
                                                                   have q94 := Cash.Proof.right1 _ _ _ _ _ q92 (@Cash.Proof.aj (NSA.Obj.El q2) q15 q89 q93)
                                                                   have q95 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.node q89 q93) q72
                                                                   have q96 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q74 q91 (Cash.Proof.left0 _ _ _ _ _ q94 q95)
                                                                   have q97 := @Cash.Rules.max_rule (NSA.Obj.El q2) q15 qi2 ((10000)⁻¹)
                                                                   have q98 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 Cash.Proof.eps (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) rfl
                                                                   have q99 := @Cash.Proof.ajs (NSA.Obj.El q2) q15 q21 (Cash.Proof.leaf ⟨0, 1, 9999⟩ Cash.Proof.eps)
                                                                   have q100 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 q5) (Cash.Proof.normNeg _ _ _ q29 q98) q99
                                                                   have q101 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q100 (And.left (And.right q97))
                                                                   have q102 := @Cash.Proof.hpos (NSA.Obj.El q2) q15 (⟨1, 0, 1⟩) rfl
                                                                   have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999⟩) (⟨1, 0, 1⟩) (⟨0, 1, 19999⟩) q27 rfl
                                                                   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q20) rfl
                                                                   have q105 := Cash.Proof.mulL _ _ _ _ _ _ q103 q104 (@Cash.Proof.aj _ _ _ _)
                                                                   have q106 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q15 Cash.Proof.eps (⟨20001, 0, 19999⟩) (⟨0, 1, 19999⟩) (⟨1, 0, 0⟩) rfl
                                                                   let q107 : (NSA.Obj.El q2) := Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps
                                                                   have q108 := Cash.Proof.left0 _ _ _ _ _ q106 (@Cash.Proof.aj (NSA.Obj.El q2) q15 q107 q93)
                                                                   let q109 := Cash.Proof.node q107 q93
                                                                   let q110 := Cash.Proof.leaf ⟨1, 0, 1⟩ q20
                                                                   have q111 := Cash.Proof.right0 _ _ _ _ _ q108 (@Cash.Proof.aj (NSA.Obj.El q2) q15 q109 q110)
                                                                   have q112 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.node q109 q110) q72
                                                                   have q113 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q96 (Cash.Proof.hmul _ _ _ _ _ q101 q102 q105) (Cash.Proof.left0 _ _ _ _ _ q111 q112)
                                                                   have q114 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q9 _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 q9) (@Cash.Proof.normNeg _ _ _ _ _
                                                                     (@Cash.Proof.normZero (NSA.Obj.El q2) q15) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (And.left q60)
                                                                   have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q47) (@Eq.refl Bool true)
                                                                   let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                                                   let q117 := Cash.Proof.leaf ⟨1, 0, 1⟩ q47
                                                                   have q118 := @Cash.Proof.hmul (NSA.Obj.El q2) _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q116 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q117 q114 q102 q115
                                                                   have q119 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q120 := @Cash.Proof.ajs (NSA.Obj.El q2) q15 q42 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
                                                                   have q121 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 qi1) (Cash.Proof.normNeg _ _ _ q82 q119) q120
                                                                   have q122 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q121 (And.left qi3)
                                                                   have q123 := @Cash.Proof.hpos (NSA.Obj.El q2) q15 (⟨2000099, 0, 3⟩) rfl
                                                                   have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000099, 0, 3⟩) (⟨2000099, 0, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q65) rfl
                                                                   have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000099, 0, 3⟩) (⟨2000099, 0, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q41) rfl
                                                                   have q126 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨2000099, 0, 3⟩ q65) (Cash.Proof.leaf ⟨2000099, 0, 3⟩ q41)
                                                                   have q127 := Cash.Proof.hmul _ _ _ _ _ q122 q123 (Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q126)
                                                                   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q20) rfl
                                                                   have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q17) rfl
                                                                   have q130 := Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@Cash.Proof.aj _ _ _ _)
                                                                   have q133 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q65 (⟨0, 2000099, 3⟩) (⟨2000099, 0, 3⟩) rfl
                                                                   have q134 := Cash.Proof.left1 _ _ _ _ _ q133 (@Cash.Proof.azr (NSA.Obj.El q2) q15 q107)
                                                                   have q135 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q20 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                   have q136 := Cash.Proof.both _ _ _ _ _ _ _ q134 q135 (@Cash.Proof.azr (NSA.Obj.El q2) q15 q107)
                                                                   have q137 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q15 q41 (⟨0, 2000101, 3⟩) (⟨2000099, 0, 3⟩) (⟨0, 1, 1⟩) rfl
                                                                   let q138 := Cash.Proof.leaf ⟨1, 0, 1⟩ q17
                                                                   have q139 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨0, 1, 1⟩ q41) q138
                                                                   let q140 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q41) q138
                                                                   have q141 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q137 q139) (@Cash.Proof.aj (NSA.Obj.El q2) q15 q117 q140)
                                                                   have q142 := @Cash.Proof.aj (NSA.Obj.El q2) q15 q107 (Cash.Proof.node q117 q140)
                                                                   have q144 := @Cash.Proof.hpos (NSA.Obj.El q2) q15 (⟨2, 0, 0⟩) rfl
                                                                   have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q27 rfl
                                                                   have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q47) rfl
                                                                   have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q41) rfl
                                                                   have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q17) rfl
                                                                   have q149 := Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@Cash.Proof.aj _ _ _ _)
                                                                   let q150 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q41) (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
                                                                   have q151 := Cash.Proof.mulL _ _ _ _ _ _ q146 q149 (@Cash.Proof.aj (NSA.Obj.El q2) q15 q116 q150)
                                                                   have q152 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q116 q150)
                                                                   have q154 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q155 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q156 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q157 := Cash.Proof.both _ _ _ _ _ _ _ q63 q156 (@Cash.Proof.azl (NSA.Obj.El q2) q15 Cash.Proof.z)
                                                                   have q158 := Cash.Proof.both _ _ _ _ _ _ _ q155 q157 (@Cash.Proof.azl (NSA.Obj.El q2) q15 Cash.Proof.z)
                                                                   have q159 := @Cash.Proof.both (NSA.Obj.El q2) _ q43 q51 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                     (Cash.Proof.node q116 q150) Cash.Proof.z Cash.Proof.z Cash.Proof.z q154 q158 (@Cash.Proof.azl (NSA.Obj.El q2) q15 Cash.Proof.z)
                                                                   have q163 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q47) rfl
                                                                   have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q9 _ _ _ 1 1 q27) rfl
                                                                   let q166 := Cash.Proof.pre q9 2 Cash.Proof.eps
                                                                   have q167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q166) (@Eq.refl Bool true)
                                                                   let q170 := max q10 0
                                                                   have q171 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ q7 _ _ q43 _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 q7) q40 (@Cash.Proof.ajs _ _ _ q43)) q64
                                                                     (@Cash.Proof.left1 _ _ q43 _ _ q150 _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ q43 q150))
                                                                   let q172 := Cash.Proof.pre q11 1 Cash.Proof.eps
                                                                   have q173 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q172 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q174 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 q11) q173
                                                                   let q175 := Cash.Proof.leaf ⟨0, 1, 0⟩ q172
                                                                   let q176 := Cash.Proof.node q43 q175
                                                                   have q177 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q15 q43 q175) (@Cash.Proof.aj (NSA.Obj.El q2) q15 q176 q150)
                                                                   have q179 := fun (q169 : q170 = q10) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q171 q174 q177) q169
                                                                   have q181 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q15) q174 (@Cash.Proof.azl (NSA.Obj.El q2) q15 q175)
                                                                   have q183 := fun (q180 : q170 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q181 q180
                                                                   have q184 := And.right (@Cash.Rules.max_rule (NSA.Obj.El q2) q15 q10 0)
                                                                   have q186 := @Cash.Proof.hpos (NSA.Obj.El q2) q15 (⟨1999799, 0, 3⟩) rfl
                                                                   have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1999799, 0, 3⟩) (⟨1999799, 0, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q65) rfl
                                                                   have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1999799, 0, 3⟩) (⟨0, 1999799, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q41) rfl
                                                                   let q189 := Cash.Proof.leaf ⟨0, 1999799, 3⟩ q41
                                                                   have q190 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨1999799, 0, 3⟩ q65) q189
                                                                   have q191 := Cash.Proof.hmul _ _ _ _ _ q68 q186 (Cash.Proof.mulL _ _ _ _ _ _ q187 q188 q190)
                                                                   have q192 := @Cash.Proof.hpos (NSA.Obj.El q2) q15 (⟨999900, 0, 0⟩) rfl
                                                                   have q193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨999900, 0, 0⟩) (⟨9999, 0, 9999⟩) q27 rfl
                                                                   have q194 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999900, 0, 0⟩) (⟨0, 999900, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q65) rfl
                                                                   have q195 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨9999, 0, 9999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 999900, 0⟩ q65)
                                                                   have q196 := Cash.Proof.hmul _ _ _ _ _ q85 q192 (Cash.Proof.mulL _ _ _ _ _ _ q193 q194 q195)
                                                                   have q197 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q15 q65 (⟨1999799, 0, 3⟩) (⟨0, 999900, 0⟩) (⟨0, 1999801, 3⟩) rfl
                                                                   let q198 := Cash.Proof.leaf ⟨0, 1999801, 3⟩ q65
                                                                   have q199 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨9999, 0, 9999⟩ Cash.Proof.eps) q198
                                                                   have q200 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 9999⟩ Cash.Proof.eps) q198) q189
                                                                   have q201 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q197 q199) q200
                                                                   have q202 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q191 q196 q201
                                                                   have q203 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (And.left q35)
                                                                   have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4999⟩) (⟨1, 0, 1⟩) (⟨1, 0, 9999⟩) q27 rfl
                                                                   have q205 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q17) rfl
                                                                   have q206 := Cash.Proof.mulL _ _ _ _ _ _ q204 q205 (@Cash.Proof.aj _ _ _ _)
                                                                   have q207 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q11 _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 q11) (@Cash.Proof.normNeg _ _ _ _ _
                                                                     (@Cash.Proof.normZero (NSA.Obj.El q2) q15) (@Cash.Proof.azl (NSA.Obj.El q2) q15 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left q184)
                                                                   have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q172) (@Eq.refl Bool true)
                                                                   let q209 := Cash.Proof.leaf ⟨1, 0, 0⟩ q172
                                                                   let q210 := Cash.Proof.leaf ⟨1, 0, 1⟩ q172
                                                                   have q211 := @Cash.Proof.hmul (NSA.Obj.El q2) _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q209 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q210 q207 q102 q208
                                                                   have q212 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q203 q102 q206) q211 (@Cash.Proof.left0 _ _ _ _ q210 _ _
                                                                     (@Cash.Proof.aj _ _ _ q210) (@Cash.Proof.aj _ _ _ _))
                                                                   have q213 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q15 Cash.Proof.eps (⟨9999, 0, 9999⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q214 := Cash.Proof.left0 _ _ _ _ _ q213 (@Cash.Proof.aj (NSA.Obj.El q2) q15 q107 q198)
                                                                   let q215 := Cash.Proof.node q107 q198
                                                                   have q216 := Cash.Proof.right0 _ _ _ _ _ q214 (@Cash.Proof.aj (NSA.Obj.El q2) q15 q215 q210)
                                                                   let q217 := Cash.Proof.leaf ⟨0, 1, 1⟩ q17
                                                                   have q218 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.node q215 q210) (Cash.Proof.node q189 q217)
                                                                   have q219 := Cash.Proof.both _ _ _ _ _ _ _ q216 (@Cash.Proof.aj (NSA.Obj.El q2) q15 q189 q217) q218
                                                                   have q220 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q202 q212 q219
                                                                   have q221 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q65 (⟨0, 1999801, 3⟩) (⟨1999801, 0, 3⟩) rfl
                                                                   have q222 := Cash.Proof.left1 _ _ _ _ _ q221 (@Cash.Proof.azr (NSA.Obj.El q2) q15 q107)
                                                                   have q223 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q215 q210 (Cash.Proof.leaf ⟨1999801, 0, 3⟩ q65) q107 (Cash.Proof.node q107 q210) q222 (@Cash.Proof.aj
                                                                     (NSA.Obj.El q2) q15 q107 q210)
                                                                   have q224 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q15 q41 (⟨0, 1999799, 3⟩) (⟨1999801, 0, 3⟩) (⟨1, 0, 1⟩) rfl
                                                                   have q225 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨1, 0, 1⟩ q41) q217
                                                                   have q226 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q189 q217 (Cash.Proof.leaf ⟨1999801, 0, 3⟩ q41) (Cash.Proof.leaf ⟨1, 0, 1⟩ q41) (Cash.Proof.node (Cash.Proof.leaf
                                                                     ⟨1, 0, 1⟩ q41) q217) q224 q225
                                                                   have q227 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.node q107 q210) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q41) q217)
                                                                   have q228 := @Cash.Proof.hpos (NSA.Obj.El q2) q15 (⟨1999801, 0, 3⟩) rfl
                                                                   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1999801, 0, 3⟩) (⟨1999801, 0, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q65) rfl
                                                                   have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1999801, 0, 3⟩) (⟨1999801, 0, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q41) rfl
                                                                   have q231 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨1999801, 0, 3⟩ q65) (Cash.Proof.leaf ⟨1999801, 0, 3⟩ q41)
                                                                   have q232 := Cash.Proof.hmul _ _ _ _ _ q122 q228 (Cash.Proof.mulL _ _ _ _ _ _ q229 q230 q231)
                                                                   have q233 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q220 q232 (Cash.Proof.both _ _ _ _ _ _ _ q223 q226 q227)
                                                                   have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q41) rfl
                                                                   have q235 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q17) rfl
                                                                   have q236 := Cash.Proof.mulL _ _ _ _ _ _ q234 q235 (@Cash.Proof.aj (NSA.Obj.El q2) q15 q42 q22)
                                                                   have q237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q172) rfl
                                                                   have q238 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q209
                                                                   have q239 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q107 q210 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q209 (Cash.Proof.node
                                                                     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q209) q145 q237 q238
                                                                   have q240 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q209) q45
                                                                   have q241 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q233 q144 (Cash.Proof.mulL _ _ _ _ _ _ q239 q236 q240)
                                                                   have q243 := fun (q185 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q176 q150)) => have q242 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q185 q241
                                                                     (@Cash.Proof.both _ _ q176 q150 _ q45 _ _ _ (@Cash.Proof.both _ _ q43 q175 _ q209 _ _ _ q154 (@Cash.Proof.cLeaf _ _ q172 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
                                                                     (NSA.Obj.El q2) q15 Cash.Proof.z)) (@Cash.Proof.both _ _ _ _ q42 q22 _ _ _ (@Cash.Proof.cLeaf _ _ q41 _ _ (@Eq.refl Bool true)) q18 (@Cash.Proof.azl
                                                                     (NSA.Obj.El q2) q15 Cash.Proof.z)) (@Cash.Proof.azl (NSA.Obj.El q2) q15 Cash.Proof.z)) :); (Cash.Proof.hfalse q242 :)
                                                                   have q244 := Or.resolve_left (Or.imp q179 q183 (And.right q184)) q243
                                                                   have q245 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q172) rfl
                                                                   have q246 := @Cash.Proof.heqMul (NSA.Obj.El q2) _ q175 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q209 q244 q245
                                                                   have q247 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q11 _ _ _ 1 1 q27) rfl
                                                                   let q248 := Cash.Proof.pre q11 2 Cash.Proof.eps
                                                                   have q249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q248) (@Eq.refl Bool true)
                                                                   have q250 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q246 q247) q249
                                                                   have q252 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.powDouble _ _ q9 1 q116 _ (@Cash.Proof.normPowOne _ _ q9 q116 (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 q9)) q165)
                                                                     (@Cash.Proof.powDouble _ _ q11 1 q209 _ (@Cash.Proof.normPowOne _ _ q11 q209 (@Cash.Proof.normAtom (NSA.Obj.El q2) q15 q11)) q247) (@Cash.Proof.ajs _ _ _ _)
                                                                   have q253 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q248 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q254 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q166 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q255 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q248) (Cash.Proof.leaf ⟨1, 0, 0⟩ q166) (Cash.Proof.leaf ⟨0, 1, 0⟩ q248) (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ q166) Cash.Proof.z Cash.Proof.z Cash.Proof.z q253 q254 (@Cash.Proof.azl (NSA.Obj.El q2) q15 Cash.Proof.z)
                                                                   have q256 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q15) (Cash.Proof.normNeg _ _ _ q252 q255) (@Cash.Proof.azl _ _ _)
                                                                   have q257 := fun (q251 : Cash.Proof.cmp Cash.Proof.Kind.gt q12 0) => Cash.Proof.certify _ _ _ _ q256 q251
                                                                   have q260 := fun (q258 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q12) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q12 _ _ _ _ q252 (@Cash.Proof.normNeg _ _ _ _ _
                                                                     (@Cash.Proof.normZero (NSA.Obj.El q2) q15) (@Cash.Proof.azl (NSA.Obj.El q2) q15 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q258
                                                                   have q263 := fun (q261 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q248) (Cash.Proof.leaf ⟨0, 1, 0⟩ q166))) => Cash.Proof.hfalse
                                                                     (@Cash.Proof.hadd _ _ _ _ _ _ _ q261 (@Cash.Proof.hadd _ _ _ _ _ _ _ (@Cash.Proof.hsq _ _ q209 _ q247) (@Cash.Proof.hsq _ _ q116 _ q165) (@Cash.Proof.aj _ _ _ _))
                                                                     (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q248 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q166 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
                                                                     (NSA.Obj.El q2) q15 Cash.Proof.z)))
                                                                   have q266 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q166 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q271 := @Cash.Proof.hpos (NSA.Obj.El q2) q15 (⟨2000201, 0, 3⟩) rfl
                                                                   have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000201, 0, 3⟩) (⟨2000201, 0, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q65) rfl
                                                                   have q273 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2000201, 0, 3⟩) (⟨0, 2000201, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q41) rfl
                                                                   have q274 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨2000201, 0, 3⟩ q65) (Cash.Proof.leaf ⟨0, 2000201, 3⟩ q41)
                                                                   have q275 := Cash.Proof.hmul _ _ _ _ _ q68 q271 (Cash.Proof.mulL _ _ _ _ _ _ q272 q273 q274)
                                                                   have q276 := @Cash.Proof.hpos (NSA.Obj.El q2) q15 (⟨1000100, 0, 0⟩) rfl
                                                                   have q277 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000100, 0, 0⟩) (⟨10001, 0, 9999⟩) q27 rfl
                                                                   have q278 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000100, 0, 0⟩) (⟨0, 1000100, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q65) rfl
                                                                   let q279 : (NSA.Obj.El q2) := Cash.Proof.leaf ⟨10001, 0, 9999⟩ Cash.Proof.eps
                                                                   have q280 := @Cash.Proof.aj (NSA.Obj.El q2) q15 q279 (Cash.Proof.leaf ⟨0, 1000100, 0⟩ q65)
                                                                   have q281 := Cash.Proof.hmul _ _ _ _ _ q85 q276 (Cash.Proof.mulL _ _ _ _ _ _ q277 q278 q280)
                                                                   have q282 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q15 q65 (⟨2000201, 0, 3⟩) (⟨0, 1000100, 0⟩) (⟨0, 2000199, 3⟩) rfl
                                                                   have q283 := @Cash.Proof.aj (NSA.Obj.El q2) q15 q279 (Cash.Proof.leaf ⟨0, 2000199, 3⟩ q65)
                                                                   have q284 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.node q279 (Cash.Proof.leaf ⟨0, 2000199, 3⟩ q65)) (Cash.Proof.leaf ⟨0, 2000201, 3⟩ q41)
                                                                   have q285 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q282 q283) q284
                                                                   have q286 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q275 q281 q285
                                                                   have q287 := @Cash.Proof.hpos (NSA.Obj.El q2) q15 (⟨2000199, 0, 3⟩) rfl
                                                                   have q288 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000199, 0, 3⟩) (⟨2000199, 0, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q65) rfl
                                                                   have q289 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000199, 0, 3⟩) (⟨2000199, 0, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q15 q41) rfl
                                                                   let q290 := Cash.Proof.leaf ⟨2000199, 0, 3⟩ q65
                                                                   let q291 := Cash.Proof.leaf ⟨2000199, 0, 3⟩ q41
                                                                   have q292 := Cash.Proof.mulL _ _ _ _ _ _ q288 q289 (@Cash.Proof.aj (NSA.Obj.El q2) q15 q290 q291)
                                                                   have q293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4999⟩) (⟨0, 1, 1⟩) (⟨0, 1, 9999⟩) q27 rfl
                                                                   have q294 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.leaf ⟨0, 1, 9999⟩ Cash.Proof.eps) q138
                                                                   have q296 := @Cash.Proof.ajs (NSA.Obj.El q2) q15 q290 (Cash.Proof.leaf ⟨0, 1, 9999⟩ Cash.Proof.eps)
                                                                   have q297 := @Cash.Proof.aj (NSA.Obj.El q2) q15 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 9999⟩ Cash.Proof.eps) q290) (Cash.Proof.node q291 q138)
                                                                   have q298 := Cash.Proof.both _ _ _ _ _ _ _ q296 (@Cash.Proof.aj (NSA.Obj.El q2) q15 q291 q138) q297
                                                                   have q301 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q15 Cash.Proof.eps (⟨10001, 0, 9999⟩) (⟨0, 1, 9999⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q302 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q15 q65 (⟨0, 2000199, 3⟩) (⟨2000199, 0, 3⟩) rfl
                                                                   have q303 := Cash.Proof.both _ _ _ _ _ _ _ q301 q302 (@Cash.Proof.azr (NSA.Obj.El q2) q15 q107)
                                                                   have q304 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q15 q41 (⟨0, 2000201, 3⟩) (⟨2000199, 0, 3⟩) (⟨0, 1, 1⟩) rfl
                                                                   have q305 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q117 (Cash.Proof.node q291 q138) (Cash.Proof.leaf ⟨0, 2000201, 3⟩ q41) q140 (Cash.Proof.node q117 q140)
                                                                     (Cash.Proof.right0 _ _ _ _ _ q304 q139) (@Cash.Proof.aj (NSA.Obj.El q2) q15 q117 q140)
                                                                   have q315 := fun (q1 : ¬q12 = 0) => have q264 := (Or.resolve_left (Or.imp q257 q260 (Cash.Proof.neCases _ _ _ q1)) q263 :); have q265 := (Cash.Proof.hadd _ _ _ _ _ q250 q264
                                                                     (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q248 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) :); have q268 := (fun
                                                                     (q36 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q21 q22)) => have q131 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q127 (Cash.Proof.heqMul _ _ _ q36 q130)
                                                                     (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :);
                                                                     have q132 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q118 q131 (@Cash.Proof.right1 _ _ _ _ q117 _ _ (@Cash.Proof.aj _ _ q117 _)
                                                                     (@Cash.Proof.aj _ _ _ _)) :); have q143 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q113 q132 (Cash.Proof.both _ _ _ _ _ _ _ q136 q141 q142) :);
                                                                     have q153 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q143 q144 (Cash.Proof.mulL _ _ _ _ _ _ q145 q151 q152) :); have q161 := (fun
                                                                     (q61 : Cash.Proof.Holds Cash.Proof.Kind.eq q62) => have q160 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q61 q153 q159 :); (Cash.Proof.hfalse q160 :) :);
                                                                     have q162 := (Or.resolve_left (Or.imp q55 q59 (And.right q60)) q161 :); have q164 := (@Cash.Proof.heqMul (NSA.Obj.El q2) _ q50 (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ Cash.Proof.eps) q116 q162 q163 :); have q168 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q164 q165) q167 :);
                                                                     have q267 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q168 q265 q266 :); (Cash.Proof.hfalse q267 :) :); have q313 := (fun (q269 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                                     (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 4999⟩ Cash.Proof.eps) q22)) => have q295 := (Cash.Proof.heqMul _ _ _ q269 (Cash.Proof.mulL _ _ _ _ _ _ q293 q129 q294) :);
                                                                     have q299 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q122 q287 q292) q295 q298 :);
                                                                     have q300 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q118 q299 (@Cash.Proof.right1 _ _ _ _ q117 _ _ (@Cash.Proof.aj _ _ q117 _)
                                                                     (@Cash.Proof.aj _ _ _ _)) :); have q306 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q286 q300 (Cash.Proof.both _ _ _ _ _ _ _ q303 q305 q142) :);
                                                                     have q307 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q306 q144 (Cash.Proof.mulL _ _ _ _ _ _ q145 q151 q152) :); have q309 := (fun
                                                                     (q270 : Cash.Proof.Holds Cash.Proof.Kind.eq q62) => have q308 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q270 q307 q159 :); (Cash.Proof.hfalse q308 :) :);
                                                                     have q310 := (Or.resolve_left (Or.imp q55 q59 (And.right q60)) q309 :); have q311 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q310 q163) q165 :);
                                                                     have q312 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q311 q167) q265 q266 :); (Cash.Proof.hfalse q312 :) :);
                                                                     (Or.elim (Or.imp q25 q34 (And.right q35)) q268 q313 :)
                                                                   exact Classical.byContradiction q315)
                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1 qi2 _ _ qi3
                                                                   let q2 := fixed ℝ
                                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                                   let q5 : (NSA.Obj.El q2) := -2 / 10000
                                                                   let q6 := max qi2 q5
                                                                   let q7 := q5 + 10000⁻¹
                                                                   let q8 := min q6 q7
                                                                   let q9 := qi1 + -2 - q8
                                                                   let q10 := max q9 0
                                                                   let q11 := q8 + -2 - qi1
                                                                   let q12 := max q11 0
                                                                   let q13 := q10 ^ 2 + q12 ^ 2
                                                                   have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q16 : (Cash.Proof.Setup (NSA.Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q15 }
                                                                   let q17 := max q9 0
                                                                   have q18 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q16 2) q18
                                                                   let q20 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                                   let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                                                                   let q22 : (NSA.Obj.El q2) := Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps
                                                                   have q23 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 qi1) q19 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q21 q22)
                                                                   let q24 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                                                   have q25 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q8) q25
                                                                   let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                                                                   let q28 := Cash.Proof.node q21 q27
                                                                   have q29 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q21 q27) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q22 q28)
                                                                   let q30 := Cash.Proof.pre q10 1 Cash.Proof.eps
                                                                   have q31 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q10) q31
                                                                   let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
                                                                   let q34 := Cash.Proof.node q33 q28
                                                                   have q35 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q28 q33) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q22 q34)
                                                                   have q36 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q23 q26 q29) q32 q35
                                                                   have q38 := fun (q14 : q17 = q9) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q36 q14
                                                                   have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q16) q32 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q33)
                                                                   have q42 := fun (q39 : q17 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q40 q39
                                                                   have q43 := And.right (@Cash.Rules.max_rule (NSA.Obj.El q2) q16 q9 0)
                                                                   let q46 := min q6 q7
                                                                   have q48 := fun (q45 : q46 = q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q6 q8 _ q27 _ (@Cash.Proof.normAtom _ _ q6) q26
                                                                     (@Cash.Proof.aj _ _ _ q27)) q45
                                                                   have q50 := @Cash.Rules.div_rule (NSA.Obj.El q2) q16 (-2) 10000
                                                                   have q51 := @Cash.Proof.epsL (NSA.Obj.El q2) q16 Cash.Proof.eps
                                                                   have q52 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) q51 rfl
                                                                   have q53 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q16 10000) q52
                                                                   have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 4999⟩) q51 rfl
                                                                   have q55 := Eq.trans q50 (Cash.Proof.normMul _ _ _ _ _ q19 q53 q54)
                                                                   have q56 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 Cash.Proof.eps (⟨0, 1, 4999⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) rfl
                                                                   let q57 : (NSA.Obj.El q2) := Cash.Proof.leaf ⟨0, 1, 9999⟩ Cash.Proof.eps
                                                                   have q58 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q55 q53 q56) q26 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q57 q27)
                                                                   have q60 := fun (q49 : q46 = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q58 q49
                                                                   have q61 := And.right (@Cash.Rules.min_rule (NSA.Obj.El q2) q16 q6 q7)
                                                                   let q63 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                                   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                                                                   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q63) (@Eq.refl Bool true)
                                                                   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q24) rfl
                                                                   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                                                   have q68 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) q67
                                                                   have q70 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 qi1) q70
                                                                   let q72 := Cash.Proof.pre grain 1 Cash.Proof.eps
                                                                   have q73 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨1, 0, 0⟩ q72) (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
                                                                   have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 grain) q71 q73
                                                                   have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q74 (And.right qi3)
                                                                   have q76 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨1999801, 0, 1⟩) rfl
                                                                   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1999801, 0, 1⟩) (⟨1999801, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q72) rfl
                                                                   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1999801, 0, 1⟩) (⟨0, 1999801, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q20) rfl
                                                                   have q79 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨1999801, 0, 1⟩ q72) (Cash.Proof.leaf ⟨0, 1999801, 1⟩ q20)
                                                                   have q80 := Cash.Proof.hmul _ _ _ _ _ q75 q76 (Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q79)
                                                                   have q81 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                   have q82 := @Cash.Rules.div_rule (NSA.Obj.El q2) q16 1 1000000
                                                                   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q51 rfl
                                                                   have q84 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q16 1000000) q83
                                                                   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q51 rfl
                                                                   have q86 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne (NSA.Obj.El q2) q16) q84 q85
                                                                   have q87 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 grain) q87
                                                                   have q89 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨1, 0, 999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
                                                                   have q90 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q82 q86) q88 q89
                                                                   have q91 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q90 this
                                                                   have q92 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨1999800, 0, 0⟩) rfl
                                                                   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1999800, 0, 0⟩) (⟨9999, 0, 4999⟩) q51 rfl
                                                                   have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1999800, 0, 0⟩) (⟨0, 1999800, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q72) rfl
                                                                   have q95 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨9999, 0, 4999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1999800, 0⟩ q72)
                                                                   have q96 := Cash.Proof.hmul _ _ _ _ _ q91 q92 (Cash.Proof.mulL _ _ _ _ _ _ q93 q94 q95)
                                                                   have q97 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q72 (⟨1999801, 0, 1⟩) (⟨0, 1999800, 0⟩) (⟨0, 1999799, 1⟩) rfl
                                                                   let q98 := Cash.Proof.leaf ⟨0, 1999799, 1⟩ q72
                                                                   have q99 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨9999, 0, 4999⟩ Cash.Proof.eps) q98
                                                                   have q100 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 4999⟩ Cash.Proof.eps) q98) (Cash.Proof.leaf ⟨0, 1999801, 1⟩ q20)
                                                                   have q101 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q97 q99) q100
                                                                   have q102 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q80 q96 q101
                                                                   have q103 := And.right (@Cash.Rules.max_rule (NSA.Obj.El q2) q16 qi2 q5)
                                                                   have q104 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 Cash.Proof.eps (⟨0, 1, 4999⟩) (⟨1, 0, 4999⟩) rfl
                                                                   have q105 := @Cash.Proof.ajs (NSA.Obj.El q2) q16 q64 (Cash.Proof.leaf ⟨1, 0, 4999⟩ Cash.Proof.eps)
                                                                   have q106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q6) (Cash.Proof.normNeg _ _ _ q55 q104) q105
                                                                   have q107 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q106 (And.left q103)
                                                                   have q108 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 Cash.Proof.eps (⟨1, 0, 4999⟩) (⟨0, 2, 0⟩) (⟨0, 9999, 4999⟩) rfl
                                                                   have q109 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨0, 9999, 4999⟩ Cash.Proof.eps) q64
                                                                   have q110 := @Cash.Proof.left0 (NSA.Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 4999⟩ Cash.Proof.eps) q64 q22 (Cash.Proof.leaf ⟨0, 9999, 4999⟩ Cash.Proof.eps) (Cash.Proof.node
                                                                     (Cash.Proof.leaf ⟨0, 9999, 4999⟩ Cash.Proof.eps) q64) q108 q109
                                                                   have q111 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 9999, 4999⟩ Cash.Proof.eps) q64) q34
                                                                   have q113 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 Cash.Proof.eps (⟨9999, 0, 4999⟩) (⟨0, 9999, 4999⟩) rfl
                                                                   have q114 := Cash.Proof.left0 _ _ _ _ _ q113 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q98)
                                                                   have q115 := @Cash.Proof.right0 (NSA.Obj.El q2) _ (Cash.Proof.leaf ⟨0, 9999, 4999⟩ Cash.Proof.eps) q64 (Cash.Proof.node (Cash.Proof.leaf
                                                                     ⟨9999, 0, 4999⟩ Cash.Proof.eps) q98) q98 (Cash.Proof.node q98 q64) q114 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q98 q64)
                                                                   have q116 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q20 (⟨0, 1999801, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1999799, 1⟩) rfl
                                                                   have q117 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨0, 1999799, 1⟩ q20) q27
                                                                   let q118 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1999799, 1⟩ q20) q27
                                                                   have q119 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q116 q117) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q33 q118)
                                                                   have q120 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q98 q64) (Cash.Proof.node q33 q118)
                                                                   have q122 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q123 := @Cash.Proof.ajs (NSA.Obj.El q2) q16 q21 (Cash.Proof.leaf ⟨1, 0, 0⟩ q72)
                                                                   have q124 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 qi1) (Cash.Proof.normNeg _ _ _ q88 q122) q123
                                                                   have q125 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q124 (And.left qi3)
                                                                   have q126 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨1999799, 0, 1⟩) rfl
                                                                   have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1999799, 0, 1⟩) (⟨1999799, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q72) rfl
                                                                   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1999799, 0, 1⟩) (⟨1999799, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q20) rfl
                                                                   have q129 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨1999799, 0, 1⟩ q72) (Cash.Proof.leaf ⟨1999799, 0, 1⟩ q20)
                                                                   have q130 := Cash.Proof.hmul _ _ _ _ _ q125 q126 (Cash.Proof.mulL _ _ _ _ _ _ q127 q128 q129)
                                                                   have q131 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q10 _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q10) (@Cash.Proof.normNeg _ _ _ _ _
                                                                     (@Cash.Proof.normZero (NSA.Obj.El q2) q16) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (And.left q43)
                                                                   have q132 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q130 q131 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                                                   have q133 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q72 (⟨0, 1999799, 1⟩) (⟨1999799, 0, 1⟩) rfl
                                                                   have q134 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q98 q64 (Cash.Proof.leaf ⟨1999799, 0, 1⟩ q72) Cash.Proof.z q64 q133 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q64)
                                                                   have q135 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q136 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q20 (⟨0, 1999799, 1⟩) (⟨1999799, 0, 1⟩) rfl
                                                                   have q137 := Cash.Proof.left0 _ _ _ _ _ q136 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q27)
                                                                   let q138 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                                                                   have q139 := @Cash.Proof.both (NSA.Obj.El q2) _ q33 q118 q138 (Cash.Proof.leaf ⟨1999799, 0, 1⟩ q20) Cash.Proof.z q27 q27 q135 q137 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q27)
                                                                   have q140 := Cash.Proof.both _ _ _ _ _ _ _ q134 q139 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q64 q27)
                                                                   have q145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999⟩) (⟨0, 1, 0⟩) (⟨1, 0, 9999⟩) q51 rfl
                                                                   have q146 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨1, 0, 9999⟩ Cash.Proof.eps) q67
                                                                   have q148 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨1999901, 0, 1⟩) rfl
                                                                   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1999901, 0, 1⟩) (⟨1999901, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q72) rfl
                                                                   have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1999901, 0, 1⟩) (⟨0, 1999901, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q20) rfl
                                                                   have q151 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨1999901, 0, 1⟩ q72) (Cash.Proof.leaf ⟨0, 1999901, 1⟩ q20)
                                                                   have q152 := Cash.Proof.hmul _ _ _ _ _ q75 q148 (Cash.Proof.mulL _ _ _ _ _ _ q149 q150 q151)
                                                                   have q153 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨1999900, 0, 0⟩) rfl
                                                                   have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1999900, 0, 0⟩) (⟨19999, 0, 9999⟩) q51 rfl
                                                                   have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1999900, 0, 0⟩) (⟨0, 1999900, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q72) rfl
                                                                   let q156 : (NSA.Obj.El q2) := Cash.Proof.leaf ⟨19999, 0, 9999⟩ Cash.Proof.eps
                                                                   have q157 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q156 (Cash.Proof.leaf ⟨0, 1999900, 0⟩ q72)
                                                                   have q158 := Cash.Proof.hmul _ _ _ _ _ q91 q153 (Cash.Proof.mulL _ _ _ _ _ _ q154 q155 q157)
                                                                   have q159 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q72 (⟨1999901, 0, 1⟩) (⟨0, 1999900, 0⟩) (⟨0, 1999899, 1⟩) rfl
                                                                   let q160 := Cash.Proof.leaf ⟨0, 1999899, 1⟩ q72
                                                                   have q161 := Cash.Proof.right1 _ _ _ _ _ q159 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q156 q160)
                                                                   have q162 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q156 q160) (Cash.Proof.leaf ⟨0, 1999901, 1⟩ q20)
                                                                   have q163 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q152 q158 (Cash.Proof.left0 _ _ _ _ _ q161 q162)
                                                                   have q164 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 Cash.Proof.eps (⟨19999, 0, 9999⟩) (⟨0, 2, 0⟩) (⟨0, 1, 9999⟩) rfl
                                                                   have q165 := Cash.Proof.left0 _ _ _ _ _ q164 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q57 q160)
                                                                   have q166 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q20 (⟨0, 1999901, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1999899, 1⟩) rfl
                                                                   have q167 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨0, 1999899, 1⟩ q20) q27
                                                                   let q168 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1999899, 1⟩ q20) q27
                                                                   have q169 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q166 q167) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q33 q168)
                                                                   have q170 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q57 q160) (Cash.Proof.node q33 q168)
                                                                   have q172 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨1999899, 0, 1⟩) rfl
                                                                   have q173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1999899, 0, 1⟩) (⟨1999899, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q72) rfl
                                                                   have q174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1999899, 0, 1⟩) (⟨1999899, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q20) rfl
                                                                   let q175 := Cash.Proof.leaf ⟨1999899, 0, 1⟩ q20
                                                                   have q176 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨1999899, 0, 1⟩ q72) q175
                                                                   have q177 := Cash.Proof.hmul _ _ _ _ _ q125 q172 (Cash.Proof.mulL _ _ _ _ _ _ q173 q174 q176)
                                                                   have q178 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨1999899, 0, 1⟩ q72) (Cash.Proof.node q138 q175)
                                                                   have q179 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q175 q138) q178
                                                                   have q180 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q177 q131 q179
                                                                   have q181 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q72 (⟨0, 1999899, 1⟩) (⟨1999899, 0, 1⟩) rfl
                                                                   have q182 := Cash.Proof.left1 _ _ _ _ _ q181 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q57)
                                                                   have q183 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q20 (⟨0, 1999899, 1⟩) (⟨1999899, 0, 1⟩) rfl
                                                                   have q184 := Cash.Proof.left0 _ _ _ _ _ q183 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q27)
                                                                   have q185 := Cash.Proof.both _ _ _ _ _ _ _ q135 q184 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q27)
                                                                   have q186 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q57 q160) (Cash.Proof.node q33 q168) (Cash.Proof.leaf ⟨1999899, 0, 1⟩ q72)
                                                                     (Cash.Proof.node q138 q175) q57 q27 (Cash.Proof.node q57 q27) q182 q185 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q57 q27)
                                                                   have q188 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 Cash.Proof.eps (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) rfl
                                                                   have q189 := Cash.Proof.both _ _ _ _ _ _ _ q188 q25 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                   have q191 := fun (q44 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q22 q34)) => have q112 := (Cash.Proof.hadd _ _ _ _ _ q107 q44
                                                                     (Cash.Proof.right0 _ _ _ _ _ q110 q111) :); have q121 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q102 q112
                                                                     (Cash.Proof.both _ _ _ _ _ _ _ q115 q119 q120) :); have q141 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q121 q132 q140 :); have q143 := (fun
                                                                     (q62 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q64 q27)) => have q69 := (Cash.Proof.heqMul _ _ _ q62 (Cash.Proof.mulL _ _ _ _ _ _ q65 q66 q68) :);
                                                                     have q142 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q69 q141 (@Cash.Proof.both _ _ _ q67 q64 q27 _ _ _ (@Cash.Proof.cLeaf _ _ q63 _ _ (@Eq.refl Bool true)) q25
                                                                     (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q142 :) :); have q144 := (Or.resolve_left (Or.imp q48 q60 (And.right q61)) q143 :);
                                                                     have q147 := (Cash.Proof.heqMul _ _ _ q144 (Cash.Proof.mulL _ _ _ _ _ _ q145 q66 q146) :); have q171 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q163 q44
                                                                     (Cash.Proof.both _ _ _ _ _ _ _ q165 q169 q170) :); have q187 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q171 q180 q186 :);
                                                                     have q190 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q147 q187 q189 :); (Cash.Proof.hfalse q190 :)
                                                                   have q193 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q30) (@Eq.refl Bool true)
                                                                   have q195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q10 _ _ _ 1 1 q51) rfl
                                                                   let q196 := Cash.Proof.pre q10 2 Cash.Proof.eps
                                                                   have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q196) (@Eq.refl Bool true)
                                                                   let q200 := max q11 0
                                                                   have q201 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ q8 _ q67 q22 _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q8) q19 (@Cash.Proof.ajs _ _ q67 q22)) q71
                                                                     (@Cash.Proof.left1 _ _ q22 q67 _ _ _ (@Cash.Proof.ajs _ _ q67 _) (@Cash.Proof.aj _ _ q22 _))
                                                                   let q202 := Cash.Proof.pre q12 1 Cash.Proof.eps
                                                                   have q203 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q202 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q204 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q12) q203
                                                                   let q205 := Cash.Proof.leaf ⟨0, 1, 0⟩ q202
                                                                   let q206 := Cash.Proof.node q22 q205
                                                                   let q207 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) q67
                                                                   have q208 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q22 q205) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q206 q207)
                                                                   have q210 := fun (q199 : q200 = q11) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q201 q204 q208) q199
                                                                   have q212 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q16) q204 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q205)
                                                                   have q214 := fun (q211 : q200 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q212 q211
                                                                   have q215 := And.right (@Cash.Rules.max_rule (NSA.Obj.El q2) q16 q11 0)
                                                                   have q217 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨2000099, 0, 3⟩) rfl
                                                                   have q218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000099, 0, 3⟩) (⟨2000099, 0, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q72) rfl
                                                                   have q219 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2000099, 0, 3⟩) (⟨0, 2000099, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q20) rfl
                                                                   have q220 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨2000099, 0, 3⟩ q72) (Cash.Proof.leaf ⟨0, 2000099, 3⟩ q20)
                                                                   have q221 := Cash.Proof.hmul _ _ _ _ _ q75 q217 (Cash.Proof.mulL _ _ _ _ _ _ q218 q219 q220)
                                                                   have q222 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨1000050, 0, 0⟩) rfl
                                                                   have q223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000050, 0, 0⟩) (⟨20001, 0, 19999⟩) q51 rfl
                                                                   have q224 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000050, 0, 0⟩) (⟨0, 1000050, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q72) rfl
                                                                   let q225 : (NSA.Obj.El q2) := Cash.Proof.leaf ⟨20001, 0, 19999⟩ Cash.Proof.eps
                                                                   have q226 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q225 (Cash.Proof.leaf ⟨0, 1000050, 0⟩ q72)
                                                                   have q227 := Cash.Proof.hmul _ _ _ _ _ q91 q222 (Cash.Proof.mulL _ _ _ _ _ _ q223 q224 q226)
                                                                   have q228 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q72 (⟨2000099, 0, 3⟩) (⟨0, 1000050, 0⟩) (⟨0, 2000101, 3⟩) rfl
                                                                   have q229 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q225 (Cash.Proof.leaf ⟨0, 2000101, 3⟩ q72)
                                                                   have q230 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q225 (Cash.Proof.leaf ⟨0, 2000101, 3⟩ q72)) (Cash.Proof.leaf ⟨0, 2000099, 3⟩ q20)
                                                                   have q231 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q228 q229) q230
                                                                   have q232 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q221 q227 q231
                                                                   have q233 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q12 _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q12) (@Cash.Proof.normNeg _ _ _ _ _
                                                                     (@Cash.Proof.normZero (NSA.Obj.El q2) q16) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left q215)
                                                                   have q234 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨1, 0, 1⟩) rfl
                                                                   have q235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q202) (@Eq.refl Bool true)
                                                                   let q236 := Cash.Proof.leaf ⟨1, 0, 0⟩ q202
                                                                   let q237 := Cash.Proof.leaf ⟨1, 0, 1⟩ q202
                                                                   have q238 := @Cash.Proof.hmul (NSA.Obj.El q2) _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q236 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q237 q233 q234 q235
                                                                   have q239 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q232 q238 (@Cash.Proof.left0 _ _ _ _ q237 _ _ (@Cash.Proof.aj _ _ _ q237) (@Cash.Proof.aj _ _ _ _))
                                                                   have q240 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 (And.left q61)
                                                                   have q241 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999⟩) (⟨1, 0, 1⟩) (⟨0, 1, 19999⟩) q51 rfl
                                                                   have q242 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q24) rfl
                                                                   have q243 := Cash.Proof.mulL _ _ _ _ _ _ q241 q242 (@Cash.Proof.aj _ _ _ _)
                                                                   have q244 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨2000101, 0, 3⟩) rfl
                                                                   have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000101, 0, 3⟩) (⟨2000101, 0, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q72) rfl
                                                                   have q246 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000101, 0, 3⟩) (⟨2000101, 0, 3⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q20) rfl
                                                                   let q247 := Cash.Proof.leaf ⟨2000101, 0, 3⟩ q72
                                                                   let q248 := Cash.Proof.leaf ⟨2000101, 0, 3⟩ q20
                                                                   have q249 := Cash.Proof.mulL _ _ _ _ _ _ q245 q246 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q247 q248)
                                                                   have q250 := @Cash.Proof.ajs (NSA.Obj.El q2) q16 q247 (Cash.Proof.leaf ⟨0, 1, 19999⟩ Cash.Proof.eps)
                                                                   let q251 := Cash.Proof.leaf ⟨0, 1, 1⟩ q24
                                                                   have q252 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 19999⟩ Cash.Proof.eps) q247) (Cash.Proof.node q248 q251)
                                                                   have q253 := Cash.Proof.both _ _ _ _ _ _ _ q250 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q248 q251) q252
                                                                   have q254 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q125 q244 q249) (Cash.Proof.hmul _ _ _ _ _ q240 q234 q243) q253
                                                                   have q255 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 Cash.Proof.eps (⟨20001, 0, 19999⟩) (⟨0, 1, 19999⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q256 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q72 (⟨0, 2000101, 3⟩) (⟨2000101, 0, 3⟩) rfl
                                                                   have q257 := @Cash.Proof.azr (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                   have q258 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q237
                                                                   have q259 := @Cash.Proof.left0 (NSA.Obj.El q2) _ (Cash.Proof.node q225 (Cash.Proof.leaf ⟨0, 2000101, 3⟩ q72)) q237 (Cash.Proof.node (Cash.Proof.leaf
                                                                     ⟨0, 1, 19999⟩ Cash.Proof.eps) q247) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q237)
                                                                     (Cash.Proof.both _ _ _ _ _ _ _ q255 q256 q257) q258
                                                                   have q260 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q20 (⟨0, 2000099, 3⟩) (⟨2000101, 0, 3⟩) (⟨1, 0, 1⟩) rfl
                                                                   have q261 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨1, 0, 1⟩ q20) q251
                                                                   have q262 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q248 q251 (Cash.Proof.leaf ⟨0, 2000099, 3⟩ q20) (Cash.Proof.leaf ⟨1, 0, 1⟩ q20) (Cash.Proof.node (Cash.Proof.leaf
                                                                     ⟨1, 0, 1⟩ q20) q251) q260 q261
                                                                   have q263 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q237) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q20) q251)
                                                                   have q264 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q239 q254 (Cash.Proof.both _ _ _ _ _ _ _ q259 q262 q263)
                                                                   have q265 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨2, 0, 0⟩) rfl
                                                                   have q266 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q20) rfl
                                                                   have q267 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q24) rfl
                                                                   have q268 := Cash.Proof.mulL _ _ _ _ _ _ q266 q267 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q21 q27)
                                                                   have q269 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q51 rfl
                                                                   have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q202) rfl
                                                                   have q271 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q236
                                                                   have q272 := @Cash.Proof.mulL (NSA.Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q237 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                     ⟨2, 0, 0⟩ Cash.Proof.eps) q236 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q236) q269 q270 q271
                                                                   have q273 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q236) q28
                                                                   have q274 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q264 q265 (Cash.Proof.mulL _ _ _ _ _ _ q272 q268 q273)
                                                                   have q276 := fun (q216 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q206 q207)) => have q275 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q216 q274
                                                                     (@Cash.Proof.both _ _ q206 q207 _ q28 _ _ _ (@Cash.Proof.both _ _ q22 q205 _ q236 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q202 _ _
                                                                     (@Eq.refl Bool true)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.both _ _ _ q67 q21 q27 _ _ _ (@Cash.Proof.cLeaf _ _ q20 _ _
                                                                     (@Eq.refl Bool true)) q25 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) :); (Cash.Proof.hfalse q275 :)
                                                                   have q277 := Or.resolve_left (Or.imp q210 q214 (And.right q215)) q276
                                                                   have q278 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q202) rfl
                                                                   have q279 := @Cash.Proof.heqMul (NSA.Obj.El q2) _ q205 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q236 q277 q278
                                                                   have q280 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q12 _ _ _ 1 1 q51) rfl
                                                                   let q281 := Cash.Proof.pre q12 2 Cash.Proof.eps
                                                                   have q282 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q281) (@Eq.refl Bool true)
                                                                   have q283 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q279 q280) q282
                                                                   have q285 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.powDouble _ _ q10 1 q138 _ (@Cash.Proof.normPowOne _ _ q10 q138 (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q10)) q195)
                                                                     (@Cash.Proof.powDouble _ _ q12 1 q236 _ (@Cash.Proof.normPowOne _ _ q12 q236 (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q12)) q280) (@Cash.Proof.ajs _ _ _ _)
                                                                   have q286 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q281 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q287 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q196 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q288 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q281) (Cash.Proof.leaf ⟨1, 0, 0⟩ q196) (Cash.Proof.leaf ⟨0, 1, 0⟩ q281) (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ q196) Cash.Proof.z Cash.Proof.z Cash.Proof.z q286 q287 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                   have q289 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q16) (Cash.Proof.normNeg _ _ _ q285 q288) (@Cash.Proof.azl _ _ _)
                                                                   have q290 := fun (q284 : Cash.Proof.cmp Cash.Proof.Kind.gt q13 0) => Cash.Proof.certify _ _ _ _ q289 q284
                                                                   have q293 := fun (q291 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q13) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q13 _ _ _ _ q285 (@Cash.Proof.normNeg _ _ _ _ _
                                                                     (@Cash.Proof.normZero (NSA.Obj.El q2) q16) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q291
                                                                   have q296 := fun (q294 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q281) (Cash.Proof.leaf ⟨0, 1, 0⟩ q196))) => Cash.Proof.hfalse
                                                                     (@Cash.Proof.hadd _ _ _ _ _ _ _ q294 (@Cash.Proof.hadd _ _ _ _ _ _ _ (@Cash.Proof.hsq _ _ q236 _ q280) (@Cash.Proof.hsq _ _ q138 _ q195) (@Cash.Proof.aj _ _ _ _))
                                                                     (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q281 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q196 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
                                                                     (NSA.Obj.El q2) q16 Cash.Proof.z)))
                                                                   have q299 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q303 := fun (q1 : ¬q13 = 0) => have q297 := (Or.resolve_left (Or.imp q290 q293 (Cash.Proof.neCases _ _ _ q1)) q296 :); have q298 := (Cash.Proof.hadd _ _ _ _ _ q283 q297
                                                                     (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q281 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) :); have q301 := (fun
                                                                     (q192 : Cash.Proof.Holds Cash.Proof.Kind.eq q33) => have q194 := (@Cash.Proof.heqMul (NSA.Obj.El q2) _ q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q138 q192 q193 :);
                                                                     have q198 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q194 q195) q197 :); have q300 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q198 q298 q299 :);
                                                                     (Cash.Proof.hfalse q300 :) :); (Or.elim (Or.imp q38 q42 (And.right q43)) q191 q301 :)
                                                                   exact Classical.byContradiction q303))
