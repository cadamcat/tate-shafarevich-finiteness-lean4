-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Realize
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heat

/-!
# Heating: exhibiting the bars

Goal along the way to a Heat: the finite windows on a two-sided tower,
with their carriers realized explicitly as quotients by the finite depth
suffixes. The length reads leaks; maps, rolls and trim induce semilinear
maps between windows in the precise sense specified below.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC.Heating
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {H : HX G κ} [H.Rolls]
variable {X Y Z : H.Obj} {B : G.R} {D : Stage} {M : D.Motion}
variable {a b c d : ℝ}

open Realize

def left (X : H.Obj) (d : ℝ) : X.Sub := X.rollIm (G.ofReal d)

abbrev Band (X : H.Obj) (d : ℝ) := X.El here ⧸ sg (left X d)

def q (X : H.Obj) (d) : X.El here →+ Band X d :=
  QuotientAddGroup.mk' _

theorem q_surj (X : H.Obj) (d) : Function.Surjective (q X d) :=
  QuotientAddGroup.mk'_surjective _

theorem q_zero {x} : q X d x = 0 ↔ x ∈ₕ left X d :=
  QuotientAddGroup.eq_zero_iff _

def bandCut (X : H.Obj) (d : ℝ) (U : X.Sub) : AddSubgroup (Band X d) :=
  (sg U).map (q X d)

theorem q_mem {U : X.Sub} (h : left X d ≤ U) (x : X.El here) :
    q X d x ∈ bandCut X d U ↔ x ∈ₕ U := by
  rw [bandCut, AddSubgroup.mem_map]
  refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, e⟩
  have hx : x - y ∈ₕ left X d := q_zero.mp (by rw [map_sub, e, sub_self])
  simpa using U.add_mem (h hx) hy

structure Reads (m : D.Mark (Band X d)) : Prop where
  adm (U) : D.adm m (bandCut X d U)
  weight (U) : HasSt (U.leak (left X d)) (D.wt m (bandCut X d U))
  lifts (V) : D.adm m V → ∃ U, bandCut X d U = V

structure Deep (B : G.R) : Prop where
  pos : 0 < B
  large : 1 ≺ B

structure Vessel (H : HX G κ) [H.Rolls] (B : G.R) (M : D.Motion) where
  deep : Deep B
  mark {X : H.Obj} : Bar B X → (a b : ℝ) → D.Mark (Band X (b-a))
  reads {X : H.Obj} (h : Bar B X) (a b : ℝ) : Reads (mark h a b)
  slide {X Y : H.Obj} (h : Bar B X) (k : Bar B Y) (f : X ⟶ₕ Y) (s) {a b c d : ℝ} :
    c ≤ a+s → d ≤ b+s →
    ∃ g, M.Semi s ⟨_, mark h a b⟩ ⟨_, mark k c d⟩ g ∧
      ∀ x, g (q X (b-a) x) = q Y (d-c) ((f x).roll (G.ofReal (a+s-c)))

theorem left_zero (X : H.Obj) : left X 0 = ⊤ := by
  rw [left, St.cast_zero, HX.Obj.rollIm_zero]

theorem left_anti (X : H.Obj) : Antitone (left X) :=
  fun _ _ h => X.rollIm_anti ((St.cast_le ..).mpr h)

open St in
theorem Deep.upper (h : Deep B) (r : ℝ) : G.ofReal r ≤ B := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
   have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => B) (Tropic.fork q4 2 (fun h => Scale.ofReal G r) fun h => Tropic.Op.sub q4 (Scale.ofReal G r) B) }) 3
     (Tropic.Op.sub q4 (Scale.ofReal G r) B) 7 rfl rfl
   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => B) (Tropic.fork q4 2 (fun h => Scale.ofReal G r) fun h => Tropic.Op.sub q4
     (Scale.ofReal G r) B) }) 1 B 7 rfl rfl
   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => B) (Tropic.fork q4 2 (fun h => Scale.ofReal G r) fun h => Tropic.Op.sub q4 (Scale.ofReal G r) B) }) 2
     (Scale.ofReal G r) 7 rfl rfl
   have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q4 (Scale.ofReal G r) B)
   have q12 := Tropic.Lin.ofZero _ _ true B _ (Tropic.Lin.rzNeg _ _ _ q11)
   have q18 := @Iff.mp (0 < B) (¬Tropic.Good q4 true true B) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) B) (pos h)
   have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q23 := Tropic.Step.two q4
   have q24 := @Iff.mp _ (¬Tropic.Cmp q4 q23 B (Tropic.Step.one q4)) (Iff.refl (¬Grow 2 B 1)) (large h)
   have q26 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => B) (Tropic.fork q4 2 (fun h => Scale.ofReal G r) fun h => Tropic.Op.sub q4 (Scale.ofReal G r) B) }) 0
     (Tropic.Step.one q4) 7 rfl rfl
   have q29 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => B) (Tropic.fork q4 2 (fun h => Scale.ofReal G r) fun h => Tropic.Op.sub q4 (Scale.ofReal G r) B) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q31 := fun (q1 : ¬Scale.ofReal G r ≤ B) => have q15 := (fun (q13 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Scale.ofReal G r) B)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ B) (@Tropic.Step.sign_cover q4 _ q13)) :);
     have q16 := (Tropic.Lin.ofGood _ _ _ B _ _ _ q8 (Classical.byContradiction q15) :); have q20 := (fun (q7 : ¬Tropic.Promo q4 true B (Scale.ofReal G r)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 2))) (@Tropic.Lin.ofNotPromo q4 _ B _ _ _ q10 q7) (Tropic.Pack.spot (Nat.pow 7 3)) q16 :); (Tropic.Lin.finish q4
     ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => B) (Tropic.fork q4 2 (fun h => Scale.ofReal G r) fun h => Tropic.Op.sub q4 (Scale.ofReal G r) B) }) true B true (Tropic.Pack.spot
     (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 B 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q18 :) :);
     have q21 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q20) :); have q25 := (Tropic.Step.cmp_link _ q23 _ _ q21 (Tropic.Step.cmp_z _ _ _ _ q24) :); have q27 := (Tropic.Mag.weak _ _ _ q23 _ _ q10 _ _ q26 (And.left
     (estimates G r)) q25 (Tropic.Mag.rootMark q4 q23) :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.weak q4 _ q23 q23 B _ q9 _ _ q10 q21 (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q4 q23)) :);
     have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q9 q24 q6 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
   exact Classical.byContradiction q31)

theorem cast_nn {r : ℝ} (h : 0 ≤ r) : 0 ≤ G.ofReal r := by
  (suffices q0 : 0 ≤ Scale.ofReal G r → 0 ≤ Scale.ofReal G r from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @ShadowPart.Sharp.zero _ _ _ (@Scale.instIsStrictOrderedRingR G) _ True.intro
      have q2 := @ShadowPart.Sharp.le _ _ _ (@Scale.instIsStrictOrderedRingR G) _ _ _ _ _ q1 (ShadowPart.Sharp.residue_atom G r)
      exact q0 (Eq.mp (propext q2) h)); clear h; intro h); exact h

theorem back_rollIm (h : Bar B X) {s t : G.R} (hs : 0 ≤ s) (ht : t ≤ B) :
    (X.rollIm t).back s = X.rollIm (t-s) := by
  obtain ⟨_, hx, _⟩ := h
  rw [hx.im, hx.im]
  unfold HX.Obj.rollKer
  rw [HX.Obj.Sub.back_back _ (sub_nonneg.mpr ht) hs, sub_sub_eq_add_sub, add_sub_right_comm]

theorem left_back (hB : Deep B) (h : Bar B X) (ha : 0 ≤ a) (d : ℝ) :
    (left X d).back (G.ofReal a) = left X (d-a) := by
  rw [left, left, St.cast_sub, back_rollIm h (cast_nn ha) (hB.upper d)]

open St in
theorem small_prefix (h : Bar B X) (d : ℝ) :
    (⊤ : X.Sub).leak (left X d) ≼ 1 := by
  obtain ⟨_, hx, m⟩ := h
  rw [left, hx.leak_rollIm hx]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := max (Scale.ofReal G d) 0
   let q4 := min q3 B
   let q5 := q4 * qi2
   have q7 := @Scale.instIsStrictOrderedRingR G
   let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
   let q9 := Tropic.Step.two q8
   let q10 := Tropic.Op.sub q8 q3 (Scale.ofReal G d)
   let q13 := Tropic.Step.one q8
   let q16 := Tropic.Op.sub q8 q3 q4
   let q17 : (Tropic.Basis q8) := { base := 15, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q4) fun h => q16)) (Tropic.fork q8 3 (fun h => Scale.ofReal G d) (Tropic.fork q8 4
                                      (fun h => q3) fun h => Tropic.Op.sub q8 q3 (Tropic.Step.zero q8)))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => Tropic.Step.zero q8) (Tropic.fork q8 7 (fun h => q13) fun h => q5)) (Tropic.fork q8 9
     (fun h => qi2) (Tropic.fork q8 10 (fun h => Tropic.Op.sub q8 B q4) fun h => B))) }
   have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q17 7 q13 15 rfl rfl)
   have q19 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q18)
   have q22 := Tropic.spot_intro q8 q17 3 (Scale.ofReal G d) 15 rfl rfl
   have q29 := Tropic.checked q8 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 7))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))))) 15 rfl rfl
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 q10 _ (Tropic.spot_intro q8 q17 0 q10 15 rfl rfl) _ _ q22 q3 _ (@Tropic.spot_intro q8 q17 4 q3 15 rfl rfl) (@Tropic.Op.subRow q8 q3 _))) _
     (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 6 _ 15 rfl rfl) q3 _ (@Tropic.spot_intro q8 q17 4 q3 15 rfl rfl) (@Tropic.Op.subRow q8 q3 _))
   have q34 := Tropic.spot_intro q8 q17 6 (Tropic.Step.zero q8) 15 rfl rfl
   have q35 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) (Tropic.Step.zero q8))
   have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q34 q35)
   have q37 := Tropic.spot_intro q8 q17 5 (Tropic.Op.sub q8 q3 (Tropic.Step.zero q8)) 15 rfl rfl
   have q42 := Tropic.Op.maxX q8 (Scale.ofReal G d) (Tropic.Step.zero q8)
   have q51 := Tropic.checked q8 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))) 15 rfl rfl
   have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q17 0 q10 15 rfl rfl) _ _ q22 _ _ (Tropic.spot_intro q8 q17 4 q3 15 rfl rfl) (Tropic.Op.subRow q8 q3 (Scale.ofReal G d))
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 q16 _ (Tropic.spot_intro q8 q17 2 q16 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q17 1 q4 15 rfl rfl) q3 _ (Tropic.spot_intro q8 q17 4 q3 15 rfl rfl)
     (@Tropic.Op.subRow q8 q3 q4))) _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 10 _ 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q17 1 q4 15 rfl rfl) B _ (@Tropic.spot_intro q8 q17 11 B 15 rfl rfl) (@Tropic.Op.subRow q8 B q4))
   have q57 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q56)
   have q60 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzPlus q8 q17 _ (@Tropic.Lin.rzNeg q8 q17 _ q55) _ (@Tropic.Lin.radd q8 q17 q16 _ (Tropic.spot_intro q8 q17 2 q16 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q17 1 q4 15 rfl rfl) q3 _
     (Tropic.spot_intro q8 q17 4 q3 15 rfl rfl) (@Tropic.Op.subRow q8 q3 q4)))
   have q73 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q8 q17 11 B 15 rfl rfl) (Obj.Sub.Free.nonneg hx)
   have q74 := Tropic.spot_intro q8 q17 10 (Tropic.Op.sub q8 B q4) 15 rfl rfl
   have q86 := fun (q1 : ¬Grow 2 q5 1) => have q15 := (fun (q12 : Tropic.Good q8 false false qi2) => Tropic.Step.cmp_z q8 q9 q5 q13 q1 (Tropic.Step.prod_right q8 q4 qi2 q5 rfl q12) :); have q20 := (Tropic.Mag.plus _ _ _ _ q19 _
     (@Tropic.Mag.ofUnit q8 q17 q9 _ (@Tropic.Mag.ofMul q8 q17 q4 _ (@Tropic.spot_intro q8 q17 1 q4 15 rfl rfl) qi2 _ (@Tropic.spot_intro q8 q17 9 qi2 15 rfl rfl) q5 _ (@Tropic.spot_intro q8 q17 8 q5 15 rfl rfl) rfl
     (@Tropic.Step.cmp_z q8 q9 q5 q13 q1))) :); have q21 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q17 9 qi2 15 rfl rfl) _ _ (Tropic.spot_intro q8 q17 7 q13 15 rfl rfl) m q15 (Tropic.Mag.rootMark q8 q9) :); have q25 := (fun
     (q23 : Tropic.Good q8 false false q4) => Tropic.Step.cmp_z q8 q9 q5 q13 q1 (Tropic.Step.prod_left q8 q4 qi2 q5 rfl q23) :); have q31 := (fun (q11 : Tropic.Cmp q8 q9 q4 (Scale.ofReal G d)) =>
     have q26 := (Tropic.Mag.weak _ _ _ q9 _ _ q22 _ _ (Tropic.spot_intro q8 q17 7 q13 15 rfl rfl) (@And.left _ _ (@estimates G d)) (Tropic.Step.cmp_link _ _ _ _ q11 q25) (Tropic.Mag.rootMark q8 q9) :);
     have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 1 q4 15 rfl rfl) _ _ q22 q11 q25 (Tropic.Mag.rootMark q8 q9) :); have q28 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) :);
     have q30 := (Tropic.Mag.forceOut _ _ _ q9 _ _ (Tropic.spot_intro q8 q17 7 q13 15 rfl rfl) _ _ (Tropic.spot_intro q8 q17 8 q5 15 rfl rfl) q1 (Tropic.Step.cmp_link q8 q9 qi2 q13 m q15) _ (Tropic.Mag.plus _ _ _ _ q20 _ q28) q29 :);
     (Tropic.Mag.finish _ _ q30 :) :); have q53 := (fun (q6 : Tropic.Cmp q8 q9 q4 q10) => have q38 := (Tropic.Op.maxComp q8 (Scale.ofReal G d) (Tropic.Step.zero q8) (Tropic.Step.cmp_link _ _ _ _ q6 q25) :);
     have q39 := (Tropic.Step.of_zero _ (Tropic.Op.sub q8 q3 (Tropic.Step.zero q8)) true q38 :); have q44 := (fun (q41 : Tropic.Good q8 true true q10) => Tropic.Step.cmp_link _ _ _ _ q6 q25 (Tropic.Step.sign_zero _ q10 q42 q41) :);
     have q46 := (fun (q32 : ¬Tropic.Promo q8 false q10 (Scale.ofReal G d)) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q22 q32) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 5))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q37 q39) :); (Tropic.Lin.finish q8 q17 true q10 true (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q8 q17 0 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q40) 0 (@Tropic.checked q8 q17 _ 15 rfl rfl) q44 :) :); have q47 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46) :);
     have q48 := (Tropic.Step.cmp_link _ q9 _ _ q47 (Tropic.Step.cmp_link _ _ _ _ q6 q25) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 1 q4 15 rfl rfl) _ _ (Tropic.spot_intro q8 q17 0 q10 15 rfl rfl) q6 q25
     (Tropic.Mag.rootMark q8 q9) :); have q50 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q17 0 q10 15 rfl rfl) _ _ q22 q47 (Tropic.Step.cmp_link _ _ _ _ q6 q25) (Tropic.Mag.rootMark q8 q9) :);
     have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q8 q17 1 q4 15 rfl rfl) q31 q48 _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) q51 :); (Tropic.Mag.finish _ _ q52 :) :); have q61 := (Tropic.Lin.plus _ _ _ _ _ q60
     (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q22 q31) :); have q62 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q17 0 q10 15 rfl rfl) q53 :); have q66 := (fun
     (q59 : ¬Tropic.Cmp q8 q9 q4 q16) => have q63 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q17 2 q16 15 rfl rfl) q59 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q62 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 2))) q63 :); (Tropic.Lin.finish q8 q17 false q4 false (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q8 q17 1 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
     (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))
     (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 0 (@Tropic.checked q8 q17 _ 15 rfl rfl) q25 :) :); have q67 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q25 :); have q70 := (fun (q58 : Tropic.Promo q8 true q16
     (Scale.ofReal G d)) => have q68 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q58) q67 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q8 q17 1 q4 15 rfl rfl) q31 q68 _
     (@Tropic.Mag.plus q8 q17 q9 _ (@Tropic.Mag.weak q8 q17 q9 q9 q4 _ (Tropic.spot_intro q8 q17 1 q4 15 rfl rfl) q16 _ (Tropic.spot_intro q8 q17 2 q16 15 rfl rfl) (Classical.byContradiction q66) q25 (Tropic.Mag.rootMark q8 q9)) _
     (@Tropic.Mag.weak q8 q17 q9 q9 q16 _ (Tropic.spot_intro q8 q17 2 q16 15 rfl rfl) _ _ q22 (Tropic.Step.promo_cmp _ _ _ _ q58) q67 (Tropic.Mag.rootMark q8 q9))) (@Tropic.checked q8 q17 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :);
     have q71 := (Tropic.Lin.plus _ _ _ _ _ q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q22 q70) :); have q75 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q8 q3 B q67) :);
     have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 11)) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q74 q75) :); have q81 := (fun (q78 : Tropic.Good q8 true true q16) =>
     have q79 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q8 q3 B) q78 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q25 q79 :) :); have q83 := (fun (q54 : ¬Tropic.Cmp q8 q9 q16 q10) =>
     have q72 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q17 0 q10 15 rfl rfl) q54 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q72 _ q76 :);
     (Tropic.Lin.finish q8 q17 true q16 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q8 q17 2 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot
     (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))))
     (Tropic.Lin.plus _ _ _ _ _ q71 _ q77) 0 (@Tropic.checked q8 q17 _ 15 rfl rfl) q81 :) :); have q84 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83) q67 :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q4 15 rfl rfl) q53 q84 _ (@Tropic.Mag.plus q8 q17 q9 _ (@Tropic.Mag.weak q8 q17 q9 q9 q4 _ (Tropic.spot_intro q8 q17 1 q4 15 rfl rfl) q16 _
     (Tropic.spot_intro q8 q17 2 q16 15 rfl rfl) (Classical.byContradiction q66) q25 (Tropic.Mag.rootMark q8 q9)) _ (@Tropic.Mag.weak q8 q17 q9 q9 q16 _ (Tropic.spot_intro q8 q17 2 q16 15 rfl rfl) q10 _
     (Tropic.spot_intro q8 q17 0 q10 15 rfl rfl) (Classical.byContradiction q83) q67 (Tropic.Mag.rootMark q8 q9))) (@Tropic.checked q8 q17 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :)
   exact Classical.byContradiction q86)

end OAI.NumberTheory.ShaFiniteness.RC.Heating
