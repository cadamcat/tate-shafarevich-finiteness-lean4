-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Frame

/-!
# Reading flags in a frame
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Frame
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Coordinates on a frame. We only use these statically, not as a legal
type: legality of scores applies over the internal frame index. -/
structure Code (F : V.Frame) (X : V.Flag) where
  val : F.index → ℝˢ
  mod (i) : G.Mod (val i)
  legal_val : Legal val
  low (i) : F.low i ≤ X.cut (val i)
  high {i t} : val i < t → X.cut t ≤ F.high i

namespace Code

variable {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y)

def res (i) := G.res' (x.val i) (x.mod i)

theorem legal_res : Legal x.res := by unfold res; exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Scale.legal_res' J) (Plot.app (x.legal_val J) ‹Plot x_1›)) (plot_proof fun i => x.mod (x_1 i))

theorem marks (t) : F.Marks (X.cut t) (fun i => t ≤ x.val i) :=
  ⟨by exact fun I => plot_fun fun J r x_1 a => Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty t) J) (Plot.app (x.legal_val J) ‹Plot x_1›)),fun h => (x.low _).trans (X.antitone h), fun h => x.high (not_le.mp h)⟩

theorem le_iff : X ≤ Y ↔ ∀ i, 0 < F.mass i → x.val i ≤ y.val i :=
  ⟨fun h i w => ((x.marks _).le_iff (y.marks _)).mp (h (x.val i)) i w le_rfl,
   fun h t => ((x.marks t).le_iff (y.marks t)).mpr (fun i w k => le_trans k (h i w))⟩

theorem eq_iff : X = Y ↔ ∀ i, 0 < F.mass i → x.val i = y.val i := by
  rw [le_antisymm_iff,x.le_iff y,y.le_iff x]
  simp only [le_antisymm_iff,forall_and]

theorem within_iff (a b) :
    X.Within a b ↔ ∀ i, 0 < F.mass i → a ≤ x.val i ∧ x.val i ≤ b := by
  constructor
  · intro h i w
    refine ⟨(F.marks_top.le_iff (x.marks a)).mp (h.low le_rfl).ge i w trivial, ?_⟩
    exact le_of_not_gt fun k =>
      ((x.marks _).le_iff F.marks_bot).mp (h.high k).le i w le_rfl
  · intro h
    constructor
    · intro t ht
      exact top_unique ((F.marks_top.le_iff (x.marks t)).mpr fun i w _ => ht.trans (h i w).1)
    · intro t ht
      exact bot_unique (((x.marks t).le_iff F.marks_bot).mpr fun i w =>
        not_le.mpr ((h i w).2.trans_lt ht))

theorem box_iff (b) : X.box b ↔ ∀ i, 0 < F.mass i → |x.val i| ≤ b := by
  simp only [Flag.box,x.within_iff,abs_le]

/-- A code with all cumulative steps included. -/
def Ordered := ∀ i, F.post i ≤ X.cut (x.val i)

end Code

def const (F : V.Frame) (a) (ma : G.Mod a) : F.Code (V.const a ma) where
  val _ := a
  mod _ := ma
  legal_val := by exact fun I => plot_fun fun J r x a_1 => legal_auto a J
  low _ := by simp
  high k := by simp [not_le.mpr k]

def zero (F : V.Frame) : F.Code 0 := F.const (ma := by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                             have q5 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                                             exact Classical.byContradiction q5)) 0

namespace Code
variable {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y)

def inf : F.Code (X ⊓ Y) where
  val i := min (x.val i) (y.val i)
  mod i := (x.mod i).min (y.mod i)
  legal_val := by exact fun I => plot_fun fun J r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (x.legal_val J) ‹Plot x_1›)) (Plot.app (y.legal_val J) ‹Plot x_1›))
  low i := ((x.marks _).inf (y.marks _)).yes ⟨min_le_left ..,min_le_right ..⟩
  high k := ((x.marks _).inf (y.marks _)).no (mt le_min_iff.mpr (not_le.mpr k))

def sup : F.Code (X ⊔ Y) where
  val i := max (x.val i) (y.val i)
  mod i := (x.mod i).max (y.mod i)
  legal_val := by exact fun I => plot_fun fun J r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (x.legal_val J) ‹Plot x_1›)) (Plot.app (y.legal_val J) ‹Plot x_1›))
  low i := ((x.marks _).sup (y.marks _)).yes (le_max_iff.mp le_rfl)
  high k := ((x.marks _).sup (y.marks _)).no (mt le_max_iff.mpr (not_le.mpr k))

def combine (f) (h : Flag.CanCombine G f) : F.Code (X.combine Y f h) where
  val i := f (x.val i) (y.val i)
  mod i := h.mod (x.mod i) (y.mod i)
  legal_val := by have l : Legal f := h.legal; exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (l J) (Plot.app (x.legal_val J) ‹Plot x_1›)) (Plot.app (y.legal_val J) ‹Plot x_1›)
  low i := (le_inf (x.low i) (y.low i)).trans (Flag.le_cut_combine le_rfl)
  high k := Flag.cut_combine_le.mpr fun a b w =>
    ((x.marks a).inf (y.marks b)).no fun ⟨e,d⟩ => not_le.mpr k (w.trans (h.mono e d))

def rescore (f m b) (l : Legal f) : F.Code (X.rescore f m b l) :=
  x.combine x _ _
def add : F.Code (X + Y) := x.combine y _ _

def shift (a) (ma : G.Mod a) : F.Code (X.shift a ma) :=
  x.rescore _ _ _ _
def scale (a) (ma : G.Mod a) : F.Code (X.scale a ma) :=
  x.rescore _ _ _ _
def seg (t) : F.Code (X.seg Y t) :=
  (x.scale _ _).add (y.scale _ _)
def clamp (a b) (ma : G.Mod a) (mb : G.Mod b) :
    F.Code (X.clamp a b ma mb) :=
  (x.sup (F.const a ma)).inf (F.const b mb)
def clip (b) (mb : G.Mod b) : F.Code (X.clip b mb) :=
  x.clamp _ _ _ _

@[simp] theorem val_seg (t i) : (x.seg y t).val i =
    (1 - min (max t 0) 1) * x.val i + min (max t 0) 1 * y.val i := by
  let s := min (max t 0) 1
  change max (1-s) 0 * _ + max s 0 * _ = _
  rw [max_eq_left (by unfold s; (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 have q5 := fun (q1 : ¬0 ≤ 1 - min (max t 0) 1) => q1 (Tropic.Op.minY q3 (max t 0) (Tropic.Step.one q3))
                                 exact Classical.byContradiction q5) : 0 ≤ 1-s), max_eq_left (by unfold s; (set_option backward.isDefEq.respectTransparency false in
                                                                                                            let q2 := max t 0
                                                                                                            let q3 := min q2 1
                                                                                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                            let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                            let q7 := Tropic.Op.sub q6 q2 q3
                                                                                                            let q8 := Tropic.Step.zero q6
                                                                                                            let q9 := Tropic.Step.one q6
                                                                                                            let q10 := Tropic.Op.sub q6 q9 q3
                                                                                                            let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h =>
                                                                                                                                               q3) fun h => q9)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q2 q8) fun h =>
                                                                                                              q8) (Tropic.fork q6 5 (fun h => q2) fun h => q7)) }
                                                                                                            have q12 := Tropic.spot_intro q6 q11 3 (Tropic.Op.sub q6 q2 q8) 11 rfl rfl
                                                                                                            have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q6 q11 4 q8 11 rfl rfl) _ _
                                                                                                              (Tropic.spot_intro q6 q11 5 q2 11 rfl rfl) (Tropic.Op.subRow q6 q2 q8)
                                                                                                            have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 6 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q3 11 rfl rfl) _ _
                                                                                                              (Tropic.spot_intro q6 q11 5 q2 11 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
                                                                                                            have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                                                                            have q16 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)
                                                                                                            have q17 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q11 4 q8 11 rfl rfl) q16
                                                                                                            have q18 := Tropic.Lin.plus q6 q11 true q3 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                              (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                              (Nat.pow 11 5))))) (Tropic.Lin.ofZero _ _ true q3 _ q15) (Tropic.Pack.spot (Nat.pow 11 4)) q17
                                                                                                            have q20 := Tropic.Lin.ofGood _ _ true q3 false _ _ q12 (Tropic.Op.maxY q6 t q8)
                                                                                                            have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q3 11 rfl rfl) _ _
                                                                                                              (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Op.subRow q6 q9 q3)
                                                                                                            have q35 := fun (q1 : ¬0 ≤ q3) => have q24 := (fun (q4 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q7) =>
                                                                                                              have q19 := (Tropic.Lin.ofSmall q6 q11 true q3 true q7 (Tropic.Pack.spot (Nat.pow 11 6))
                                                                                                              (Tropic.spot_intro q6 q11 6 q7 11 rfl rfl) q4 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q20
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q19 :); have q22 := (Tropic.Lin.plus q6 q11 true q3 (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                                                              (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                              (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.spot
                                                                                                              (Nat.pow 11 4))) q18 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                              (Nat.pow 11 6)))) q21 :); (Tropic.Lin.finish q6 q11 true q3 false (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                                              (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot
                                                                                                              (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) q22 0
                                                                                                              (@Tropic.checked q6 q11 _ 11 rfl rfl) q1 :) :); have q26 := (fun (q25 : Tropic.Good q6 false false q3) => q1
                                                                                                              (Tropic.Step.of_zero q6 q3 false q25) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q26 :);
                                                                                                              have q28 := (Tropic.Step.of_zero _ q10 true (Tropic.Op.minComp _ _ q9 q27) :); have q29 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                                                                                                              (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q28 :); have q30 := (Tropic.Lin.ofGood q6 q11 true q9 true q3 (Tropic.Pack.spot
                                                                                                              (Nat.pow 11 1)) (Tropic.spot_intro q6 q11 1 q3 11 rfl rfl) (Tropic.Step.sign_cover q6 q3 q1) :);
                                                                                                              have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q30 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                              (Nat.pow 11 0))) q29 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q32) _ q31 :);
                                                                                                              (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) _ q33 0 (@Tropic.checked q6 q11 _ 11 rfl rfl)
                                                                                                                 (Tropic.Step.pos_one q6) :)
                                                                                                            exact Classical.byContradiction q35) : 0 ≤ s)]

theorem res_eq (i) : x.res i = G.res (x.val i) := rfl

@[simp] theorem val_zero (i) : (F.zero).val i = 0 := rfl
@[simp] theorem val_const (a ma i) : (F.const a ma).val i = a := rfl
@[simp] theorem val_inf (i) : (x.inf y).val i = min (x.val i) (y.val i) := rfl
@[simp] theorem val_sup (i) : (x.sup y).val i = max (x.val i) (y.val i) := rfl
@[simp] theorem val_add (i) : (x.add y).val i = x.val i + y.val i := rfl
@[simp] theorem val_shift (a ma i) : (x.shift a ma).val i = x.val i + a := rfl
@[simp] theorem val_scale (a ma i) : (x.scale a ma).val i = max a 0 * x.val i := rfl
@[simp] theorem val_clamp (a b ma mb i) : (x.clamp a b ma mb).val i = min (max (x.val i) a) b :=
  rfl
@[simp] theorem val_clip (b mb i) : (x.clip b mb).val i = min (max (x.val i) (-b)) b := rfl
@[simp] theorem val_combine (f h i) : (x.combine y f h).val i = f (x.val i) (y.val i) := rfl
@[simp] theorem val_rescore (f m b l i) : (x.rescore f m b l).val i = f (x.val i) := rfl

@[simp] theorem res_zero (i) : (F.zero).res i = 0 := Scale.res_zero
@[simp] theorem res_const (a ma i) : (F.const a ma).res i = (G.res a) := rfl
@[simp] theorem res_inf (i) : (x.inf y).res i = min (x.res i) (y.res i) :=
  Scale.res_min (x.mod i) (y.mod i)
@[simp] theorem res_sup (i) : (x.sup y).res i = max (x.res i) (y.res i) :=
  Scale.res_max (x.mod i) (y.mod i)
@[simp] theorem res_add (i) : (x.add y).res i = x.res i + y.res i :=
  Scale.res_add (x.mod i) (y.mod i)
@[simp] theorem res_shift (a ma i) : (x.shift a ma).res i = x.res i + (G.res a) :=
  Scale.res_add (x.mod i) ma
@[simp] theorem res_scale (a ma i) : (x.scale a ma).res i = max (G.res a) 0 * x.res i := by
  rw [res_eq,val_scale,Scale.res_mul (ma.max G.mod_zero) (x.mod i),
    Scale.res_max ma G.mod_zero,Scale.res_zero,res_eq]
@[simp] theorem res_clamp (a b ma mb i) :
    (x.clamp a b ma mb).res i = min (max (x.res i) (G.res a)) (G.res b) := by
  simp [clamp,Flag.clamp]
@[simp] theorem res_clip (b mb i) :
    (x.clip b mb).res i = min (max (x.res i) (-G.res b)) (G.res b) := by
  simp [clip,Flag.clip,Scale.res_neg]

@[simp] theorem res_seg (t i) : (x.seg y t).res i =
    (1 - G.res (min (max t 0) 1)) * x.res i + G.res (min (max t 0) 1) * y.res i := by
  let s := min (max t 0) 1
  have m : G.Mod s := by unfold s; (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := min (max t 0) 1
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    let q6 := Tropic.Step.one q5
                                    have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                    let q10 := Tropic.Step.two q5
                                    let q11 := Tropic.Op.sub q5 q6 q2
                                    let q12 := Tropic.Step.zero q5
                                    let q13 := Tropic.Op.sub q5 (max t 0) q2
                                    let q14 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q11)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                                      Tropic.Op.sub q5 (max t 0) q12) fun h => q12) (Tropic.fork q5 5 (fun h => max t 0) fun h => q13)) }
                                    have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 2 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) (Tropic.Op.subRow q5 q6 q2)
                                    have q16 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                    have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 3 _ 15 rfl rfl) q12 _ (@Tropic.spot_intro q5 q14 4 q12 15 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q14 5 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q12))) _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 q13 _ (@Tropic.spot_intro q5 q14 6 q13 15 rfl rfl) q2 _
                                      (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 5 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ (Tropic.Lin.rzNeg _ _ _ q15))
                                    have q28 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12)
                                    have q29 := Tropic.Lin.ofGood q5 q14 true q11 false q12 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q14 4 q12 15 rfl rfl) q28
                                    have q30 := Tropic.Lin.plus q5 q14 true q11 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))))
                                      (Tropic.Lin.ofZero _ _ true q11 _ q27) (Tropic.Pack.spot (Nat.pow 15 4)) q29
                                    have q37 := Tropic.spot_intro q5 q14 3 (Tropic.Op.sub q5 (max t 0) q12) 15 rfl rfl
                                    have q38 := Tropic.Lin.ofGood _ _ true q11 false _ _ q37 (Tropic.Op.maxY q5 t q12)
                                    have q49 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 15 2)))))) 15 rfl rfl
                                    have q51 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q17 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q14 _ _ q6 _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) q2 _
                                      (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 q14 _ q10 q2 _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) q17
                                      (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q14 _ 15 rfl rfl)) :); have q20 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                      (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) q19 :); have q24 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 q11) => have q21 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                      (Tropic.spot_intro q5 q14 2 q11 15 rfl rfl) q9 :); have q22 := (Tropic.Lin.plus q5 q14 false q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q20 (Tropic.Pack.spot (Nat.pow 15 2)) q21 :);
                                      (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q22) 0 (@Tropic.checked q5 q14 _ 15 rfl rfl) (Tropic.Step.cmp_z q5
                                      (Scale.v G) q2 q6 q1) :) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q11 15 rfl rfl) (Classical.byContradiction q24)
                                      (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q34 := (fun (q32 : ¬Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q24) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Op.minComp _ _ q6 q32) :); have q35 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q34) :);
                                      have q36 := (Tropic.Lin.ofGood q5 q14 true q11 true q13 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q5 q14 6 q13 15 rfl rfl) q35 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                      (Nat.pow 15 3)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q36 :); have q44 := (fun (q41 : Tropic.Good q5 true true q11) => have q42 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.minY q5
                                      (max t 0) q6) q41 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) q42 :) :); have q46 := (fun (q26 : ¬Tropic.Cmp q5 q10 q11 q6) =>
                                      have q31 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) q26 :); have q40 := (Tropic.Lin.plus q5 q14 true q11 (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 15 0))) q31 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q39 :); (Tropic.Lin.finish q5 q14 true q11 true (Tropic.Pack.spot
                                      (Nat.pow 15 2)) (Tropic.spot_intro q5 q14 2 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                      (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
                                      (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))))) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q40) 0 (@Tropic.checked q5 q14 _ 15 rfl rfl) q44 :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q24) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 2 q11 15 rfl rfl) _ _
                                      (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) (Classical.byContradiction q46) q47 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q25 _ q48) q49 :); (Tropic.Mag.finish _ _ q50 :)
                                    exact Classical.byContradiction q51)
  simp only [res_eq,val_seg]
  rw [Scale.res_add ((G.mod_one.sub m).mul (x.mod i)) (m.mul (y.mod i)),
    Scale.res_mul (G.mod_one.sub m) (x.mod i),Scale.res_mul m (y.mod i),
    Scale.res_sub G.mod_one m,Scale.res_one]

variable {x}
theorem Ordered.rescore (o : x.Ordered) (f m b l) : (x.rescore f m b l).Ordered :=
  fun i => (o i).trans (Flag.le_cut_rescore le_rfl)
theorem Ordered.scale (o : x.Ordered) (a) (ma : G.Mod a) :
    (x.scale a ma).Ordered := o.rescore _ _ _ _
theorem Ordered.shift (o : x.Ordered) (a) (ma : G.Mod a) :
    (x.shift a ma).Ordered := o.rescore _ _ _ _

open Tally

theorem Ordered.defect_zero (o : x.Ordered) (h : V.Sub → G.R) (t)
    (l : Legal h) : F.defect h (X.cut t) = 0 := by
  unfold defect; (suffices q0 : ∀ (i : NSA.Obj.El F.index), gap h (F.pre i) (F.post i ⊓ X.cut t) = 0 from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El F.index) (q3 : Plot q2) => have q4 := (Plot.app (@legal_gap G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q5 := (Plot.app (Plot.app q4
                       (l q1)) (Plot.app (@legal_pre G κ C V F q1) q3) :); have q6 := (Plot.app (@Sub.legal_inf G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q7 := (Plot.app q6 (Plot.app
                       (@legal_post G κ C V F q1) q3) :); have q8 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) (X.cut t) q1 :); (Plot.app q5 (Plot.app q7 q8) :)
                     have q10 := @legal_fun (NSA.Obj.El F.index) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn F.index) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                       gap h (F.pre i) (F.post i ⊓ X.cut t)) q9
                     have q11 := @small G κ C V F
                     have q12 := @Scale.small_hFinite _ _ q11
                     let q13 := @HFinset.univ F.index q12
                     have q14 := @testable_sub _ (HFinset.pred q13) (@Scale.Small.testable _ _ q11)
                     have q15 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q14
                     have q16 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q11)
                     have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El F.index) Scale.sum (instSummatorRElReval (HMeasure.count q13)) (fun i => gap h (F.pre i) (F.post i ⊓ X.cut t)) q10
                     have q18 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El F.index) Scale.sum (instSummatorRElReval (HMeasure.count q13))
                     have q19 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ (@instSupportCount F.index q13)
                     have q20 := @Scale.instIsStrictOrderedRingR G
                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q17 q18 True.intro q0))
  intro i
  rcases le_or_gt t (x.val i) with e|e
  · rw [inf_of_le_left ((o i).trans (X.antitone e))]
    exact gap_of_le _ (F.pre_le_post i)
  · exact gap_of_ge _ (F.outside (x.high e))

variable (x)

/-- A function additive on marked sets lifts by the usual score formula. -/
theorem lift_eq (h : V.Sub → G.R) (w : F.index → G.R)
    (e : ∀ {a p} [DecidablePred p], F.Marks a p →
      h a - h ⊥ = Scale.sum (fun i => if p i then w i else 0))
    (lh : Legal h) (lw : Legal w) :
    X.lift h = Scale.sum (fun i => x.res i * w i) := by
  have eq : (fun i => x.res i * w i) =
      fun i => (Piece.stair (x.val i) (x.mod i) (w i)).integral :=
    funext fun i => (Piece.integral_stair ..).symm
  rw [eq]; (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @Eq (Scale.R G) (h (X.cut t) - h (Flag.cut 0 t)) (@reval F.index G (@HMeasure.count F.index (@HFinset.univ F.index (Scale.small_hFinite G F.index)))
              (@Scale.instModMassCountOfLight F.index G (@HFinset.univ F.index (Scale.small_hFinite G F.index)) Scale.sum._proof_1) (fun i => (if t ≤ x.val i then w i else 0) - if t ≤ 0 then w i else 0)) from (by
               set_option backward.isDefEq.respectTransparency false in
               have q2 := @congrArg _ (Scale.R G → Prop) _ _ Eq (Flag.lift_layer X _ (fun (q1 : Probe) => lh q1))
               have q3 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ (@small G κ C V F))
               have q4 := @Scale.small_hFinite _ _ (@small G κ C V F)
               have q5 := @testable_sub _ (@HFinset.pred F.index (@HFinset.univ F.index q4)) (@Scale.Small.testable _ _ (@small G κ C V F))
               have q6 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q5
               have q17 := @mod G κ C V F X x
               have q19 := fun (q7 : Probe) => have q16 := (fun (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q7.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El F.index) (q11 : Plot q10) => have q12 := (Plot.app (@Piece.legal_stair G q8) (Plot.app
                 (@legal_val G κ C V F X x q8) q11) :); have q14 := (fun (q13 : NSA.Obj.El q8.obj) => @mod G κ C V F X x (q10 q13) :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ q12 q14 (plot_proof q14) :); (Plot.app q15 (Plot.app
                 (lw q8) q11) :) :); (@plot_fun q7 (fun i => NSA.Obj.El F.index) (fun i x => Piece G) (internalSpace Dyn) Piece.space (fun i => instLawElInternalSpaceDyn F.index) (fun i x => Piece.instLawSpace) (fun i i_1 => Piece.stair
                                        (x.val i_1) (q17 i_1) (w i_1)) q16 :)
               have q20 := congr q2 (Eq.symm (@Piece.integral_mix _ _ _ q3 q6 _ q19))
               have q29 := fun (q28 : Probe) => lh q28
               have q31 := fun (q21 : NSA.Obj.El (fixed ℝ)) => have q24 := (fun (q22 : NSA.Obj.El F.index) => Piece.stair_val _ (@mod G κ C V F X x q22) (w q22) q21 :); have q25 := (@reval.congr_simp _ _ _ _ rfl q3 _ _ (funext q24) :);
                 let q26 := (@Piece.val G (@Piece.mix G F.index (@HMeasure.count F.index (@HFinset.univ F.index q4)) _ _ (fun i => Piece.stair (x.val i) (q17 i) (w i)) q19) q21 :); have q27 := (@congrArg _ Prop q26 _ (Eq (h (X.cut q21) - h
                 (Flag.cut 0 q21))) q25 :); have q30 := (@id (@Eq Prop (Piece.Layer.Rule.Goal Eq q21 ((Flag.density X h q29).val q21) q26) (@Eq (Scale.R G) (h (X.cut q21) - h (Flag.cut 0 q21)) (@reval F.index G (@HMeasure.count F.index
                 (@HFinset.univ F.index q4)) _ (fun i => (if q21 ≤ x.val i then w i else 0) - if q21 ≤ 0 then w i else 0)))) q27 :); (Eq.mpr q30 (q0 q21) :)
               exact Eq.mpr (id q20) (Piece.Layer.both q31)); intro t)
  rw [← sub_sub_sub_cancel_right _ _ (h ⊥),e (x.marks t),e (F.zero.marks t)]
  (suffices q0 : ∀ (i : NSA.Obj.El F.index), ((if t ≤ x.val i then w i else 0) - if t ≤ (zero F).val i then w i else 0) = (if t ≤ x.val i then w i else 0) - if t ≤ 0 then w i else 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := F.index
      have q5 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
      let q6 := Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty t
      have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q7 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (@legal_auto _ _ _ q5 q6 q1) (Plot.app (@legal_val G κ C V F X x q1) q4) :);
        have q8 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q7 :); (@plot_ite _ _ _ _ _ (fun i => LinearOrder.toDecidableLE t (x.val (q2 i))) _ _ q8 (Plot.app (lw q1) q4) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q1) :)
      let q11 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q12 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q11 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => if t ≤ x.val i then w i else 0) q10
      have q13 := @small G κ C V F
      have q14 := @Scale.small_hFinite _ _ q13
      let q15 := @HMeasure.count q3 (@HFinset.univ q3 q14)
      have q16 := @testable_sub _ (@HFinset.pred q3 (@HFinset.univ q3 q14)) (@Scale.Small.testable _ _ q13)
      have q17 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q16
      have q18 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q13)
      have q19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q15) (fun i => if t ≤ x.val i then w i else 0) q12
      have q27 := fun (q20 : Probe) (q21 : NSA.Obj.El q20.obj → NSA.Obj.El q3) (q22 : Plot q21) => have q23 := (Plot.app (@legal_val G κ C V F 0 (zero F) q20) q22 :); have q24 := (Transfer.Prog.plot_push _ (fun ρ => ℝ)
        (@legal_auto _ _ _ q5 q6 q20) q23 :); have q25 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q24 :);
        (@plot_ite _ _ _ _ _ (fun i => LinearOrder.toDecidableLE t ((zero F).val (q21 i))) _ _ q25 (Plot.app (lw q20) q22) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q20) :)
      have q28 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q11 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => if t ≤ (zero F).val i then w i else 0) q27
      have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q15) (fun i => if t ≤ (zero F).val i then w i else 0) q28
      have q38 := fun (q30 : Probe) (q31 : NSA.Obj.El q30.obj → NSA.Obj.El q3) (q32 : Plot q31) => have q33 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (@legal_auto _ _ _ q5 q6 q30) (Plot.app (@legal_val G κ C V F X x q30) q32) :);
        have q34 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q33 :); have q35 := (@plot_ite _ _ _ _ _ (fun i => LinearOrder.toDecidableLE t (x.val (q31 i))) _ _ q34 (Plot.app (lw q30) q32) (@legal_auto _ _ _
        (Scale.instAllLegalR G) 0 q30) :); have q36 := (plot_ite (@legal_auto _ _ _ instAllLegalProp (t ≤ 0) q30) (Plot.app (lw q30) q32) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q30) :);
        (Plot.app (Plot.app (@Scale.legal_sub G q30) q35) q36 :)
      have q39 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q11 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
        (if t ≤ x.val i then w i else 0) - if t ≤ 0 then w i else 0) q38
      have q40 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q15) (fun i => (if t ≤ x.val i then w i else 0) - if t ≤ 0 then w i else 0) q39
      have q41 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q17 q18 _ (@instSupportCount q3 (@HFinset.univ q3 q14))
      have q42 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.sub _ q19 q29) q40 True.intro q0))
  intro; rfl

theorem lift_defect (h : V.Sub → G.R) (l : Legal h) :
    X.lift h + X.lift (F.defect h) = Scale.sum (fun i => x.res i * F.step h i) := by
  rw [← Flag.lift_add (lh := by exact fun I => l I) (lk := by exact fun I => Plot.app (legal_defect F I) (l I)) _ _ _]
  refine x.lift_eq (lh := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (l J) ‹Plot x›)) (Plot.app (Plot.app (legal_defect F J) (l J)) ‹Plot x›))
    (lw := by exact fun I => Plot.app (legal_step F I) (l I)) _ _ ?_
  intro a p _ m
  rw [← m.formula (l := by exact fun I => l I) h, F.defect_bot (l := by exact fun I => l I) h]
  ring

theorem Ordered.lift {x : F.Code X} (o : x.Ordered)
    (h : V.Sub → G.R) (l : Legal h) :
    X.lift h = Scale.sum (fun i => x.res i * F.step h i) := by
  rw [← x.lift_defect (l := by exact fun I => l I) h,left_eq_add]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), defect F h (X.cut t) - defect F h (Flag.cut 0 t) = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := fun (q1 : Probe) => Plot.app (@legal_defect G κ C V F q1) (l q1)
      have q3 := @congrArg _ (Scale.R G → Prop) _ _ Eq (Flag.lift_layer X _ q2)
      have q6 := fun (q4 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal Eq q4 ((Flag.density X (defect F h) q2).val q4) (Piece.val 0 q4)) (q0 q4)
      exact Eq.mpr (id (congrFun' q3 0)) (Piece.Layer.left q6)); intro t)
  rw [o.defect_zero (l := by exact fun I => l I) h,Flag.cut_zero]
  split <;> simp [F.defect_bot (l := by exact fun I => l I) h,F.defect_top (l := by exact fun I => l I) h]

theorem lift_add (o : (x.add y).Ordered)
    (h : V.Sub → G.R) (l : Legal h) :
    (X+Y).lift h =
      (X.lift h + X.lift (F.defect h)) + (Y.lift h + Y.lift (F.defect h)) := by
  rw [o.lift (l := by exact fun I => l I) h,x.lift_defect (l := by exact fun I => l I) h,y.lift_defect (l := by exact fun I => l I) h]
  (suffices q0 : ∀ (i : NSA.Obj.El F.index), res (add x y) i * step F h i = res x i * step F h i + res y i * step F h i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := F.index
      have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@legal_res G κ C V F (X + Y) (add x y) q1) q4 :); have q6 := (Plot.app (Plot.app (@legal_step G κ C V F q1) (l q1)) q4 :);
        (Plot.app (Plot.app (@Scale.legal_mul G q1) q5) q6 :)
      let q9 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q10 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => res (add x y) i * step F h i) q8
      have q11 := @small G κ C V F
      have q12 := @Scale.small_hFinite _ _ q11
      let q13 := @HMeasure.count q3 (@HFinset.univ q3 q12)
      have q14 := @testable_sub _ (@HFinset.pred q3 (@HFinset.univ q3 q12)) (@Scale.Small.testable _ _ q11)
      have q15 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q14
      have q16 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q11)
      have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q13) (fun i => res (add x y) i * step F h i) q10
      have q23 := fun (q18 : Probe) (q19 : NSA.Obj.El q18.obj → NSA.Obj.El q3) (q20 : Plot q19) => have q21 := (Plot.app (@Scale.legal_mul G q18) (Plot.app (@legal_res G κ C V F X x q18) q20) :); have q22 := (Plot.app (Plot.app
        (@legal_step G κ C V F q18) (l q18)) q20 :); (Plot.app q21 q22 :)
      have q24 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => res x i * step F h i) q23
      have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q13) (fun i => res x i * step F h i) q24
      have q31 := fun (q26 : Probe) (q27 : NSA.Obj.El q26.obj → NSA.Obj.El q3) (q28 : Plot q27) => have q29 := (Plot.app (@Scale.legal_mul G q26) (Plot.app (@legal_res G κ C V F Y y q26) q28) :); have q30 := (Plot.app (Plot.app
        (@legal_step G κ C V F q26) (l q26)) q28 :); (Plot.app q29 q30 :)
      have q32 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => res y i * step F h i) q31
      have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q13) (fun i => res y i * step F h i) q32
      have q34 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ (@instSupportCount q3 (@HFinset.univ q3 q12))
      have q35 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q17 (Sums.add _ q25 q33) True.intro q0))
  intro; rw [res_add,add_mul]

theorem tr : X.tr = Scale.sum (fun i => x.res i * F.mass i) := by
  refine x.lift_eq (lh := by exact fun I => Plot.app (Sub.legal_dim I) (legal_auto V I)) (lw := by exact fun I => legal_mass F I) Sub.dim F.mass ?_
  intro _ _ _ m
  rw [Sub.dim_bot,sub_zero,m.dim]

end Code

end OAI.NumberTheory.RankCircuits.HX.Obj.Frame
