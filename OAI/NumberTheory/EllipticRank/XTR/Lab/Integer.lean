-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Bend

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

section

variable {V : C.Obj} {X Y A : V.Flag} {s : Stage X Y} {f : Stage.Fn}

theorem stage_zfloor (e : s.Eval A f) :
    s.Eval A.zfloor (fun x y => hfloor (f x y)) := e.rescore ..

theorem stage_integral (e : s.Eval A f) :
    s.Two A.Integral (fun x y => ↑(hfloor (f x y)) = f x y) := by
  refine Iff.trans ?_ ((stage_zfloor e).eq_iff e)
  exact ⟨fun h => HX.Obj.Flag.ext (fun t => by rw [Flag.cut_zfloor,h]),
    fun h => h ▸ A.integral_zfloor⟩

theorem stage_ZOn (e : s.Eval A f) (a b) :
    s.Two (A.ZOn a b) (fun x y => ↑(hfloor (f x y)) = f x y ∧ ↑a ≤ f x y ∧ f x y ≤ ↑b) := by
  refine ⟨fun h i k => ⟨(stage_integral e).mp h.integral i k,
    (e.within_iff ..).mp h.within i k⟩, fun h => ?_⟩
  exact ⟨(stage_integral e).mpr (fun i k => (h i k).1),
    (e.within_iff ..).mpr (fun i k => (h i k).2)⟩

end

variable {p : G.R} {X X' Y Y' Z W : E.Ray}

namespace Ray

def Integral (X : E.Ray) := ∀ w, (X w).Integral
/-- Integer scores, radius r. -/
def ZBox (X : E.Ray) (r : ℤˢ) := ∀ w, (X w).ZOn (-r) r
def Whole (p : G.R) (X : E.Ray) := ∃ r : ℤˢ, 0 ≤ r ∧ (r : ℝˢ) ≼ₐ[p.val] 1 ∧ X.ZBox r

variable {r s : ℤˢ}

theorem ZBox.whole (h : X.ZBox r) (n : 0 ≤ r) (m : (r : ℝˢ) ≼ₐ[p.val] 1) :
    X.Whole p := ⟨r,n,m,h⟩

theorem ZBox.mono (h : X.ZBox r) (m : r ≤ s) : X.ZBox s :=
  fun w => (h w).mono (neg_le_neg m) m

theorem ZBox.add (h : X.ZBox r) (k : Y.ZBox s) : (X + Y).ZBox (r+s) := by
  intro w; rw [neg_add]
  exact (h w).add (k w)

theorem ZBox.zero : (0:E.Ray).ZBox 0 := fun _ => by rw [neg_zero]; exact Flag.zOn_zero
theorem ZBox.integral (h : X.ZBox r) : X.Integral := fun w => (h w).integral

theorem Whole.zero : (0:E.Ray).Whole p := ⟨0,le_rfl, by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                    have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                                    have q6 := fun (q1 : ¬Grow (Scale.R.val p) 0 1) => Tropic.Step.cmp_z q3 (Scale.R.val p) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                                    exact Classical.byContradiction q6), .zero⟩

theorem Whole.add (h : X.Whole p) (k : Y.Whole p) : (X + Y).Whole p := by
  obtain ⟨r,n,m,h⟩ := h
  obtain ⟨s,n',m',k⟩ := k
  exact (h.add k).whole (add_nonneg n n') (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 : (Hy ℝ) := hintCast r + hintCast s
                                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                          let q6 := Tropic.Step.one q5
                                                          have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                          let q10 := Tropic.Step.two q5
                                                          have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast s) fun h => hintCast r) }) 3
                                                            (hintCast r) 7 rfl rfl
                                                          have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast s) fun h => hintCast r) }) 2
                                                            (hintCast s) 7 rfl rfl
                                                          have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast s) fun h =>
                                                            hintCast r) }) 1 q2 7 rfl rfl
                                                          have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q2)
                                                          have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                          have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast s) fun h =>
                                                            hintCast r) }) 0 q6 7 rfl rfl
                                                          have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast s) fun h => hintCast r) })
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 7 1)))))) 7 rfl rfl
                                                          have q29 := fun (q1 : ¬Grow (Scale.R.val p) q2 1) => have q19 := (fun (q16 : Tropic.Cmp q5 q10 q2 (hintCast r)) => have q17 := (Tropic.Mag.plus _ _ _ _
                                                            (@Tropic.Mag.weak q5 _ _ _ _ _ q11 q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) m (@Tropic.Step.cmp_link q5 q10 q2 _ q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1))
                                                            (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                                            have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) _ _ q13 q1 q8 _ q17 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q18 :) :);
                                                            have q22 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hintCast s)) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
                                                            (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q19) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q9) :); (Tropic.Lin.finish _ _ _ _ false _
                                                            (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.R.val p) q2 q6 q1) :) :);
                                                            have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 (Scale.R.val p) q2 q6 q1) :);
                                                            have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q24 m' q23 (Tropic.Mag.rootMark q5 (Scale.R.val p)) :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _
                                                            (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q12 (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 (Scale.R.val p) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                                            have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q13 q1 q8 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                                          exact Classical.byContradiction q29))

theorem Whole.fits (h : X.Whole p) (k : Y.Whole p) :
    ∃ r : ℤˢ, 0 ≤ r ∧ (r : ℝˢ) ≼ₐ[p.val] 1 ∧ X.ZBox r ∧ Y.ZBox r := by
  obtain ⟨r,n,m,h⟩ := h
  obtain ⟨s,n',m',k⟩ := k
  rcases le_total r s with e|e
  · exact ⟨s,n',m',h.mono e,k⟩
  · exact ⟨r,n,m,h,k.mono e⟩

theorem Whole.integral (h : X.Whole p) : X.Integral := h.choose_spec.2.2.integral

theorem ZBox.energy (h : X.ZBox r) (m : G.Mod r) : X.energy ≤ G.res' r m ^ 2 := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (X.val w) (X.val w) ≤ Scale.res' G (hintCast r) m ^ 2 * dim (E.V w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @stat_const G κ C E (Scale.res' G (hintCast r) m ^ 2)
      exact Stat.le (@stat_energy G κ C E X) q1
        (id q0))); intro w; (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-r)) x) (x ≤ hintCast r))) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (x * x) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (hintCast r) 2) 1) from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        let q1 := X.val w
                                                                        have q2 := @Stage.Eval.x G κ C (E.V w) q1 q1 (stageOf q1 q1)
                                                                        have q3 := Stage.Val.mul_l (@Stage.dim G κ C (E.V w) q1 q1 (stageOf q1 q1)) (Stage.Scalar.pow (Stage.scalar_rep _ m) 2)
                                                                        have q4 := Stage.usingHyp _ (Stage.le (Stage.Eval.pair q2 q2) q3) (@Stage.Two.hyp G κ C _ q1 q1 _ _ _ (@stage_ZOn G κ C _ q1 q1 q1 _ _ q2 _ r)) (h w)
                                                                        exact Stage.finish _ q4 q0))
  push_cast; intros; (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 _ _ _ qi2
                      let q2 := fixed ℝ
                      let q3 := qi1 * qi1
                      let q4 : (Hy ℝ) := hintCast r
                      let q5 := q4 ^ 2
                      let q6 := q5 * 1
                      have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q8 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                      have q9 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                      have q10 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q4 _ _ _ 1 1 q9
                      have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                      let q12 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q4 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                      have q13 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q12
                      have q14 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) qi1 _ _ _ 1 q13
                      have q15 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                      let q16 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q4 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                      let q17 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q16
                      let q18 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) qi1 1 q12
                      have q19 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q17 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q18)
                      have q20 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q11 q15 q19
                      have q21 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q12
                      have q22 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) qi1 _ _ _ 1 q21
                      have q23 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                      have q24 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) qi1 _ _ _ 1 1 q9
                      have q25 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q24 rfl
                      let q26 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) qi1 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8)))
                      have q27 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q18) q26
                      have q28 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q23 q25 q27
                      have q29 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q17 q26
                      have q30 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q31 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q17 q26)
                      have q32 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q29 q30 q31
                      have q33 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q20 q28 q32
                      let q34 := Tropic.Op.sub q8 (-hintCast r) qi1
                      let q35 := Tropic.Op.sub q8 qi1 q4
                      have q36 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q8 q34 q35)
                      have q37 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q38 := Tropic.X.NF.sub _ (Tropic.Step.zero q8) _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 q4) rfl (Tropic.X.NF.atom q8 q4) q37
                      have q39 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) qi1 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q40 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q12)
                      have q41 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q39 q40
                      have q42 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (-hintCast r) qi1) q38 (Tropic.X.NF.atom q8 qi1) q41
                      let q43 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) qi1 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8)))
                      have q44 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q43
                      have q45 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q37 q44
                      have q46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 qi1 q4) (Tropic.X.NF.atom q8 qi1) (Tropic.X.NF.atom q8 q4) q45
                      have q47 := @Iff.mp _ (Tropic.Good q8 true true q34) (Tropic.Op.leSub q8 (-hintCast r) qi1) (And.left (@And.right _ _ qi2))
                      have q48 := @Iff.mp _ (Tropic.Good q8 true true q35) (Tropic.Op.leSub q8 qi1 q4) (And.right (@And.right _ _ qi2))
                      let q49 := Tropic.Op.sub q8 q3 q6
                      have q50 := Tropic.X.D.good _ _ q49 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ q36 q42 q46 q33) (Tropic.Step.prod_sign _ _ _ _ q36 _ _ q47 q48)
                      have q51 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                      let q52 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) qi1 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8)))
                      have q53 := Tropic.X.NF.mul q8 qi1 qi1 q3 q43 q43 q52 rfl (Tropic.X.NF.atom q8 qi1) (Tropic.X.NF.atom q8 qi1) q51
                      have q54 := Tropic.Op.flipMul q8 q5 (Tropic.Step.one q8) q6 rfl
                      have q55 := Tropic.Op.scaleMul _ _ _ _ _ _ q54 (Tropic.Op.oneRow q8)
                      have q56 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                      have q57 := Tropic.X.NF.mul _ q4 q4 q5 _ _ _ (Tropic.Op.powTwo q8 q4) (Tropic.X.NF.atom q8 q4) (Tropic.X.NF.atom q8 q4) q56
                      have q58 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16
                      have q59 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                      have q60 := Tropic.X.NF.scale q8 q5 q6 q17 q17 0 1 0 0 rfl q55 q57 q59
                      have q61 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q62 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q52
                      have q63 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q61 q62
                      have q64 := Tropic.X.NF.sub q8 q3 q6 q49 q52 q17 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q16) q52)
                        (Tropic.Op.subRow q8 q3 q6) q53 q60 q63
                      have q65 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q66 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) qi1 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q67 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                      have q68 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q65 q66 q67
                      have q69 := @Iff.mpr (q3 ≤ q6) (Tropic.Good q8 true true q49) (Tropic.Op.leSub q8 q3 q6) (Tropic.X.D.doneNeg _ _ _ _ _ q50 q64 q68)
                      exact Classical.byContradiction (fun (q1 : ¬q3 ≤ q6) => q1 q69))

set_option maxHeartbeats 4000000 in
theorem Whole.mild (h : X.Whole p) : X.Mild p := by
  (set_option backward.isDefEq.respectTransparency false in
   have q9 := @Scale.instIsStrictOrderedRingR G
   have q11 := fun (q8 : Tropic.Good { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } false false
     (Tropic.Step.one { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
   have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   have q21 := fun (q19 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } false false
     (Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Scale.R.val p))) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q19)
   have q22 := Tropic.Mag.twoMark ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) (Scale.v G)
   have q49 := Tropic.Mag.rootMark ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) (Tropic.Mag.join { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Scale.v G) (Scale.R.val p))
   have q92 := Tropic.Mag.rootMark ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }) p
   have q97 := Tropic.Mag.twoMark ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }) p
   have q105 := fun (q1 : NSA.Obj.El (fixed ℤ)) (q2 : 0 ≤ q1 ∧ Grow (Scale.R.val p) (hintCast q1) 1 ∧ ZBox X q1) => have q16 := (Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
     ({ base := 7, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 1 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 0 (fun h =>
          Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Scale.R.val p)) fun h => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
          (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 2 (fun h => Scale.R.val p) fun h => hintCast q1) }) 1
     (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) 7 rfl rfl :); have q17 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q16) :); have q24 := (Tropic.Mag.ofUnit
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
     ({ base := 7, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 1 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 0 (fun h =>
          Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Scale.R.val p)) fun h => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
          (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 2 (fun h => Scale.R.val p) fun h => hintCast q1) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q17 :);
     have q29 := (Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
     ({ base := 7, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 1 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 0 (fun h =>
          Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Scale.R.val p)) fun h => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
          (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 2 (fun h => Scale.R.val p) fun h => hintCast q1) }) 0
     (Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Scale.R.val p)) 7 rfl rfl :); have q30 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
     ({ base := 7, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 1 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 0 (fun h =>
          Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Scale.R.val p)) fun h => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
          (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 2 (fun h => Scale.R.val p) fun h => hintCast q1) }) 2 (Scale.R.val p) 7 rfl rfl :); have q34 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
     ({ base := 7, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 1 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 0 (fun h =>
          Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Scale.R.val p)) fun h => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
          (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 2 (fun h => Scale.R.val p) fun h => hintCast q1) }) 3 (hintCast q1) 7 rfl rfl :); have q36 := (Tropic.checked
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
     ({ base := 7, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 1 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 0 (fun h =>
          Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Scale.R.val p)) fun h => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
          (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 2 (fun h => Scale.R.val p) fun h => hintCast q1) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl :); have q47 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
     ({ base := 7, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 1 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 0 (fun h =>
          hintCast q1 - Scale.R.val (Scale.res G (hintCast q1))) fun h => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
          (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 2 (fun h => Scale.R.val (Scale.res G (hintCast q1))) fun h => hintCast q1) }) 1
     (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) 7 rfl rfl :); have q48 := (Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
     ({ base := 7, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 1 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 0 (fun h =>
          hintCast q1 - Scale.R.val (Scale.res G (hintCast q1))) fun h => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
          (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 2 (fun h => Scale.R.val (Scale.res G (hintCast q1))) fun h => hintCast q1) }) 3 (hintCast q1) 7 rfl rfl :); have q51 := (Tropic.checked
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
     ({ base := 7, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 1 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 0 (fun h =>
          hintCast q1 - Scale.R.val (Scale.res G (hintCast q1))) fun h => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
          (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 2 (fun h => Scale.R.val (Scale.res G (hintCast q1))) fun h => hintCast q1) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl :); have q58 := (Tropic.Op.subRow
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) (hintCast q1) (Scale.R.val (Scale.res G (hintCast q1))) :); have q59 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ _ q48 q58 :); have q60 := (Tropic.Lin.ofZero _ _ false (Scale.R.val (Scale.res G (hintCast q1))) _ (Tropic.Lin.rzNeg _ _ _ q59) :); have q64 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
     ({ base := 7, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 1 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 0 (fun h =>
          hintCast q1 - Scale.R.val (Scale.res G (hintCast q1))) fun h => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
          (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } 2 (fun h => Scale.R.val (Scale.res G (hintCast q1))) fun h => hintCast q1) }) 0 (hintCast q1 - Scale.R.val (Scale.res G
     (hintCast q1))) 7 rfl rfl :); have q103 := (fun (q5 : Grow (Scale.R.val p) (hintCast q1) 1) (q6 : ZBox X q1) => have q38 := (fun (q12 : ¬Scale.Mod G (hintCast q1)) => have q14 := (Tropic.Step.cmp_z
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) (Scale.v G) (hintCast q1) (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) q12 :);
     have q15 := (Tropic.Step.cmp_link ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) (Scale.R.val p) (hintCast q1)
     (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) q5 q14 :); have q28 := (fun
     (q18 : Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
     (Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Scale.R.val p)) (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })) =>
     have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ q16 q18 q21 q22 :); have q25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q24 _ q23)
     (@Tropic.checked _ _ _ 7 rfl rfl) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 7 rfl rfl) _ _ q16 q5 q14 q25 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _
     (@Tropic.spot_intro _ _ 3 _ 7 rfl rfl) q12 q15 _ q26 (@Tropic.checked _ _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :); have q31 := (Tropic.Mag.weak _ _ _
     (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) _ _ q29 _ _ q30 (Tropic.Step.cost_ub _ _ q28) q21 q22 :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _
     (@Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ q16 (@Scale.R.mod G p) (@Tropic.Step.cmp_link _ _ _ _ (Tropic.Step.cost_ub _ _ q28) q21) (@Tropic.Mag.rootMark _ _)) :); have q33 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q24 _ q32) (@Tropic.checked _ _ _ 7 rfl rfl) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ q16 q5 q14 q33 :);
     have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q34 q12 q15 _ q35 q36 :); (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Classical.byContradiction q38 :); have q40 := (Tropic.spot_intro
     ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
     ({ base := 13, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 1
          (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 0 (fun h => Tropic.Step.one { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
          fun h => energy X) (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 2 (fun h => Scale.res G (hintCast q1))
     (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 3 (fun h => Scale.res' G (hintCast q1) q39 ^ 2) fun h =>
     Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } (energy X) (Scale.res' G (hintCast q1) q39 ^ 2))) }) 0
     (Tropic.Step.one { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }) 13 rfl rfl :); have q41 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q40) :); have q70 := (fun (q42 : ¬Grow p
     (Scale.res G (hintCast q1)) 1) => have q45 := (fun (q44 : Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Scale.R.val p) (Scale.R.val (Scale.res G (hintCast q1)))
     (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })) => q42 (@Iff.mpr _ _ (@RTrop.grow G p _ _) q44) :); have q46 := (Tropic.Step.cmp_link
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) (Scale.v G) (Scale.R.val (Scale.res G (hintCast q1))) (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })
     (@Scale.R.mod G (Scale.res G (hintCast q1))) (Tropic.Step.cmp_z _ _ _ _ q45) :); have q54 := (fun (q43 : ¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Scale.v G) (hintCast q1)
     (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 })) => have q50 := (Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q47 q5 (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.rightMark _ _ _ _ q49) :);
     have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q47 _ _ q48 q43 q46 _ q50 q51 :); have q53 := (Tropic.Mag.joinOut _ _ _ _ q52 (@Tropic.Mag.forceOut _ _ _ _ _ _ q47 _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) q45 q46 _
     (@Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ _ q47 (@Scale.R.mod G (Scale.res G (hintCast q1))) (Tropic.Step.cmp_z _ _ _ _ q45) (@Tropic.Mag.leftMark _ _ _ _ q49)) (@Tropic.checked _ _ _ 7 rfl rfl)) :);
     (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Op.impApp _ _ (@Scale.res_approx G (hintCast q1)) (Classical.byContradiction q54) :); have q56 := (@Iff.mp _
     (¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Scale.v G) (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) (hintCast q1 - Scale.R.val
     (Scale.res G (hintCast q1)))) (@Iff.refl _) q55 :); have q63 := (fun
     (q61 : Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) (Scale.R.val (Scale.res G (hintCast q1)))
     (hintCast q1)) => have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q47 _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) q45 q46 _ (@Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q47 q5 (@Tropic.Step.cmp_link _ _ _ _ q61
     (Tropic.Step.cmp_z _ _ _ _ q45)) (@Tropic.Mag.rootMark _ _)) _ (@Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ _ q48 q61 (Tropic.Step.cmp_z _ _ _ _ q45) (@Tropic.Mag.twoMark _ _)))
     (@Tropic.checked _ _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :); have q67 := (fun
     (q57 : ¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 } (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }) (Scale.R.val (Scale.res G
     (hintCast q1))) (hintCast q1 - Scale.R.val (Scale.res G (hintCast q1)))) => have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q48 q63) (Tropic.Pack.spot
     (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q64 q57) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q60 _ q65) 0 (@Tropic.checked _ _ _ 7 rfl rfl)
     (Tropic.Step.cmp_z _ _ _ _ q45) :) :); have q68 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) (Tropic.Step.cmp_z _ _ _ _ q45) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q56 q68 _ (@Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong _ _ _ _ _ _ q47 _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) q45 q46) _
     (@Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ _ q64 (Classical.byContradiction q67) (Tropic.Step.cmp_z _ _ _ _ q45) q22)) (@Tropic.checked _ _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :);
     have q73 := (Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
     ({ base := 13, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 1
          (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 0 (fun h => Tropic.Step.one { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
          fun h => energy X) (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 2 (fun h => Scale.res G (hintCast q1))
     (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 3 (fun h => Scale.res' G (hintCast q1) q39 ^ 2) fun h =>
     Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } (energy X) (Scale.res' G (hintCast q1) q39 ^ 2))) }) 3 (Scale.res' G (hintCast q1) q39 ^ 2) 13 rfl rfl :);
     have q74 := (Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
     ({ base := 13, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 1
          (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 0 (fun h => Tropic.Step.one { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
          fun h => energy X) (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 2 (fun h => Scale.res G (hintCast q1))
     (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 3 (fun h => Scale.res' G (hintCast q1) q39 ^ 2) fun h =>
     Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } (energy X) (Scale.res' G (hintCast q1) q39 ^ 2))) }) 4
     (Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } (energy X) (Scale.res' G (hintCast q1) q39 ^ 2)) 13 rfl rfl :); have q75 := (Tropic.Op.leSub
     ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }) (energy X) (Scale.res' G (hintCast q1) q39 ^ 2) :); have q76 := (@Iff.mp _
     (Tropic.Good { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } true true (Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } (energy X)
     (Scale.res' G (hintCast q1) q39 ^ 2))) q75 (ZBox.energy q6 q39) :); have q78 := (Tropic.Lin.ofGood ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
     ({ base := 13, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 1
          (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 0 (fun h => Tropic.Step.one { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
          fun h => energy X) (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 2 (fun h => Scale.res G (hintCast q1))
     (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 3 (fun h => Scale.res' G (hintCast q1) q39 ^ 2) fun h =>
     Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } (energy X) (Scale.res' G (hintCast q1) q39 ^ 2))) }) true (energy X) true
     (Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } (energy X) (Scale.res' G (hintCast q1) q39 ^ 2)) (Tropic.Pack.spot (Nat.pow 13 4)) q74 q76 :); have q80 := (Tropic.spot_intro
     ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
     ({ base := 13, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 1
          (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 0 (fun h => Tropic.Step.one { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
          fun h => energy X) (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 2 (fun h => Scale.res G (hintCast q1))
     (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 3 (fun h => Scale.res' G (hintCast q1) q39 ^ 2) fun h =>
     Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } (energy X) (Scale.res' G (hintCast q1) q39 ^ 2))) }) 1 (energy X) 13 rfl rfl :); have q81 := (Tropic.Op.subRow
     ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }) (energy X) (Scale.res' G (hintCast q1) q39 ^ 2) :); have q82 := (Tropic.Lin.ofZero _ _ true (energy X) _
     (Tropic.Lin.radd _ _ _ _ q74 _ _ q73 _ _ q80 q81) :); have q94 := (Tropic.Mag.ofUnit ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
     ({ base := 13, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 1
          (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 0 (fun h => Tropic.Step.one { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
          fun h => energy X) (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 2 (fun h => Scale.res G (hintCast q1))
     (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 3 (fun h => Scale.res' G (hintCast q1) q39 ^ 2) fun h =>
     Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } (energy X) (Scale.res' G (hintCast q1) q39 ^ 2))) }) p (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q41 :);
     have q100 := (Tropic.checked ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
     ({ base := 13, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 1
          (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 0 (fun h => Tropic.Step.one { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
          fun h => energy X) (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 2 (fun h => Scale.res G (hintCast q1))
     (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 3 (fun h => Scale.res' G (hintCast q1) q39 ^ 2) fun h =>
     Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } (energy X) (Scale.res' G (hintCast q1) q39 ^ 2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl :); have q102 := (fun (q7 : ¬Mild p X) => have q86 := (fun
     (q83 : Tropic.Good { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } true true (energy X)) => have q84 := (Tropic.Step.sign_zero
     ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }) (energy X) (@energy_nonneg G κ C E X) q83 :); (Tropic.Step.cmp_z
     ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }) p (energy X) (Tropic.Step.one { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }) q7 q84 :) :);
     have q88 := (fun (q72 : ¬Tropic.Cmp { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } (Tropic.Step.two { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
     (energy X) (Scale.res' G (hintCast q1) q39 ^ 2)) => have q77 := (Tropic.Lin.ofSmall ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
     ({ base := 13, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 1
          (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 0 (fun h => Tropic.Step.one { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
          fun h => energy X) (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 2 (fun h => Scale.res G (hintCast q1))
     (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 3 (fun h => Scale.res' G (hintCast q1) q39 ^ 2) fun h =>
     Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } (energy X) (Scale.res' G (hintCast q1) q39 ^ 2))) }) true (energy X) true (Scale.res' G (hintCast q1) q39 ^ 2) (Tropic.Pack.spot
     (Nat.pow 13 3)) q73 q72 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q78 :); (Tropic.Lin.finish
     ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
     ({ base := 13, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 1
          (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 0 (fun h => Tropic.Step.one { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 })
          fun h => energy X) (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 2 (fun h => Scale.res G (hintCast q1))
     (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } 3 (fun h => Scale.res' G (hintCast q1) q39 ^ 2) fun h =>
     Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } (energy X) (Scale.res' G (hintCast q1) q39 ^ 2))) }) true (energy X) true (Tropic.Pack.spot (Nat.pow 13 1))
     (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q79) 0 (@Tropic.checked _ _ _ 13 rfl rfl) q86 :) :); have q89 := (Tropic.Step.cmp_z
     ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }) p (energy X) (Tropic.Step.one { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }) q7 :);
     have q91 := (fun (q71 : Tropic.Good { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 } false false (Scale.res G (hintCast q1))) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q88) q89 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link _ _ _ 1 rfl) q71) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) _ _ q40 (Classical.byContradiction q70) q91 q92 :);
     have q95 := (Tropic.Mag.times _ _ _ _ q93 2 :); have q96 := (Tropic.Mag.ofUnit _ _ p _ (@Tropic.Mag.ofPow _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) _ _ q73 2 rfl q91) :); have q98 := (Tropic.Mag.weak _ _ _ _ _ _ q80 _ _ q73
     (Classical.byContradiction q88) q89 q97 :); have q99 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q94 _ q95) _ (Tropic.Mag.plus _ _ _ _ q96 _ q98) :);
     have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q80 q7 q11 _ q99 q100 :); (Tropic.Mag.finish _ _ q101 :) :); (Classical.byContradiction q102 :) :); have q104 := (fun (q3 : 0 ≤ q1) (q4 : Grow (Scale.R.val p)
     (hintCast q1) 1 ∧ ZBox X q1) => @And.casesOn _ _ (fun x => Mild p X) q4 q103 :); (@And.casesOn _ _ (fun x => Mild p X) q2 q104 :)
   exact @Exists.casesOn _ _ (fun x => Mild p X) h q105)

end Ray

namespace Curve

/-- Through-p moderate inputs have moderate outputs. -/
def Tame (p : G.R) (f : Curve G) :=
  ∀ ⦃x⦄, x ≼ₐ[p.val] (1:ℝˢ) → f x ≼ₐ[p.val] 1

def Whole (f : Curve G) := ∀ x : ℤˢ, ↑(hfloor (f x)) = f x

variable {f : Curve G}

theorem Tame.flip (t : f.Tame p) : f.flip.Tame p :=
  fun x m => by (set_option backward.isDefEq.respectTransparency false in
                 have q1 := @congrArg _ Prop _ _ (fun _a => Grow (Scale.R.val p) _a 1) (@flip_run G f x)
                 let q3 := -f.run (-x)
                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                 let q7 := Tropic.Step.one q6
                 have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                 let q12 := Tropic.Step.two q6
                 let q13 := Tropic.Step.zero q6
                 let q14 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => -x) (Tropic.fork q6 2 (fun h => x) fun h => q13) }
                 have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 1 (-x) 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 x 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q13 7 rfl rfl) (Tropic.Op.negRow q6 x)
                 have q16 := Tropic.Lin.ofZero _ _ false (-x) _ (Tropic.Lin.rzNeg _ _ _ q15)
                 have q17 := Tropic.Lin.ofGood _ _ false (-x) true _ _ (Tropic.spot_intro q6 q14 3 q13 7 rfl rfl) rfl
                 have q26 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                 have q28 := fun (q10 : ¬Grow (Scale.R.val p) (-x) 1) => have q22 := (fun (q11 : ¬Tropic.Cmp q6 q12 (-x) x) => have q18 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q14 2 x 7 rfl rfl) q11 :);
                   have q19 := (Tropic.Lin.plus q6 q14 false (-x) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q17 (Tropic.Pack.spot (Nat.pow 7 2)) q18 :); have q20 := (Tropic.Lin.plus q6 q14 false (-x) (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 7 3))) (Tropic.Pack.spot (Nat.pow 7 2))) q19 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 _ 7 rfl rfl) _ q20 0 (@Tropic.checked q6 q14 _ 7 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.R.val p)
                   (-x) q7 q10) :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z q6 (Scale.R.val p) (-x) q7 q10) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q6 q14 2 x 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q7 7 rfl rfl) m q23 (Tropic.Mag.rootMark q6 (Scale.R.val p)) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1
                   (-x) 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 x 7 rfl rfl) (Classical.byContradiction q22) (Tropic.Step.cmp_z q6 (Scale.R.val p) (-x) q7 q10) (Tropic.Mag.twoMark q6 (Scale.R.val p)) :);
                   have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 (-x) 7 rfl rfl) q10 q9 _ (Tropic.Mag.plus _ _ _ _ q24 _ q25) q26 :); (Tropic.Mag.finish _ _ q27 :)
                 let q30 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => f.run (-x)) fun h => q13) }
                 have q31 := Tropic.spot_intro q6 q30 2 (f.run (-x)) 7 rfl rfl
                 have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q30 1 q3 7 rfl rfl) _ _ q31 _ _ (Tropic.spot_intro q6 q30 3 q13 7 rfl rfl) (Tropic.Op.negRow q6 (f.run (-x)))
                 have q33 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q32)
                 have q34 := Tropic.Lin.ofGood _ _ false q3 true _ _ (Tropic.spot_intro q6 q30 3 q13 7 rfl rfl) rfl
                 have q42 := Tropic.checked q6 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                 have q44 := fun (q2 : ¬Grow (Scale.R.val p) q3 1) => have q38 := (fun (q29 : ¬Tropic.Cmp q6 q12 q3 (f.run (-x))) => have q35 := (@Tropic.Lin.plus.{0} q6 q30 false q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q34
                   (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q31 q29) :); have q36 := (Tropic.Lin.plus q6 q30 false q3 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                   (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q33 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.spot (Nat.pow 7 2))) q35 :);
                   (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ q36 0 (@Tropic.checked q6 q30 _ 7 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.R.val p) q3 q7 q2) :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
                   (Classical.byContradiction q38) (Tropic.Step.cmp_z q6 (Scale.R.val p) q3 q7 q2) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q6 q30 0 q7 7 rfl rfl) (@t _ (Classical.byContradiction q28)) q39
                   (Tropic.Mag.rootMark q6 (Scale.R.val p)) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 1 q3 7 rfl rfl) _ _ q31 (Classical.byContradiction q38) (Tropic.Step.cmp_z q6 (Scale.R.val p) q3 q7 q2)
                   (Tropic.Mag.twoMark q6 (Scale.R.val p)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q30 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q3 7 rfl rfl) q2 q9 _
                   (Tropic.Mag.plus _ _ _ _ q40 _ q41) q42 :); (Tropic.Mag.finish _ _ q43 :)
                 exact Eq.mpr (id q1) (Classical.byContradiction q44))

private theorem fb (x : ℝˢ) : ↑(hfloor x) ≤ x ∧ x ≤ ↑(hfloor x) + 1 := by
  (suffices q0 : ∀ (x : ℝ), Int.cast ⌊x⌋ ≤ x ∧ x ≤ Int.cast ⌊x⌋ + 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := @instAddHy._proof_1 ℝ Real.instAdd (hintCast (hfloor x)) 1
      have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 x) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor x) _ (fun i => ⌊q2 i⌋) (@Transfer.Prog.models_empty q1) q5 :);
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (hfloor x)) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor x)) _ (fun i => Int.cast ⌊q2 i⌋)
        (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q8 q3 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ q11 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q8 (@Transfer.tr_std q1 ℝ _)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor x) + 1) _
        (fun i => Int.cast ⌊q2 i⌋ + 1) q4 q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q16 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q10 q14) (fun (q15 : ShelfModel.Sample) => q0
        (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :)
      exact Transfer.doneClose _ _ q19); clear x; intro x); exact ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩

set_option maxHeartbeats 4000000 in
private theorem fill {g : ℝˢ → ℝˢ} (l : Legal g) (m : Monotone g)
    {b : ℝˢ} (n : 0 ≤ b) (mb : b ≼ₐ[p.val] 1) (h : ∀ x, |g x| ≤ b) :
    ∃ (f' : Curve G), f'.Gentle p (2*b) ∧ ∀ x : ℤˢ, f' x = g x := by
  let i (x : ℝˢ) : ℝˢ := hfloor x
  let u x := min (g (i x + 1)) (g (i x) + 2*b*(x-i x))
  have lo (x) : g (i x) ≤ u x :=
    le_min (m (by (set_option backward.isDefEq.respectTransparency false in
                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                   let q4 := Tropic.Step.one q3
                   have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => i x) fun h => q4) (Tropic.fork q3 2 (fun h => i x + 1) fun h => Tropic.Op.sub q3 (i x) (i x + 1)) }) 0 (i x) 9 rfl rfl
                   have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => i x) fun h => q4) (Tropic.fork q3 2 (fun h => i x + 1) fun h => Tropic.Op.sub q3 (i x) (i x + 1)) }) 1 q4 9 rfl rfl
                   have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => i x) fun h => q4) (Tropic.fork q3 2 (fun h => i x + 1) fun h => Tropic.Op.sub q3 (i x) (i x + 1)) }) 2 (i x + 1) 9 rfl rfl
                   have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (i x + 1))
                   have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 9 rfl rfl) _ _ q7 _ _ q5 (@Tropic.Op.subRow q3 _ _))
                   have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                   have q14 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => i x) fun h => q4) (Tropic.fork q3 2 (fun h => i x + 1) fun h => Tropic.Op.sub q3 (i x) (i x + 1)) }) 3 (Tropic.Op.sub q3
                     (i x) (i x + 1)) 9 rfl rfl
                   have q18 := fun (q1 : ¬i x ≤ i x + 1) => have q13 := (fun (q11 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (i x) (i x + 1))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q11)) :);
                     have q15 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 (Classical.byContradiction q13) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 9 3)) q15 :);
                     (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => i x) fun h => q4) (Tropic.fork q3 2 (fun h => i x + 1) fun h => Tropic.Op.sub q3 (i x) (i x + 1)) }) true q4 true (Tropic.Pack.spot
                        (Nat.pow 9 1)) (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 9 0)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q16 0 (@Tropic.checked q3 _ _ 9 rfl rfl) (Tropic.Step.pos_one q3) :)
                   exact Classical.byContradiction q18))) (le_add_of_nonneg_right
      (mul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       have q4 := Tropic.Op.castRow ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }) 2
                       have q5 := Tropic.Op.scaleMul ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }) 2 b (2 * b) 1 2 rfl q4
                       have q6 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 })
                         ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } 0 (fun h => 2 * b) fun h => b }) 0 (2 * b) 7 rfl rfl
                       have q7 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 })
                         ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } 0 (fun h => 2 * b) fun h => b }) 1 b 7 rfl rfl
                       have q8 := Tropic.Lin.ofZero _ _ true (2 * b) _ (Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ q5)
                       have q9 := Tropic.Lin.ofGood _ _ true (2 * b) false _ _ q7 n
                       have q10 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) q9 2
                       have q12 := fun (q1 : ¬0 ≤ 2 * b) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q8 _ q10) 0 (@Tropic.checked _ _ _ 7 rfl rfl) q1
                       exact Classical.byContradiction q12)) (sub_nonneg.mpr (fb x).1)))
  have hi (x) : u x ≤ g (i x + 1) := min_le_left ..
  have small (x) : u x ≼ₐ[p.val] 1 := by
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.two q4
     let q7 := Tropic.Step.one q4
     have q9 := fun (q6 : Tropic.Good q4 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
     let q11 := g (i x + 1)
     let q12 := Tropic.Op.sub q4 (u x) q11
     let q13 := |q11|
     let q14 := Tropic.Op.sub q4 q13 b
     let q15 := Tropic.Op.sub q4 q13 (Tropic.Op.neg q4 q11)
     let q16 : (Tropic.Basis q4) := { base := 31, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => b) fun h => u x) (Tropic.fork q4 2 (fun h => q12) fun h => q7)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                        (fun h => Tropic.Op.neg q4 (g (i x))) fun h => g (i x)) (Tropic.fork q4 6 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |g (i x)| (Tropic.Op.neg q4 (g (i x)))))) (Tropic.fork q4 11
       (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => |g (i x)|) fun h => Tropic.Op.sub q4 |g (i x)| b) (Tropic.fork q4 10 (fun h => Tropic.Op.sub q4 q13 q11) fun h => q11)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => q13) fun h => q14)
       (Tropic.fork q4 14 (fun h => Tropic.Op.sub q4 (g (i x)) (u x)) (Tropic.fork q4 15 (fun h => Tropic.Op.neg q4 q11) fun h => q15)))) }
     have q19 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))))) 31 rfl rfl
     have q23 := Tropic.spot_intro q4 q16 4 (Tropic.Op.neg q4 (g (i x))) 31 rfl rfl
     have q24 := Tropic.spot_intro q4 q16 6 (Tropic.Step.zero q4) 31 rfl rfl
     have q25 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro q4 q16 5 (g (i x)) 31 rfl rfl) _ _ q24 (Tropic.Op.negRow q4 (g (i x)))
     have q26 := Tropic.spot_intro q4 q16 9 (Tropic.Op.sub q4 |g (i x)| b) 31 rfl rfl
     have q27 := Tropic.spot_intro q4 q16 8 (|g (i x)|) 31 rfl rfl
     have q28 := Tropic.Lin.radd _ _ _ _ q26 _ _ (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) _ _ q27 (Tropic.Op.subRow q4 (|g (i x)|) b)
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 7 _ 31 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro q4 q16 8 _ 31 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q28
     have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 13 q14 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 12 q13 31 rfl rfl) (Tropic.Op.subRow q4 q13 b)
     have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 10 _ 31 rfl rfl) q11 _ (@Tropic.spot_intro q4 q16 11 q11 31 rfl rfl) q13 _
       (@Tropic.spot_intro q4 q16 12 q13 31 rfl rfl) (@Tropic.Op.subRow q4 q13 q11))) _ q30
     have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.rzPlus q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 14 _ 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 (u x) 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 (g
       (i x)) 31 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.radd q4 q16 q12 _ (Tropic.spot_intro q4 q16 2 q12 31 rfl rfl) q11 _ (@Tropic.spot_intro q4 q16 11 q11 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 (u x) 31 rfl rfl)
       (@Tropic.Op.subRow q4 _ q11)))
     have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q29) _ q32
     have q34 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
     have q35 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q24 (Tropic.Step.of_zero _ _ false q34)
     have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q33) (Tropic.Pack.spot (Nat.pow 31 6)) q35
     have q39 := Tropic.Op.maxY q4 (g (i x)) (Tropic.Op.neg q4 (g (i x)))
     have q40 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q4 q16 7 _ 31 rfl rfl) q39
     have q42 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 |g (i x)| b)) (Tropic.Op.leSub q4 (|g (i x)|) b) (h (i x))
     have q43 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q4 q16 10 _ 31 rfl rfl) (@Tropic.Op.maxX q4 q11 _)
     have q44 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q26 q42) (Tropic.Pack.spot (Nat.pow 31 10)) q43
     have q45 := @Iff.mp _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 q13 b) (h (i x + 1))
     have q46 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q16 13 q14 31 rfl rfl) q45
     have q47 := Tropic.spot_intro q4 q16 14 (Tropic.Op.sub q4 (g (i x)) (u x)) 31 rfl rfl
     have q48 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (g (i x)) (u x))) (Tropic.Op.leSub q4 (g (i x)) (u x)) (lo x)
     have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q47 q48)
     have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 15 _ 31 rfl rfl) q11 _ (@Tropic.spot_intro q4 q16 11 q11 31 rfl rfl) _ _ q24 (@Tropic.Op.negRow q4 q11))) _
       (@Tropic.Lin.radd q4 q16 q15 _ (@Tropic.spot_intro q4 q16 16 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 15 _ 31 rfl rfl) q13 _ (Tropic.spot_intro q4 q16 12 q13 31 rfl rfl) (@Tropic.Op.subRow q4 q13 _))
     have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzPlus q4 q16 _ (@Tropic.Lin.rzNeg q4 q16 _ q30) _ (@Tropic.Lin.radd q4 q16 q12 _ (Tropic.spot_intro q4 q16 2 q12 31 rfl rfl) q11 _
       (@Tropic.spot_intro q4 q16 11 q11 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 (u x) 31 rfl rfl) (@Tropic.Op.subRow q4 _ q11)))
     have q55 := Tropic.Lin.ofGood _ _ false (u x) true _ _ q24 rfl
     have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 15 _ 31 rfl rfl) q11 _ (@Tropic.spot_intro q4 q16 11 q11 31 rfl rfl) _ _ q24 (@Tropic.Op.negRow q4 q11)) _ (@Tropic.Lin.rzNeg q4 q16 _
       (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 10 _ 31 rfl rfl) q11 _ (@Tropic.spot_intro q4 q16 11 q11 31 rfl rfl) q13 _ (Tropic.spot_intro q4 q16 12 q13 31 rfl rfl) (@Tropic.Op.subRow q4 q13 q11)))
     have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q15 _ (Tropic.spot_intro q4 q16 16 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 15 _ 31 rfl rfl) q13 _
       (Tropic.spot_intro q4 q16 12 q13 31 rfl rfl) (@Tropic.Op.subRow q4 q13 _))) _ (@Tropic.Lin.rzTimes q4 q16 _ q30 2)
     have q63 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q61 _ q62)
     have q64 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ q24 (Tropic.Step.of_zero _ _ false q34)
     have q65 := Tropic.Lin.plus _ _ _ _ _ q63 (Tropic.Pack.spot (Nat.pow 31 6)) q64
     have q68 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q16 13 q14 31 rfl rfl) q45
     have q69 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q68 2
     have q70 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q4 q16 10 _ 31 rfl rfl) (@Tropic.Op.maxX q4 q11 _)
     have q71 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q70 _ q69
     have q88 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q4 q16 16 q15 31 rfl rfl) (@Tropic.Op.maxY q4 q11 _)
     have q89 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q4 q16 10 _ 31 rfl rfl) (@Tropic.Op.maxX q4 q11 _)
     have q90 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q89 (Tropic.Pack.spot (Nat.pow 31 16)) q88
     have q91 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q24 (Tropic.Step.of_zero _ _ false q34)
     have q92 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ q14 _ (Tropic.Lin.rzPlus _ _ _ q61 _ q62)) (Tropic.Pack.spot (Nat.pow 31 6)) q91
     have q109 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 (u x) q11) (hi x)
     have q118 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
     have q120 := fun (q1 : ¬Grow (Scale.R.val p) (u x) 1) => have q21 := (fun (q2 : Tropic.Cmp q4 q5 (u x) b) => have q10 := (Tropic.Step.cmp_link _ _ _ _ q2 (Tropic.Step.cmp_z q4 (Scale.R.val p) (u x) q7 q1) :);
       have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q7 31 rfl rfl) mb q10 (Tropic.Mag.rootMark q4 (Scale.R.val p)) :); have q18 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q16 1 (u x) 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) q2 (Tropic.Step.cmp_z q4 (Scale.R.val p) (u x) q7 q1) (Tropic.Mag.twoMark q4 (Scale.R.val p)) :);
       have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q7 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 (u x) 31 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q17 _ q18) q19 :); (Tropic.Mag.finish _ _ q20 :) :);
       have q56 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) q21 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q55 (Tropic.Pack.spot
       (Nat.pow 31 0)) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false (u x) _ q54) _ q57 :); have q82 := (fun (q59 : Tropic.Cmp q4 q5 (u x) q15) => have q76 := (fun (q73 : Tropic.Good q4 true true q15) =>
       have q74 := (Tropic.Step.sign_zero _ q15 (@Tropic.Op.maxY q4 q11 _) q73 :); (Tropic.Step.cmp_link _ _ _ _ q59 (Tropic.Step.cmp_z q4 (Scale.R.val p) (u x) q7 q1) q74 :) :); have q78 := (fun (q60 : ¬Tropic.Promo q4 true q15 b) =>
       have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) q60 :); have q67 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q66 2 :);
       have q72 := (Tropic.Lin.plus _ _ _ _ _ q65 _ (Tropic.Lin.plus _ _ _ _ _ q67 _ q71) :); (Tropic.Lin.finish q4 q16 true q15 true (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro q4 q16 16 q15 31 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) 2))) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 0))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) 2)))) q72 0 (@Tropic.checked q4 q16 _ 31 rfl rfl) q76 :) :);
       have q79 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q78) :); have q80 := (Tropic.Step.cmp_link _ _ _ _ q59 (Tropic.Step.cmp_z q4 (Scale.R.val p) (u x) q7 q1) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 (u x) 31 rfl rfl) q21 (Tropic.Step.cmp_link _ q5 _ _ q79 q80) _ (@Tropic.Mag.plus q4 q16 q5 _ (@Tropic.Mag.weak q4 q16 q5 q5 _ _ (Tropic.spot_intro q4 q16 1
       (u x) 31 rfl rfl) q15 _ (Tropic.spot_intro q4 q16 16 q15 31 rfl rfl) q59 (Tropic.Step.cmp_z q4 (Scale.R.val p) (u x) q7 q1) (@Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q16 q5 q5 q15 _
       (Tropic.spot_intro q4 q16 16 q15 31 rfl rfl) b _ (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) q79 q80 (@Tropic.Mag.rootMark q4 q5))) (@Tropic.checked q4 q16 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :) :);
       have q83 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q16 16 q15 31 rfl rfl) q82 :); have q102 := (fun (q84 : Tropic.Cmp q4 q5 (u x) q14) => have q96 := (fun (q94 : Tropic.Good q4 true false q14) =>
       Tropic.Step.cmp_link _ _ _ _ q84 (Tropic.Step.cmp_z q4 (Scale.R.val p) (u x) q7 q1) (Tropic.Step.sign_zero _ _ q94 q45) :); have q98 := (fun (q85 : ¬Tropic.Promo q4 true q14 b) => have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) q85 :); have q87 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q86 2 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ q92 _
       (Tropic.Lin.plus _ _ _ _ _ q87 _ q90) :); (Tropic.Lin.finish q4 q16 true q14 false (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q4 q16 13 q14 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 0)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) 2))) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) 2) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 16))))) q93 1 (@Tropic.checked q4 q16 _ 31 rfl rfl) q96 :) :); have q99 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q98) :);
       have q100 := (Tropic.Step.cmp_link _ _ _ _ q84 (Tropic.Step.cmp_z q4 (Scale.R.val p) (u x) q7 q1) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1
       (u x) 31 rfl rfl) q21 (Tropic.Step.cmp_link _ q5 _ _ q99 q100) _ (@Tropic.Mag.plus q4 q16 q5 _ (@Tropic.Mag.weak q4 q16 q5 q5 _ _ (Tropic.spot_intro q4 q16 1 (u x) 31 rfl rfl) q14 _ (Tropic.spot_intro q4 q16 13 q14 31 rfl rfl) q84
       (Tropic.Step.cmp_z q4 (Scale.R.val p) (u x) q7 q1) (@Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q16 q5 q5 q14 _ (Tropic.spot_intro q4 q16 13 q14 31 rfl rfl) b _ (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) q99 q100
       (@Tropic.Mag.rootMark q4 q5))) (@Tropic.checked q4 q16 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :) :); have q103 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q16 13 q14 31 rfl rfl) q102 :);
       have q108 := (fun (q52 : ¬Tropic.Cmp q4 q5 (u x) q12) => have q104 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q16 2 q12 31 rfl rfl) q52 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 31 13)) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) q83 _ q105 :); (Tropic.Lin.finish q4 q16 false (u x) true
       (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q4 q16 1 (u x) 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 2)))))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q106) 0 (@Tropic.checked q4 q16 _ 31 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.R.val p) (u x) q7 q1) :) :); have q111 := (fun (q51 : Tropic.Good q4 true false q12) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) (Tropic.Step.cmp_z q4 (Scale.R.val p) (u x) q7 q1) (Tropic.Step.sign_zero _ _ q51 q109) :); have q113 := (fun (q22 : ¬Tropic.Promo q4 true q12 b) =>
       have q37 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) q22 :); have q38 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q37 2 :);
       have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 7)) q40 _ q38 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q36 _ q41) _ (Tropic.Lin.plus _ _ _ _ _ q44 _ q49) :);
       (Tropic.Lin.finish q4 q16 true q12 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q4 q16 2 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
       (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))))) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 0))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))) q50 0 (@Tropic.checked q4 q16 _ 31 rfl rfl) q111 :) :); have q114 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q113) :);
       have q115 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) (Tropic.Step.cmp_z q4 (Scale.R.val p) (u x) q7 q1) :); have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 (u x) 31 rfl rfl) _ _
       (Tropic.spot_intro q4 q16 2 q12 31 rfl rfl) (Classical.byContradiction q108) (Tropic.Step.cmp_z q4 (Scale.R.val p) (u x) q7 q1) (Tropic.Mag.rootMark q4 q5) :); have q117 := (Tropic.Mag.weak _ _ _ q5 _ _
       (Tropic.spot_intro q4 q16 2 q12 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) q114 q115 (Tropic.Mag.rootMark q4 q5) :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 b 31 rfl rfl) _ _
       (Tropic.spot_intro q4 q16 1 (u x) 31 rfl rfl) q21 (Tropic.Step.cmp_link _ q5 _ _ q114 q115) _ (Tropic.Mag.plus _ _ _ _ q116 _ q117) q118 :); (Tropic.Mag.finish _ _ q119 :)
     exact Classical.byContradiction q120)
  have both {x y} (k : x ≤ y) : u x ≤ u y ∧ u y - u x ≤ 2*b*(y-x) := by
    have cases : i y = i x ∨ i x + 1 ≤ i y := by unfold i; (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 : (Hy ℝ) := hintCast (hfloor y)
                                                            let q3 : (Hy ℝ) := hintCast (hfloor x)
                                                            let q4 := q3 + 1
                                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                            let q7 := q2 + 1
                                                            let q8 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) y 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                            have q9 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            let q10 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) x 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                                            have q11 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q10
                                                            have q12 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q9 q11
                                                            have q13 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 x y) (Tropic.X.NF.atom q6 x) (Tropic.X.NF.atom q6 y) q12
                                                            have q14 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 x y)) (Tropic.Op.leSub q6 x y) k
                                                            let q15 := Tropic.Op.sub q6 q7 y
                                                            have q16 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) x 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
                                                              (⟨0, 1, 0⟩) rfl
                                                            have q17 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                                            have q18 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q16 q9 q17
                                                            have q19 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q13 q14) q18
                                                            have q20 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) x 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
                                                              (⟨1, 0, 0⟩) rfl
                                                            let q21 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                            let q22 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q21
                                                            have q23 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q22
                                                            have q24 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q20 q23
                                                            have q25 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 x) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 x) q24
                                                            have q26 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 x)) (Tropic.Op.leSub q6 q3 x) (@And.left _ _ (@Cash.NSARules.hyper_floor x))
                                                            have q27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q28 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q20 q27 q17
                                                            have q29 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q25 q26) q28
                                                            let q30 := Tropic.Op.sub q6 q2 q3
                                                            let q31 := Tropic.Step.one q6
                                                            have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                            let q34 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q33
                                                            have q35 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q34
                                                            have q36 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q32 q35
                                                            have q37 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q3) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q3) q36
                                                            let q38 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q21
                                                            let q39 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                            have q40 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q38 q39
                                                            let q41 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q39 q38
                                                            have q42 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q41 q34
                                                            have q43 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q40 q42
                                                            have q44 := Tropic.X.NF.add _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.add q6 q30 q31)) q37 (Tropic.X.NF.one q6) q43
                                                            have q45 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.hInt (hfloor y)) (XRTrop.hInt (hfloor x)) (Tropic.Op.subRow q6 q2 q3)
                                                            let q48 := Tropic.Op.sub q6 q4 q2
                                                            let q49 := Tropic.Op.sub q6 q48 q31
                                                            have q50 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q22 q39
                                                            have q51 := Tropic.X.NF.add _ q3 q31 q4 _ _ _ (@Eq.refl (Hy ℝ) q4) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.one q6) q50
                                                            have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            let q53 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q39 q22
                                                            have q54 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q53
                                                            have q55 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q52 q54
                                                            have q56 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q4 q2) q51 (Tropic.X.NF.atom q6 q2) q55
                                                            let q57 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q33
                                                            have q58 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q53 q57
                                                            have q59 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q50 q58
                                                            have q60 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q48 q31) q56 (Tropic.X.NF.one q6) q59
                                                            have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q27 q52 q17
                                                            have q68 := Tropic.X.G.add _ _ _ q31 _ (XRTrop.hInt (hfloor x)) (Tropic.X.G.one q6 XRTrop.discrete) (@Eq.refl (Hy ℝ) q4)
                                                            have q69 := Tropic.X.G.sub _ _ _ _ _ q68 (XRTrop.hInt (hfloor y)) (Tropic.Op.subRow q6 q4 q2)
                                                            have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q75 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q32 q74 q17
                                                            have q80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q81 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q80 q32 q17
                                                            let q82 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                            have q83 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q41 q34 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q82 q22) q57 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                                              (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q81 q74 q17
                                                            have q85 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q10 q82
                                                            let q86 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q82 q10
                                                            have q87 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q86
                                                            have q88 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q85 q32 q87
                                                            have q89 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q86 q57
                                                            have q90 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q88 q89
                                                            have q91 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q82
                                                            have q92 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q20 q91
                                                            let q93 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q8
                                                            have q94 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q93 q57
                                                            let q95 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q57 q93
                                                            have q96 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q82 q95
                                                            have q97 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q92 q94 q96
                                                            have q99 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q34 q39
                                                            have q100 := Tropic.X.NF.add _ q2 q31 q7 _ _ _ (@Eq.refl (Hy ℝ) q7) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.one q6) q99
                                                            have q101 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q34
                                                            have q102 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q34 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q8) q93 (@Cash.Proof.z (Hy ℝ)
                                                              (Tropic.X.NF.setup q6)) q34 q9 q101
                                                            have q103 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q39 q34
                                                            let q104 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q34 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q8)
                                                            have q105 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q39 q104 q93 q34 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q39 q34) q102 q103
                                                            have q106 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 y) q100 (Tropic.X.NF.atom q6 y) q105
                                                            have q107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q108 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q109 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q52 q108 q17
                                                            have q110 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q82 q95 q39 q104 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                                              (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q107 q109 q17
                                                            have q114 := fun (q1 : ¬(q2 = q3 ∨ q4 ≤ q2)) => have q64 := (fun (q47 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q30 q49) => have q62 := (Tropic.X.D.negate q6 false q30
                                                              (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q22 q57) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q38 q34) (Tropic.X.D.small _ false _ true _ _ q60 q47) q61 :);
                                                              have q63 := (@Iff.mpr _ (Tropic.Good q6 false false q30) (Tropic.Op.eqSub q6 q2 q3) (Tropic.X.D.donePos _ _ _ _ q62 q37) :); (q1 (@Or.inl _ (q4 ≤ q2) q63) :) :); have q67 := (fun
                                                              (q65 : Tropic.Good q6 false false q30) => q1 (@Or.inl _ _ (@Iff.mpr _ _ (Tropic.Op.eqSub q6 q2 q3) q65)) :); have q72 := (fun (q70 : Tropic.Good q6 true true q48) => q1
                                                              (@Or.inr _ _ (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q4 q2) q70)) :); have q73 := (Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q69 rfl) q72 :); have q78 := (fun
                                                              (q46 : Tropic.Good q6 true false q30) => have q76 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ _ q49 _ _ _ q37 q46) q60 q75 :); (Tropic.Step.cmp_link _ _ _ _
                                                              (Classical.byContradiction q64) q67 (Tropic.Step.sign_zero _ q49 q73 q76) :) :); have q79 := (Tropic.X.Gap.neg _ _ (Tropic.X.G.gap _ _ _ q45 rfl) q78 :);
                                                              have q84 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ true q15 true _ _ q44 q79) q83 :); have q98 := (Tropic.X.D.plus _ _ _ _ _ _ q19
                                                              (Tropic.X.D.plus _ _ _ _ _ _ q29 q84 q90) q97 :); have q111 := (Tropic.X.D.doneNeg q6 true q15 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q82 q95) (@Cash.Proof.node (Hy ℝ)
                                                              (Tropic.X.NF.setup q6) q39 q104) q98 q106 q110 :); have q112 := (@Iff.mpr _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 q7 y) q111 :);
                                                              (Iff.mp (Tropic.Op.ltNot q6 y q7) (@And.right _ _ (@Cash.NSARules.hyper_floor y)) q112 :)
                                                            exact Classical.byContradiction q114)
    rcases cases with e|e
    · unfold u
      rw [e]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := fixed ℝ
       let q3 := g (i x + 1)
       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q5 := 2 * b
       let q6 := q5 * (x - i x)
       let q7 := g (i x) + q6
       let q8 := min q3 q7
       let q9 := q5 * (y - i x)
       let q10 := g (i x) + q9
       let q11 := min q3 q10
       let q12 := q11 - q8
       let q13 := q5 * (y - x)
       have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q15 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
       let q17 := Tropic.Op.sub q15 q8 q11
       have q18 := Tropic.Op.scaleMul q15 2 b q5 1 2 rfl (Tropic.Op.castRow q15 2)
       have q19 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15)))
       have q20 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q19 rfl
       let q21 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15)))
       have q22 := Tropic.X.NF.scale q15 b q5 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b 1 (@Cash.Proof.eps (NSA.Obj.El q2)
         (Tropic.X.NF.setup q15)))) q21 0 2 1 0 rfl q18 (Tropic.X.NF.atom q15 b) q20
       let q23 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) x 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
       have q24 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q23
       have q25 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) b _ _ _ 1 q24
       have q26 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q25 rfl
       let q27 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (i x) 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
       have q28 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q27
       have q29 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) b _ _ _ 1 q28
       have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q29 rfl
       let q31 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b 1 q23
       let q32 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b 1 q27
       let q33 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q32
       have q34 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q31) q33
       have q35 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q26 q30 q34
       have q36 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q37 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q23
       have q38 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q37
       have q39 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q36 q38
       have q40 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 x (i x)) (Tropic.X.NF.atom q15 x) (Tropic.X.NF.atom q15 (i x)) q39
       let q41 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q31) q33
       have q42 := Tropic.X.NF.mul q15 q5 (x - i x) q6 q21 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q37 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q27)) q41 (@Eq.refl
         (NSA.Obj.El q2) q6) q22 q40 q35
       let q43 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (g (i x)) 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
       let q44 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q43
       have q45 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q44 q41
       have q46 := Tropic.X.NF.add q15 (g (i x)) q6 q7 q44 q41 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q44 q41) rfl (Tropic.X.NF.atom q15 (g (i x))) q42 q45
       have q47 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q44
       let q48 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q8 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
       have q49 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q50 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q49 q47
       have q51 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q50 q45
       have q52 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q7 q8) q46 (Tropic.X.NF.atom q15 q8) q51
       have q53 := Tropic.X.D.good _ true q17 false _ _ q52 (Tropic.Op.minY q15 q3 q7)
       let q54 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) y 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
       have q55 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q54
       have q56 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) b _ _ _ 1 q55
       have q57 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q56 rfl
       let q58 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b 1 q54
       let q59 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q58
       have q60 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q59 q33
       have q61 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q57 q30 q60
       let q62 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q54
       have q63 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q62
       have q64 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q36 q63
       have q65 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 y (i x)) (Tropic.X.NF.atom q15 y) (Tropic.X.NF.atom q15 (i x)) q64
       let q66 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q33 q59
       have q67 := Tropic.X.NF.mul q15 q5 (y - i x) q9 q21 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q62 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q27)) q66 (@Eq.refl
         (NSA.Obj.El q2) q9) q22 q65 q61
       have q68 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q44 q66
       have q69 := Tropic.X.NF.add q15 (g (i x)) q9 q10 q44 q66 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q44 q66) rfl (Tropic.X.NF.atom q15 (g (i x))) q67 q68
       have q70 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q66
       let q71 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q11 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
       have q72 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q73 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q72 q70
       have q74 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q73 q68
       have q75 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q10 q11) q69 (Tropic.X.NF.atom q15 q11) q74
       let q77 := Tropic.Step.two q15
       let q78 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
       let q79 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q78
       have q80 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q79
       have q81 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q49 q80
       have q82 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q3 q8) (Tropic.X.NF.atom q15 q3) (Tropic.X.NF.atom q15 q8) q81
       have q83 := Tropic.X.D.good _ true q17 false _ _ q82 (Tropic.Op.minX q15 q3 q7)
       have q84 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q72 q80
       have q85 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q3 q11) (Tropic.X.NF.atom q15 q3) (Tropic.X.NF.atom q15 q11) q84
       have q86 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q87 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
       have q88 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q72 q86 q87
       let q90 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q71
       have q91 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q90
       have q92 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q86 q91
       let q93 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q48
       have q94 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q93 q90
       have q95 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q92 q94
       let q96 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q48
       have q97 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q96
       have q98 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q72 q97
       have q99 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q8 q11) (Tropic.X.NF.atom q15 q8) (Tropic.X.NF.atom q15 q11) q98
       have q100 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q101 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q71
       have q102 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q93 q90 q96 q101 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
         (Tropic.X.NF.setup q15)) q49 q100 q87
       have q109 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q110 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q32 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q111 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q58 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q112 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q110 q111 q87
       have q113 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q72 q112 q87
       have q114 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q109 q113 q87
       have q116 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q117 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q116 q63
       have q118 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 y x) (Tropic.X.NF.atom q15 y) (Tropic.X.NF.atom q15 x) q117
       have q119 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q25 rfl
       let q120 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q31
       have q121 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q59 q120
       have q122 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q57 q119 q121
       let q123 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q120 q59
       have q124 := Tropic.X.NF.mul q15 q5 (y - x) q13 q21 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q62 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q23)) q123 (@Eq.refl
         (NSA.Obj.El q2) q13) q22 q118 q122
       have q125 := Tropic.X.D.good q15 true q5 false b (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b 1 (@Cash.Proof.eps (NSA.Obj.El q2)
         (Tropic.X.NF.setup q15)))) (Tropic.X.NF.atom q15 b) n
       have q126 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q125 q20) q22
       have q127 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q128 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q37
       have q129 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q127 q128
       have q130 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 x y) (Tropic.X.NF.atom q15 x) (Tropic.X.NF.atom q15 y) q129
       have q131 := @Iff.mp _ (Tropic.Good q15 true true (Tropic.Op.sub q15 x y)) (Tropic.Op.leSub q15 x y) k
       have q132 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q133 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q127 q132 q87
       have q134 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ (y - x) _ _ _ q130 q131) q133
       have q135 := Tropic.Step.prod_sign q15 q5 (y - x) q13 rfl false false q126 (Tropic.X.D.donePos _ _ _ _ q134 q118)
       have q136 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q58 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       let q137 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q32
       have q138 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q137 q120
       let q139 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q120 q137
       have q140 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q139
       have q141 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q138 q136 q140
       have q142 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q90 q139
       have q143 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q141 q142
       let q144 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q43
       let q145 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q90 q139
       have q146 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q144 q145
       have q147 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q143 q146
       have q149 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q93
       have q150 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q93 q44 q144 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q93 q109 q149
       have q151 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q31 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q152 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q151 q110 q87
       have q153 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q152 q91
       let q154 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q93 q44
       let q155 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q93 q90
       have q156 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q154 q41 q144 q145 q93 q90 q155 q150 q153 q94
       have q158 := fun (q16 : ¬Tropic.Good q15 true true q17) => have q104 := (fun (q76 : ¬Tropic.Cmp q15 q77 q17 (Tropic.Op.sub q15 q3 q11)) => have q89 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q85 q76) q88 :);
         have q103 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q83 q89 q95) q99 q102 :); (q16 q103 :) :); have q106 := (fun (q105 : Tropic.Good q15 false false q17) => q16 (Tropic.Step.of_zero _ _ true q105) :);
         have q107 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q106 :); have q108 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q15 q3 q10 q107) :); have q115 := (Tropic.X.D.negate _ _ _ _ _
         (Tropic.X.D.good _ _ q17 _ _ _ q75 q108) q114 :); have q148 := (Tropic.X.D.plus _ _ _ _ _ _ q115 (Tropic.X.D.good _ _ q17 false _ q123 q124 q135) q147 :); have q157 := (Tropic.X.D.doneNeg _ _ _ _ _
         (Tropic.X.D.plus _ _ _ _ _ _ q53 q148 q156) q99 q102 :); (q16 q157 :)
       have q159 := @Iff.mpr _ (Tropic.Good q15 true true q17) (Tropic.Op.leSub q15 q8 q11) (Classical.byContradiction q158)
       let q161 := Tropic.Op.sub q15 q12 q13
       have q162 := Tropic.X.D.good _ true q161 false _ _ q85 (Tropic.Op.minX q15 q3 q10)
       have q163 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q79 q59
       let q164 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q79 q59
       have q165 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q120 q164
       have q166 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q163 q165
       have q167 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q101 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q120 q164)
       have q168 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q166 q167
       have q169 := Tropic.X.D.plus _ _ _ _ _ _ q162 (Tropic.X.D.good _ _ q161 false _ q123 q124 q135) q168
       have q170 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q101 q123
       have q171 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q120 q59
       have q172 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q173 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q59
       have q174 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q79 q59 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q78) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q59 q172 q173
       have q175 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q174 q171
       have q176 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q175 q170
       let q177 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q101 q123
       have q178 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q96 q177
       have q179 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q176 q178
       have q180 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q49 q86 q87
       have q182 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q90
       have q183 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q93 q90 q96 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q90 q49 q182
       have q184 := Tropic.X.NF.sub q15 q11 q8 q12 q90 q96 q155 (Tropic.Op.subRow q15 q11 q8) (Tropic.X.NF.atom q15 q11) (Tropic.X.NF.atom q15 q8) q183
       have q185 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q151 q136 q87
       have q186 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q185 q91
       have q187 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q186 q94
       have q188 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q12 q13) q184 q124 q187
       have q189 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q190 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q31 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q191 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q190 q111 q87
       have q192 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q72 q191 q87
       have q193 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q189 q192 q87
       have q202 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q49 q109 q87
       let q203 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q96 q144
       have q204 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q154 q41 q203 q139 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
         (Tropic.X.NF.setup q15)) q202 q152 q87
       have q206 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q207 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q206 q97
       have q208 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q32 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q209 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q120
       have q210 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q120 q137 q33 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q120 q208 q209
       have q211 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q33 q59 q139 q120 q123 q210 q171
       have q212 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q101 q66 q139 q123 q177 q211 q170
       have q213 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q203 q139 q44 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q101 q66) q96 q177 (@Cash.Proof.node (NSA.Obj.El q2)
         (Tropic.X.NF.setup q15) q96 q177) q207 q212 q178
       have q216 := fun (q1 : ¬(q8 ≤ q11 ∧ q12 ≤ q13)) => have q196 := (fun (q160 : ¬Tropic.Cmp q15 q77 q161 (Tropic.Op.sub q15 q3 q8)) => have q181 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q82 q160) q180 :);
         have q194 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q181 q169 q179) q188 q193 :); have q195 := (@Iff.mpr _ (Tropic.Good q15 true true q161) (Tropic.Op.leSub q15 q12 q13) q194 :); (q1 (And.intro q159 q195) :) :);
         have q199 := (fun (q197 : Tropic.Good q15 false false q161) => have q198 := (@Iff.mpr _ (Tropic.Good q15 true true q161) (Tropic.Op.leSub q15 q12 q13) (Tropic.Step.of_zero _ _ true q197) :); (q1 (And.intro q159 q198) :) :);
         have q200 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q196) q199 :); have q201 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q15 q3 q7 q200) :); have q205 := (Tropic.X.D.negate _ _ _ _ _
         (Tropic.X.D.good _ _ q161 _ _ _ q52 q201) q204 :); have q214 := (Tropic.X.D.plus _ _ _ _ _ _ q205 (@Tropic.X.D.good q15 _ q161 _ _ _ q75 (@Tropic.Op.minY q15 q3 q10)) q213 :); have q215 := (@Iff.mpr _
         (Tropic.Good q15 true true q161) (Tropic.Op.leSub q15 q12 q13) (Tropic.X.D.doneNeg _ _ _ _ _ q214 q188 q193) :); (q1 (And.intro q159 q215) :)
       exact Classical.byContradiction q216)
    refine ⟨(hi x).trans ((m e).trans (lo y)), ?_⟩
    rcases e.eq_or_lt with e|e
    · unfold u
      rw [← e]
      have ex : x ≤ i x+1 := (fb x).2
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := fixed ℝ
       let q3 := i x + 1
       let q4 := g q3
       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q6 := 2 * b
       let q7 := q6 * (y - q3)
       let q8 := q4 + q7
       let q9 := min (g (q3 + 1)) q8
       let q10 := q6 * (x - i x)
       let q11 := g (i x) + q10
       let q12 := min q4 q11
       let q13 := q9 - q12
       let q14 := q6 * (y - x)
       have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q16 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q15 }
       have q17 := Tropic.Op.scaleMul q16 2 b q6 1 2 rfl (Tropic.Op.castRow q16 2)
       let q18 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) b 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
       have q19 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q18
       have q20 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q19 rfl
       let q21 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q18
       let q22 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) q18
       have q23 := Tropic.X.NF.scale q16 b q6 q21 q22 0 2 1 0 rfl q17 (Tropic.X.NF.atom q16 b) q20
       let q24 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (i x) 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
       have q25 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q24) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.eps
         (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))
       have q26 := Tropic.X.NF.add _ (i x) (Tropic.Step.one q16) q3 _ _ _ rfl (Tropic.X.NF.atom q16 (i x)) (Tropic.X.NF.one q16) q25
       have q27 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q28 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q29 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) y 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
       let q30 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q29
       have q31 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q30
       have q32 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q28 q31
       have q33 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q30
       have q34 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q27 q32 q33
       have q35 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 y q3) (Tropic.X.NF.atom q16 y) q26 q34
       have q36 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q18
       have q37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q36 rfl
       have q38 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q29
       have q39 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) b _ _ _ 1 q38
       have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q39 rfl
       have q41 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q24
       have q42 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) b _ _ _ 1 q41
       have q43 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q42 rfl
       let q44 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) b 1 q29
       let q45 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) q44
       let q46 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) b 1 q24
       let q47 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 2, 0⟩) q46
       have q48 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q45 q47
       have q49 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q40 q43 q48
       let q50 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 2, 0⟩) q18
       let q51 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q45 q47
       have q52 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q50 q51
       have q53 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q37 q49 q52
       let q54 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q50 q51
       have q55 := Tropic.X.NF.mul q16 q6 (y - q3) q7 q22 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
         (Tropic.X.NF.setup q16))) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q30 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q24))) q54 rfl q23 q35 q53
       let q56 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q4 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
       let q57 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q56
       have q58 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q57 q50
       let q59 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q50 q57
       have q60 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q59 q51
       have q61 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q58 q60
       have q62 := Tropic.X.NF.add q16 q4 q7 q8 q57 q54 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q59 q51) (@Eq.refl (NSA.Obj.El q2) q8) (Tropic.X.NF.atom q16 q4) q55 q61
       have q63 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q50 q57
       have q64 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q57
       let q65 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q9 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
       have q66 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q67 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q66 q64
       have q68 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q67 q63
       have q69 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q68 q60
       have q70 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q8 q9) q62 (Tropic.X.NF.atom q16 q9) q69
       let q71 := Tropic.Op.sub q16 q13 q14
       have q72 := Tropic.X.D.good _ true q71 false _ _ q70 (Tropic.Op.minY q16 (g (q3 + 1)) q8)
       let q74 := Tropic.Op.sub q16 q4 q12
       let q79 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) x 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
       have q80 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q79
       have q81 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) b _ _ _ 1 q80
       have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q81 rfl
       let q83 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) b 1 q79
       let q84 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) q83
       have q85 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q84 q47
       have q86 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q82 q43 q85
       let q87 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q79
       have q88 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q87
       have q89 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q28 q88
       have q90 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 x (i x)) (Tropic.X.NF.atom q16 x) (Tropic.X.NF.atom q16 (i x)) q89
       let q91 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q84 q47
       have q92 := Tropic.X.NF.mul q16 q6 (x - i x) q10 q22 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q87 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q24)) q91 (@Eq.refl
         (NSA.Obj.El q2) q10) q23 q90 q86
       let q93 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (g (i x)) 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))
       have q94 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q93 q47
       let q95 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q47 q93
       have q96 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q84 q95
       have q97 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q94 q96
       have q98 := Tropic.X.NF.add q16 (g (i x)) q10 q11 q93 q91 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q84 q95) (@Eq.refl (NSA.Obj.El q2) q11) (Tropic.X.NF.atom q16 (g (i x))) q92 q97
       have q99 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q84
       let q100 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q12 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
       have q101 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q102 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q101 q99
       have q103 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q102 q96
       have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q11 q12) q98 (Tropic.X.NF.atom q16 q12) q103
       have q106 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
       have q107 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q83 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q108 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q107 q101 q106
       have q109 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q46 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q110 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (g (i x)) 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q111 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q109 q110 q106
       have q112 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q108 q111 q106
       let q114 := Tropic.Op.neg q16 (g (i x))
       have q115 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (g (i x)) 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q116 := Tropic.X.NF.sub _ (Tropic.Step.zero q16) _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) _ _ (Tropic.Op.negRow q16 (g (i x))) rfl (Tropic.X.NF.atom q16 (g (i x))) q115
       let q117 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|g (i x)|) 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
       let q118 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q117
       have q119 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q118
       have q120 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q110 q119
       have q121 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 (|g (i x)|) q114) (Tropic.X.NF.atom q16 (|g (i x)|)) q116 q120
       have q122 := Tropic.X.D.good _ true q71 false _ _ q121 (Tropic.Op.maxY q16 (g (i x)) q114)
       let q123 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) q46
       have q124 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q123
       have q125 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q115 q124
       let q126 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 2, 0⟩) q83
       let q127 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q100
       let q128 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q126 q127
       have q129 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q128 q123
       have q130 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q125 q129
       let q131 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q128 q123
       have q132 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q118 q131
       have q133 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q130 q132
       let q134 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q65
       have q135 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q134 q118
       let q136 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q118 q134
       have q137 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q136 q57
       have q138 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q135 q137
       let q139 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q136 q57
       have q140 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q50 q139
       have q141 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q138 q140
       have q142 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q45
       have q143 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q45 q47 q123 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q45 q109 q142
       have q144 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q128 q45
       let q145 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q128 q45
       have q146 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q128 q123 q51 q45 q145 q143 q144
       let q147 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q50 q139
       have q148 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q147 q145
       have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q141 q146 q148
       have q151 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 |g (i x)| b)) (Tropic.Op.leSub q16 (|g (i x)|) b) (h (i x))
       have q152 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q153 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q118
       have q154 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q152 q153
       have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 (|g (i x)|) b) (Tropic.X.NF.atom q16 (|g (i x)|)) (Tropic.X.NF.atom q16 b) q154
       have q156 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q157 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q152 q156 q106
       have q158 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q71 _ _ _ q155 q151) q157
       let q159 := |q4|
       have q160 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q161 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q159 1 (@Cash.Proof.eps
         (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))
       have q162 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q160 q161
       have q163 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q159 q4) (Tropic.X.NF.atom q16 q159) (Tropic.X.NF.atom q16 q4) q162
       have q164 := Tropic.X.D.good _ true q71 false _ _ q163 (Tropic.Op.maxX q16 q4 (Tropic.Op.neg q16 q4))
       have q165 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 q159 b)) (Tropic.Op.leSub q16 q159 b) (h q3)
       have q166 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q152 q161
       have q167 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q159 b) (Tropic.X.NF.atom q16 q159) (Tropic.X.NF.atom q16 b) q166
       have q168 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q159 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q169 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q152 q168 q106
       have q170 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q71 _ _ _ q167 q165) q169
       let q171 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q56
       have q172 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q171 q21
       have q173 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q21 q171)
       have q174 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q172 q168 q173
       have q175 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q18 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       let q176 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q117
       have q177 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q176 q171
       let q178 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q176 q171
       have q179 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q22 q178
       have q180 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q175 q177 q179
       have q181 := Tropic.X.D.plus _ _ _ _ _ _ q158 (Tropic.X.D.plus _ _ _ _ _ _ q164 q170 q174) q180
       have q182 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q18 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q183 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q134
       have q184 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q118 q134 q176 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q134 q156 q183
       have q185 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q186 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q134
       have q187 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q136 q57 q176 q171 q134 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q134 q184 q185 q186
       have q188 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q50 q139 q22 q178 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q134 q134 q182 q187 q183
       have q189 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q134 q145
       have q190 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q147 q145 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q22 q178) q134 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q134 q145) q188 q189
       have q191 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q192 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q191 q33
       have q193 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 y x) (Tropic.X.NF.atom q16 y) (Tropic.X.NF.atom q16 x) q192
       have q194 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q81 rfl
       have q195 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q126 q45
       let q196 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q126 q45
       have q197 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q79) q30 q22 q126 q45 q196 q194 q40 q195
       have q198 := Tropic.X.NF.mul q16 q6 (y - x) q14 q22 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q79) q30) q196 (@Eq.refl
         (NSA.Obj.El q2) q14) q23 q193 q197
       have q199 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q44 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       let q200 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q100
       have q201 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q200
       have q202 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q107 q201
       have q203 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q200
       have q204 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q202 q199 q203
       let q205 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q65
       have q206 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q205 q200
       have q207 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q204 q206
       have q208 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q205
       have q209 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q205 q200 q127 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q205 q101 q208
       have q210 := Tropic.X.NF.sub q16 q9 q12 q13 q205 q127 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q205 q200) (Tropic.Op.subRow q16 q9 q12) (Tropic.X.NF.atom q16 q9) (Tropic.X.NF.atom q16 q12) q209
       have q211 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q13 q14) q210 q198 q207
       have q212 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q83 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q213 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q214 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q126 q127 q84 q200 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z (NSA.Obj.El q2)
         (Tropic.X.NF.setup q16)) q212 q213 q106
       have q215 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q44 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q216 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q128 q45 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q84 q200) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 2, 0⟩) q44)
         (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q214 q215 q106
       have q217 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q66 q216 q106
       have q223 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q57
       have q224 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q101 q223
       let q225 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q57 q200
       have q226 := Tropic.X.NF.sub q16 q4 q12 q74 q57 q127 q225 (Tropic.Op.subRow q16 q4 q12) (Tropic.X.NF.atom q16 q4) (Tropic.X.NF.atom q16 q12) q224
       have q227 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q185 q101 q106
       let q229 := Tropic.Op.sub q16 x q3
       let q230 := Tropic.Op.mul q16 b q229
       have q231 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q87
       have q232 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q27 q89 q231
       have q233 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 x q3) (Tropic.X.NF.atom q16 x) q26 q232
       have q234 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q36 rfl
       have q235 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
       have q236 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q42 rfl
       let q237 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q83
       let q238 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q46
       have q239 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q237 q238
       have q240 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q235 q236 q239
       let q241 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q237 q238
       have q242 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q18) q241
       have q243 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q234 q240 q242
       have q244 := Tropic.X.NF.mul _ b _ q230 _ _ _ (@Eq.refl (NSA.Obj.El q2) q230) (Tropic.X.NF.atom q16 b) q233 q243
       have q245 := @Iff.mp _ (Tropic.Good q16 true true q229) (Tropic.Op.leSub q16 x q3) ex
       have q246 := Tropic.Step.prod_sign q16 b q229 q230 (@Eq.refl (NSA.Obj.El q2) q230) false true n q245
       have q247 := Tropic.X.D.good q16 true q71 true q230 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q18) q241) q244 q246
       have q248 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q19 rfl
       have q249 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q83
       have q250 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q249 rfl
       have q251 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q46
       have q252 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q251 rfl
       have q253 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q126 q123
       let q254 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q126 q123
       have q255 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q237 q238 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 2, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
         (Tropic.X.NF.setup q16))) q126 q123 q254 q250 q252 q253
       have q256 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q22 q254
       have q257 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q248 q255 q256
       have q258 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q171 q22
       have q259 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q127 q126
       have q260 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q126 q123 q127 q128 q131 q259 q129
       have q261 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q22 q171) q131
       have q262 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q258 q260 q261
       have q264 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q185 q186
       have q265 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q50 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q134 q57) q22 q171 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q134 q134 q182 q264 q183
       have q266 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q265 q146 q189
       have q269 := fun (q1 : ¬q13 ≤ q14) => have q77 := (fun (q75 : Tropic.Good q16 false false q71) => have q76 := (@Iff.mpr _ (Tropic.Good q16 true true q71) (Tropic.Op.leSub q16 q13 q14) (Tropic.Step.of_zero _ _ true q75) :);
         (q1 q76 :) :); have q220 := (fun (q78 : ¬Tropic.Good q16 false false q74) => have q105 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q16 q4 q11 q78) :); have q113 := (Tropic.X.D.negate _ _ _ _ _
         (Tropic.X.D.good _ _ q71 _ _ _ q104 q105) q112 :); have q150 := (Tropic.X.D.plus _ _ _ _ _ _ q72 (Tropic.X.D.plus _ _ _ _ _ _ q113 q122 q133) q149 :); have q218 := (Tropic.X.D.doneNeg _ _ _ _ _
         (Tropic.X.D.plus _ _ _ _ _ _ q150 q181 q190) q211 q217 :); have q219 := (@Iff.mpr _ (Tropic.Good q16 true true q71) (Tropic.Op.leSub q16 q13 q14) q218 :); (q1 q219 :) :); have q222 := (fun (q73 : Tropic.Cmp q16
         (Tropic.Step.two q16) q71 q74) => Tropic.Step.cmp_link _ _ _ _ q73 q77 (Classical.byContradiction q220) :); have q228 := (Tropic.X.D.negate q16 true q71 q225 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q171 q127)
         (Tropic.X.D.small _ true _ true _ _ q226 q222) q227 :); have q263 := (Tropic.X.D.plus _ _ _ _ _ _ q228 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q247 q257) q262 :); have q267 := (Tropic.X.D.doneNeg _ _ _ _ _
         (Tropic.X.D.plus _ _ _ _ _ _ q72 q263 q266) q211 q217 :); have q268 := (@Iff.mpr _ (Tropic.Good q16 true true q71) (Tropic.Op.leSub q16 q13 q14) q267 :); (q1 q268 :)
       exact Classical.byContradiction q269)
    · have e' : 1 ≤ y-x := by unfold i at e; (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                              let q4 := Tropic.Step.one q3
                                              let q6 : (Hy ℝ) := hintCast (hfloor x)
                                              let q7 := q6 + 1
                                              have q9 := fun (q5 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q7 x)) => Iff.mp (Tropic.Op.ltNot q3 x q7) (@And.right _ _ (@Cash.NSARules.hyper_floor x)) (@Iff.mpr _ _
                                                (@Tropic.Op.leSub q3 q7 x) (@Tropic.Step.sign_cover q3 _ q5))
                                              let q10 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                              let q11 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q10
                                              have q12 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q3) q11 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                                              have q13 := Tropic.X.NF.add _ q6 q4 q7 _ _ _ (@Eq.refl (Hy ℝ) q7) (Tropic.X.NF.atom q3 q6) (Tropic.X.NF.one q3) q12
                                              have q14 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) x 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              let q15 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) q11
                                              have q16 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) q15
                                              have q17 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q14 q16
                                              have q18 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q7 x) q13 (Tropic.X.NF.atom q3 x) q17
                                              let q19 := Tropic.Op.sub q3 q4 (y - x)
                                              have q20 := Tropic.X.D.good _ _ q19 _ _ _ q18 (Classical.byContradiction q9)
                                              let q21 : (Hy ℝ) := hintCast (hfloor y)
                                              have q22 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) y 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              let q23 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                              let q24 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q23
                                              have q25 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) q24
                                              have q26 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q22 q25
                                              have q27 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q21 y) (Tropic.X.NF.atom q3 q21) (Tropic.X.NF.atom q3 y) q26
                                              have q28 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q21 y)) (Tropic.Op.leSub q3 q21 y) (@And.left _ _ (@Cash.NSARules.hyper_floor y))
                                              have q29 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q30 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3))
                                              have q31 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q22 q29 q30
                                              have q32 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q27 q28) q31
                                              have q33 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q35 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q33 q34 q30
                                              have q36 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q35 q25
                                              have q37 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q21 q7) (Tropic.X.NF.atom q3 q21) q13 q36
                                              let q38 := Tropic.Op.sub q3 q21 q7
                                              have q39 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                              let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q10
                                              have q42 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q3) q40 q41
                                              have q43 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q39 q42
                                              have q44 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q3) q40 q41) q24
                                              have q45 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q43 q44
                                              have q46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q38 q4) q37 (Tropic.X.NF.one q3) q45
                                              have q47 := Tropic.X.G.add _ _ _ q4 _ (XRTrop.hInt (hfloor x)) (Tropic.X.G.one q3 XRTrop.discrete) (@Eq.refl (Hy ℝ) q7)
                                              have q48 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.hInt (hfloor y)) q47 (Tropic.Op.subRow q3 q21 q7)
                                              have q51 := fun (q49 : Tropic.Good q3 true true q38) => Iff.mp (Tropic.Op.ltNot q3 q7 q21) e (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q21 q7) q49)
                                              have q52 := Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q48 rfl) q51
                                              have q53 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              let q54 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) y 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                                              have q55 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) q54
                                              have q56 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q53 q55
                                              let q57 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 2, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) q41
                                              have q58 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q3) q57 q54
                                              have q59 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q56 q58
                                              have q60 := Tropic.X.D.plus _ _ _ _ _ _ q32 (Tropic.X.D.good _ true q19 false _ _ q46 q52) q59
                                              have q61 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q62 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q63 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) q40
                                              have q64 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q61 q62 q63
                                              let q65 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) x 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                                              have q66 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q3) q40 q65
                                              let q67 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q3) q40 q65
                                              have q68 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q3) q15 q65 q57 q40 q67 q64 q66
                                              have q69 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q3) q67 q54
                                              have q70 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q68 q69
                                              have q71 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) q54
                                              have q72 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q14 q71
                                              have q73 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 y x) (Tropic.X.NF.atom q3 y) (Tropic.X.NF.atom q3 x) q72
                                              have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) x 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q75 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                                              have q76 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q74 q75
                                              have q77 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q76 q22 q75
                                              have q78 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q4 (y - x)) (Tropic.X.NF.one q3) q73 q77
                                              have q79 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q33 q14 q30
                                              have q80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) y 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q81 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q79 q80 q30
                                              have q82 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q20 q60 q70) q78 q81
                                              have q83 := @Iff.mpr (1 ≤ y - x) (Tropic.Good q3 true true q19) (Tropic.Op.leSub q3 q4 (y - x)) q82
                                              exact Classical.byContradiction (fun (q1 : ¬1 ≤ y - x) => q1 q83))
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := fixed ℝ
       let q3 := u y - u x
       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q5 := 2 * b
       let q6 := y - x
       let q7 := q5 * q6
       have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q9 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
       let q10 := Tropic.Op.neg q9 (g (i x))
       let q11 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (g (i x)) 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
       have q12 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q13 := Tropic.X.NF.sub _ (Tropic.Step.zero q9) _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) _ _ (Tropic.Op.negRow q9 (g (i x))) rfl (Tropic.X.NF.atom q9 (g (i x))) q12
       have q14 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q15 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (|g (i x)|) 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
       have q16 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q15)
       have q17 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q14 q16
       have q18 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (|g (i x)|) q10) (Tropic.X.NF.atom q9 (|g (i x)|)) q13 q17
       let q19 := Tropic.Op.sub q9 q3 q7
       have q20 := Tropic.X.D.good _ true q19 false _ _ q18 (Tropic.Op.maxY q9 (g (i x)) q10)
       have q21 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 |g (i x)| b)) (Tropic.Op.leSub q9 (|g (i x)|) b) (h (i x))
       let q22 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) b 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
       have q23 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q24 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q23 q16
       have q25 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (|g (i x)|) b) (Tropic.X.NF.atom q9 (|g (i x)|)) (Tropic.X.NF.atom q9 b) q24
       have q26 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q27 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
       have q28 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q23 q26 q27
       have q29 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q25 q21) q28
       let q30 := g (i y + 1)
       let q31 := |q30|
       let q32 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q30 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
       have q33 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q34 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q31 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
       let q35 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q34
       have q36 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q35
       have q37 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q33 q36
       have q38 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q31 q30) (Tropic.X.NF.atom q9 q31) (Tropic.X.NF.atom q9 q30) q37
       have q39 := Tropic.X.D.good _ true q19 false _ _ q38 (Tropic.Op.maxX q9 q30 (Tropic.Op.neg q9 q30))
       let q40 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q15
       let q41 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q32) q35
       have q42 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q40 q41
       let q43 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q22
       have q44 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q43 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q41 q40)
       have q45 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q42 q44
       let q46 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q11
       have q47 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q46 q43
       have q48 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q41
       have q49 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q41 q40 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q15) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q41 q26 q48
       let q50 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q43 q46
       have q51 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q50 q41
       have q52 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q47 q49 q51
       have q53 := Tropic.X.D.plus _ _ _ _ _ _ q20 (Tropic.X.D.plus _ _ _ _ _ _ q29 q39 q45) q52
       let q54 := Tropic.Op.sub q9 q31 b
       have q55 := @Iff.mp _ (Tropic.Good q9 true true q54) (Tropic.Op.leSub q9 q31 b) (h (i y + 1))
       have q56 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q23 q36
       let q57 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q22
       have q58 := Tropic.X.NF.sub q9 q31 b q54 q35 q43 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q57 q35) (Tropic.Op.subRow q9 q31 b) (Tropic.X.NF.atom q9 q31) (Tropic.X.NF.atom q9 b) q56
       have q59 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q60 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q34
       have q61 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q57 q35 q43 q60 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2)
         (Tropic.X.NF.setup q9)) q23 q59 q27
       have q62 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q58 q55) q61
       have q63 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (g (i x)) (u x))) (Tropic.Op.leSub q9 (g (i x)) (u x)) (lo x)
       let q64 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (u x) 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
       have q65 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q66 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q46
       have q67 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q65 q66
       have q68 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (g (i x)) (u x)) (Tropic.X.NF.atom q9 (g (i x))) (Tropic.X.NF.atom q9 (u x)) q67
       have q69 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q14 q65 q27
       have q70 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q68 q63) q69
       let q71 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q64
       let q72 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q11) q71
       have q73 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q43 q72
       have q74 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q43 q72) q60
       have q75 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q73 q74
       have q76 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (u y) q30)) (Tropic.Op.leSub q9 (u y) q30) (hi y)
       let q77 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (u y) 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
       have q78 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q77)
       have q79 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q33 q78
       have q80 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (u y) q30) (Tropic.X.NF.atom q9 (u y)) (Tropic.X.NF.atom q9 q30) q79
       have q81 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q33 q81 q27
       have q83 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q80 q76) q82
       let q84 := Tropic.Step.one q9
       let q85 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) x 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
       have q86 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q87 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) y 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
       have q88 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q87)
       have q89 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q86 q88
       have q90 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 y x) (Tropic.X.NF.atom q9 y) (Tropic.X.NF.atom q9 x) q89
       have q91 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q92 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q93 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q91 q92 q27
       have q94 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9)))
       have q95 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q93 q94
       have q96 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q84 q6) (Tropic.X.NF.one q9) q90 q95
       have q97 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q22
       have q98 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
       have q99 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q87
       have q100 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) b _ _ _ 1 q99
       have q101 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q100 rfl
       have q102 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q85
       have q103 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) b _ _ _ 1 q102
       have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
       let q105 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) b 1 q87
       let q106 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) b 1 q85
       have q107 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q105) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q106)
       have q108 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q101 q104 q107
       let q109 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q105) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q106)
       have q110 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q43 q109
       have q111 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q98 q108 q110
       let q112 := Tropic.Op.sub q9 q84 q6
       let q113 := Tropic.Op.mul q9 b q112
       have q114 := Tropic.X.NF.mul _ b _ q113 _ _ _ rfl (Tropic.X.NF.atom q9 b) q96 q111
       have q115 := @Iff.mp (1 ≤ q6) (Tropic.Good q9 true true q112) (Tropic.Op.leSub q9 q84 q6) e'
       have q116 := Tropic.Step.prod_sign q9 b q112 q113 (@Eq.refl (NSA.Obj.El q2) q113) false true n q115
       have q117 := Tropic.X.D.good q9 true q19 true q113 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q43 q109) q114 q116
       have q118 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q22
       have q119 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q118 rfl
       have q120 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q105
       have q121 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q120 rfl
       have q122 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q106
       have q123 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q122 rfl
       have q124 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q105) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 2, 0⟩) q106)
       have q125 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q121 q123 q124
       let q126 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 2, 0⟩) q22
       let q127 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q105) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 2, 0⟩) q106)
       have q128 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q126 q127
       have q129 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q119 q125 q128
       have q130 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q77) q127
       let q131 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q32
       let q132 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q127 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q77)
       have q133 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q131 q132
       have q134 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q130 q133
       have q135 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q126 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q131 q132)
       have q136 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q134 q135
       have q137 := Tropic.X.D.plus _ _ _ _ _ _ q83 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q117 q129) q136
       have q138 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q22 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
       have q139 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q57 q72
       let q140 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q57 q72
       have q141 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q43 q72 q126 q57 q140 q138 q139
       have q142 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q60 q131
       let q143 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q131 q60
       have q144 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q143 q132
       have q145 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q142 q144
       let q146 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q143 q132
       have q147 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q140 q146
       have q148 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q141 q145 q147
       have q149 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q62 q70 q75) q137 q148
       have q150 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q151 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q71
       have q152 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q14 q151
       have q153 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q150 q152 q151
       have q154 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q132
       have q155 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q33 q59 q27
       have q156 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q155 q154
       have q157 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q71 q132
       have q158 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q50 q41 q140 q146 q71 q132 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q71 q132) q153 q156 q157
       have q159 := Tropic.Op.scaleMul q9 2 b q5 1 2 rfl (Tropic.Op.castRow q9 2)
       have q160 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q118 rfl
       have q161 := Tropic.X.NF.scale q9 b q5 q43 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q22) 0 2 1 0 rfl q159 (Tropic.X.NF.atom q9 b) q160
       have q162 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q100 rfl
       have q163 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q103 rfl
       have q164 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q162 q163 q124
       have q165 := Tropic.X.NF.mul q9 q5 q6 q7 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q22) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9)
         (⟨1, 0, 0⟩) q87) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q85)) q127 (@Eq.refl (NSA.Obj.El q2) q7) q161 q90 q164
       have q166 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q64) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q77)
       have q167 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q105 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q168 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q106 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q169 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q167 q168 q27
       have q170 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q169 q78
       have q171 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q170 q166
       have q172 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q65 q78
       have q173 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (u y) (u x)) (Tropic.X.NF.atom q9 (u y)) (Tropic.X.NF.atom q9 (u x)) q172
       have q174 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q3 q7) q173 q165 q171
       have q175 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q176 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q177 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q105 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q178 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q106 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q179 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q177 q178 q27
       have q180 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q179 q176 q27
       have q181 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q175 q180 q27
       have q182 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q53 q149 q158) q174 q181
       have q183 := @Iff.mpr _ (Tropic.Good q9 true true q19) (Tropic.Op.leSub q9 q3 q7) q182
       exact Classical.byContradiction (fun (q1 : ¬q3 ≤ q7) => q1 q183))
  let f' : Curve G :=
    ⟨u,fun _ _ e => (both e).1,fun x _ => by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                              let q4 := Tropic.Step.one q3
                                              let q6 := Tropic.Step.cost q3 (Scale.R.val p)
                                              have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => u x) }) 1 q4 7 rfl rfl
                                              have q8 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q7)
                                              let q10 := Tropic.Step.two q3
                                              have q13 := fun (q11 : Tropic.Good q3 false false q6) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q11)
                                              have q15 := Tropic.Mag.ofUnit q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => u x) }) (Scale.v G)
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q8
                                              have q20 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => u x) }) 0 q6 7 rfl rfl
                                              have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => u x) }) 2
                                                (Scale.R.val p) 7 rfl rfl
                                              have q25 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => u x) }) 3 (u x) 7 rfl rfl
                                              have q27 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => u x) }) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 7 3))))) 7 rfl rfl
                                              have q29 := fun (q1 : ¬Scale.Mod G (u x)) => have q5 := (Tropic.Step.cmp_link q3 (Scale.R.val p) (u x) q4 (small x) (Tropic.Step.cmp_z q3 (Scale.v G) (u x) q4 q1) :); have q19 := (fun
                                                (q9 : Tropic.Cmp q3 q10 q6 q4) => have q14 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q6 7 rfl rfl) _ _ q7 q9 q13 (Tropic.Mag.twoMark q3 (Scale.v G)) :);
                                                have q16 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q6 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q15 _ q14) (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                                                have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ q7 (small x) (Tropic.Step.cmp_z q3 (Scale.v G) (u x) q4 q1) q16 :);
                                                have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) q1 q5 _ q17 (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q18 :) :);
                                                have q22 := (Tropic.Mag.weak _ _ _ q10 _ _ q20 _ _ q21 (Tropic.Step.cost_ub _ _ q19) q13 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _
                                                (@Tropic.Mag.weak q3 _ _ _ _ _ q21 q4 _ q7 (@Scale.R.mod G p) (@Tropic.Step.cmp_link q3 q10 q6 _ (Tropic.Step.cost_ub _ _ q19) q13) (@Tropic.Mag.rootMark q3 _)) :);
                                                have q24 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q15 _ q23) (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                                                have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ q7 (small x) (Tropic.Step.cmp_z q3 (Scale.v G) (u x) q4 q1) q24 :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q25 q1 q5 _ q26 q27 :);
                                                (Tropic.Mag.finish _ _ q28 :)
                                              exact Classical.byContradiction q29),by unfold u i; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (l J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›))))) (legal_auto 1 J))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (l J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›)))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (2 * b)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›)))))))))))⟩
  refine ⟨f',⟨fun k => (both k).2,by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q3 := 2 * b
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := Tropic.Step.one q6
                                      have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                      have q11 := Tropic.Op.scaleMul q6 2 b q3 1 2 rfl (Tropic.Op.castRow q6 2)
                                      have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => b) }) 1 q3 7 rfl rfl
                                      have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => b) }) 2 b 7 rfl rfl
                                      have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q11)
                                      have q20 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => b) }) 0 q7 7 rfl rfl
                                      have q23 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => b) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                      have q25 := fun (q1 : ¬Grow (Scale.R.val p) q3 1) => have q18 := (fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 b) => have q15 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q13 q10) 2 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q14) _ q15 :); (Tropic.Lin.finish _ _ _ _ true _
                                        (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ q16 0 (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.R.val p) q3 q7 q1) :) :); have q19 := (Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q18) (Tropic.Step.cmp_z q6 (Scale.R.val p) q3 q7 q1) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q20 mb q19 (Tropic.Mag.rootMark q6 (Scale.R.val p)) :);
                                        have q22 := (Tropic.Mag.plus _ _ _ _ q21 _ (@Tropic.Mag.weak q6 _ _ _ q3 _ q12 b _ q13 (Classical.byContradiction q18) (Tropic.Step.cmp_z q6 (Scale.R.val p) q3 q7 q1) (@Tropic.Mag.twoMark q6 _)) :);
                                        have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q12 q1 q9 _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                      exact Classical.byContradiction q25),small 0⟩,fun x => ?_⟩
  have e : i x = x := by unfold i; (suffices q0 : ∀ (x : ℤ), Eq (α := ℝ) (Int.cast (Int.floor (α := ℝ) (Int.cast x))) (Int.cast x) from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q4 := @hintCast._proof_1 ℝ Real.instIntCast (hfloor (hintCast x))
                                       have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                         (fixed ℝ) _ (hintCast x) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 (hintCast x)) _ q7 :);
                                         have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor (hintCast x)) _ (fun (i : ShelfModel.Sample) => Int.floor (α := ℝ) (Int.cast (q2 i))) (@Transfer.Prog.models_empty q1) q8 :);
                                         have q10 := (Transfer.tr_eq _ _ (hintCast (hfloor (hintCast x))) (hintCast x) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q9) q6 :); have q12 := (Transfer.finish _ _ q10 (fun
                                         (q11 : ShelfModel.Sample) => q0 (q2 q11)) :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q13 :)
                                       exact Transfer.doneClose _ _ q15); clear x; intro x); simp
  change u x = g x
  unfold u
  rw [e,sub_self,mul_zero,add_zero,min_eq_right (m (by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                        let q4 := Tropic.Step.one q3
                                                        have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => hintCast x) fun h => q4) (Tropic.fork q3 2 (fun h => hintCast x + 1) fun h =>
                                                          Tropic.Op.sub q3 (hintCast x) (hintCast x + 1)) }) 0 (hintCast x) 9 rfl rfl
                                                        have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => hintCast x) fun h => q4) (Tropic.fork q3 2 (fun h => hintCast x + 1) fun h =>
                                                          Tropic.Op.sub q3 (hintCast x) (hintCast x + 1)) }) 1 q4 9 rfl rfl
                                                        have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => hintCast x) fun h => q4) (Tropic.fork q3 2 (fun h => hintCast x + 1) fun h =>
                                                          Tropic.Op.sub q3 (hintCast x) (hintCast x + 1)) }) 2 (hintCast x + 1) 9 rfl rfl
                                                        have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (hintCast x + 1))
                                                        have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 9 rfl rfl) _ _ q7 _ _ q5 (@Tropic.Op.subRow q3 _ _))
                                                        have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                        have q14 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => hintCast x) fun h => q4) (Tropic.fork q3 2 (fun h => hintCast x + 1) fun h =>
                                                          Tropic.Op.sub q3 (hintCast x) (hintCast x + 1)) }) 3 (Tropic.Op.sub q3 (hintCast x) (hintCast x + 1)) 9 rfl rfl
                                                        have q18 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast x) (hintCast x + 1))) => have q13 := (fun (q11 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (hintCast x)
                                                          (hintCast x + 1))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q11)) :); have q15 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14
                                                          (Classical.byContradiction q13) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 9 3)) q15 :);
                                                          (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => hintCast x) fun h => q4) (Tropic.fork q3 2 (fun h => hintCast x + 1) fun h => Tropic.Op.sub q3
                                                             (hintCast x) (hintCast x + 1)) }) true q4 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))))) (Tropic.Pack.spot
                                                             (Nat.pow 9 3))) q16 0 (@Tropic.checked q3 _ _ 9 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                        exact Classical.byContradiction q18)))]

set_option maxHeartbeats 4000000 in
theorem Tame.bound (t : f.Tame p) (r : ℝˢ) (m : r ≼ₐ[p.val] 1) :
    ∃ b : ℤˢ, 0 ≤ b ∧ (b : ℝˢ) ≼ₐ[p.val] 1 ∧ ∀ x, -r ≤ x → x ≤ r → |f x| ≤ b := by
  let q := |f r| + |f (-r)|
  (suffices qqq0 : Grow (Scale.R.val p) q 1 → ∃ b, 0 ≤ b ∧ Grow (Scale.R.val p) (hintCast b) 1 ∧ ∀ (x : NSA.Obj.El (fixed ℝ)), -r ≤ x → x ≤ r → |f.run x| ≤ hintCast b from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq2 := f.run r
      let qq3 := f.run (-r)
      let qq4 := |qq2| + |qq3|
      have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
      let qq8 := Tropic.Step.two qq7
      let qq10 := Tropic.Step.one qq7
      have qq12 := fun (qq9 : Tropic.Good qq7 false false qq10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq9)
      have qq15 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq10) fun h => -r) (Tropic.fork qq7 2 (fun h => r) fun h => Tropic.Step.zero qq7) }) 1 (-r) 7 rfl rfl
      have qq16 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq10) fun h => -r) (Tropic.fork qq7 2 (fun h => r) fun h => Tropic.Step.zero qq7) }) 2 r 7 rfl rfl
      have qq17 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq10) fun h => -r) (Tropic.fork qq7 2 (fun h => r) fun h => Tropic.Step.zero qq7) }) 3 (Tropic.Step.zero qq7) 7 rfl rfl
      have qq18 := Tropic.Lin.radd _ _ _ _ qq15 _ _ qq16 _ _ qq17 (Tropic.Op.negRow qq7 r)
      have qq19 := Tropic.Lin.ofZero _ _ false (-r) _ (Tropic.Lin.rzNeg _ _ _ qq18)
      have qq20 := Tropic.Lin.ofGood _ _ false (-r) true _ _ qq17 rfl
      have qq27 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq10) fun h => -r) (Tropic.fork qq7 2 (fun h => r) fun h => Tropic.Step.zero qq7) }) 0 qq10 7 rfl rfl
      have qq30 := Tropic.checked qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq10) fun h => -r) (Tropic.fork qq7 2 (fun h => r) fun h => Tropic.Step.zero qq7) }) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
      have qq32 := fun (qq13 : ¬Grow (Scale.R.val p) (-r) 1) => have qq23 := (Tropic.Step.cmp_z qq7 (Scale.R.val p) (-r) qq10 qq13 :); have qq25 := (fun (qq14 : ¬Tropic.Cmp qq7 qq8 (-r) r) =>
        have qq21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq16 qq14 :); have qq22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) qq20 (Tropic.Pack.spot (Nat.pow 7 2)) qq21 :);
        (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro qq7 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ qq19 _ qq22) 0 (@Tropic.checked qq7 _ _ 7 rfl rfl) qq23 :) :); have qq26 := (Tropic.Step.cmp_link _ _ _ _
        (Classical.byContradiction qq25) qq23 :); have qq28 := (Tropic.Mag.weak _ _ _ _ _ _ qq16 _ _ qq27 m qq26 (Tropic.Mag.rootMark qq7 (Scale.R.val p)) :); have qq29 := (Tropic.Mag.plus _ _ _ _ qq28 _
        (@Tropic.Mag.weak qq7 _ _ qq8 _ _ qq15 r _ qq16 (Classical.byContradiction qq25) qq23 (@Tropic.Mag.twoMark qq7 _)) :); have qq31 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq27 _ _ qq15 qq13 qq12 _ qq29 qq30 :);
        (Tropic.Mag.finish _ _ qq31 :)
      let qq34 := Tropic.Op.sub qq7 |qq3| (Tropic.Op.neg qq7 qq3)
      let qq35 := Tropic.Op.sub qq7 |qq2| qq2
      let qq36 := Tropic.Op.neg qq7 qq2
      let qq37 : (Tropic.Basis qq7) := { base := 19, env := Tropic.fork qq7 5 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq3) (Tropic.fork qq7 1 (fun h => qq4) fun h => qq34)) (Tropic.fork qq7 3 (fun h => qq10) (Tropic.fork qq7 4
                                           (fun h => Tropic.Op.neg qq7 qq3) fun h => Tropic.Step.zero qq7))) (Tropic.fork qq7 8 (Tropic.fork qq7 6 (fun h => Tropic.Op.sub qq7 |qq3| qq3) (Tropic.fork qq7 7 (fun h => |qq3|) fun h => qq35))
        (Tropic.fork qq7 10 (Tropic.fork qq7 9 (fun h => qq2) fun h => |qq2|) (Tropic.fork qq7 11 (fun h => qq36) fun h => Tropic.Op.sub qq7 |qq2| qq36))) }
      have qq40 := Tropic.checked qq7 qq37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
      have qq44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq37 _ _ (@Tropic.spot_intro qq7 qq37 6 _ 19 rfl rfl) qq3 _ (Tropic.spot_intro qq7 qq37 0 qq3 19 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq37 7 _ 19 rfl rfl)
        (@Tropic.Op.subRow qq7 _ qq3)) _ (@Tropic.Lin.rzNeg qq7 qq37 _ (@Tropic.Lin.radd qq7 qq37 qq34 _ (Tropic.spot_intro qq7 qq37 2 qq34 19 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq37 4 _ 19 rfl rfl) _ _
        (@Tropic.spot_intro qq7 qq37 7 _ 19 rfl rfl) (@Tropic.Op.subRow qq7 _ _)))
      have qq45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq37 _ _ (@Tropic.spot_intro qq7 qq37 4 _ 19 rfl rfl) qq3 _ (Tropic.spot_intro qq7 qq37 0 qq3 19 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq37 5 _ 19 rfl rfl)
        (@Tropic.Op.negRow qq7 qq3)) _ qq44
      have qq46 := Tropic.spot_intro qq7 qq37 5 (Tropic.Step.zero qq7) 19 rfl rfl
      have qq47 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq7)
      have qq48 := Tropic.Lin.ofGood _ _ _ qq34 _ _ _ qq46 (Tropic.Step.of_zero _ _ false qq47)
      have qq49 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq34 _ qq45) (Tropic.Pack.spot (Nat.pow 19 5)) qq48
      have qq54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq37 _ (@Tropic.Lin.radd qq7 qq37 qq35 _ (@Tropic.spot_intro qq7 qq37 8 qq35 19 rfl rfl) qq2 _ (@Tropic.spot_intro qq7 qq37 9 qq2 19 rfl rfl) _ _
        (@Tropic.spot_intro qq7 qq37 10 _ 19 rfl rfl) (@Tropic.Op.subRow qq7 _ qq2))) _ (@Tropic.Lin.radd qq7 qq37 _ _ (@Tropic.spot_intro qq7 qq37 4 _ 19 rfl rfl) qq3 _ (Tropic.spot_intro qq7 qq37 0 qq3 19 rfl rfl) _ _ qq46
        (@Tropic.Op.negRow qq7 qq3))
      have qq55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq37 _ (@Tropic.Lin.radd qq7 qq37 qq34 _ (Tropic.spot_intro qq7 qq37 2 qq34 19 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq37 4 _ 19 rfl rfl) _ _
        (@Tropic.spot_intro qq7 qq37 7 _ 19 rfl rfl) (@Tropic.Op.subRow qq7 _ _))) _ (@Tropic.Lin.rzNeg qq7 qq37 _ (@Tropic.Lin.radd qq7 qq37 _ _ (@Tropic.spot_intro qq7 qq37 10 _ 19 rfl rfl) _ _
        (@Tropic.spot_intro qq7 qq37 7 _ 19 rfl rfl) qq4 _ (Tropic.spot_intro qq7 qq37 1 qq4 19 rfl rfl) rfl))
      have qq56 := Tropic.Lin.ofZero _ _ false qq4 _ (Tropic.Lin.rzPlus _ _ _ qq54 _ qq55)
      have qq57 := Tropic.Lin.ofGood _ _ false qq4 false _ _ qq46 rfl
      have qq67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq37 _ (@Tropic.Lin.radd qq7 qq37 qq35 _ (Tropic.spot_intro qq7 qq37 8 qq35 19 rfl rfl) qq2 _ (Tropic.spot_intro qq7 qq37 9 qq2 19 rfl rfl) _ _
        (@Tropic.spot_intro qq7 qq37 10 _ 19 rfl rfl) (@Tropic.Op.subRow qq7 _ qq2))) _ (@Tropic.Lin.radd qq7 qq37 _ _ (@Tropic.spot_intro qq7 qq37 12 _ 19 rfl rfl) qq36 _ (@Tropic.spot_intro qq7 qq37 11 qq36 19 rfl rfl) _ _
        (@Tropic.spot_intro qq7 qq37 10 _ 19 rfl rfl) (@Tropic.Op.subRow qq7 _ qq36))
      have qq68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq37 _ (@Tropic.Lin.radd qq7 qq37 qq36 _ (@Tropic.spot_intro qq7 qq37 11 qq36 19 rfl rfl) qq2 _ (Tropic.spot_intro qq7 qq37 9 qq2 19 rfl rfl) _ _ qq46
        (@Tropic.Op.negRow qq7 qq2))) _ qq67
      have qq69 := Tropic.Lin.ofGood _ _ _ qq35 _ _ _ qq46 (Tropic.Step.of_zero _ _ true qq47)
      have qq70 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq35 _ qq68) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) qq69
      have qq73 := Tropic.spot_intro qq7 qq37 12 (Tropic.Op.sub qq7 |qq2| qq36) 19 rfl rfl
      have qq109 := Tropic.checked qq7 qq37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
      have qq111 := fun (qq1 : ¬Grow (Scale.R.val p) qq4 1) => have qq33 := (Tropic.Step.cmp_z qq7 (Scale.R.val p) qq4 qq10 qq1 :); have qq42 := (fun (qq5 : Tropic.Cmp qq7 qq8 qq4 qq3) => have qq38 := (Tropic.Mag.weak _ _ _ _ _ _
        (Tropic.spot_intro qq7 qq37 0 qq3 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq37 3 qq10 19 rfl rfl) (@t _ (Classical.byContradiction qq32)) (Tropic.Step.cmp_link _ _ _ _ qq5 qq33) (Tropic.Mag.rootMark qq7 (Scale.R.val p)) :);
        have qq39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq37 1 qq4 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq37 0 qq3 19 rfl rfl) qq5 qq33 (Tropic.Mag.twoMark qq7 (Scale.R.val p)) :);
        have qq41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq37 3 qq10 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq37 1 qq4 19 rfl rfl) qq1 qq12 _ (Tropic.Mag.plus _ _ _ _ qq38 _ qq39) qq40 :);
        (Tropic.Mag.finish _ _ qq41 :) :); have qq62 := (fun (qq58 : Tropic.Cmp qq7 qq8 qq4 qq2) => have qq59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq37 9 qq2 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq37 3 qq10 19 rfl rfl)
        (@t _ m) (Tropic.Step.cmp_link _ _ _ _ qq58 qq33) (Tropic.Mag.rootMark qq7 (Scale.R.val p)) :); have qq60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq37 1 qq4 19 rfl rfl) _ _
        (Tropic.spot_intro qq7 qq37 9 qq2 19 rfl rfl) qq58 qq33 (Tropic.Mag.twoMark qq7 (Scale.R.val p)) :); have qq61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq37 3 qq10 19 rfl rfl) _ _
        (Tropic.spot_intro qq7 qq37 1 qq4 19 rfl rfl) qq1 qq12 _ (Tropic.Mag.plus _ _ _ _ qq59 _ qq60) (@Tropic.checked qq7 qq37 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq61 :) :); have qq63 := (Tropic.Lin.ofSmall _ _ false _ false _ _
        (Tropic.spot_intro qq7 qq37 9 qq2 19 rfl rfl) qq62 :); have qq64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) qq57 (Tropic.Pack.spot (Nat.pow 19 9)) qq63 :); have qq85 := (fun (qq65 : Tropic.Cmp qq7 qq8 qq4 qq35) =>
        have qq74 := (Tropic.Op.maxComp qq7 qq2 qq36 (Tropic.Step.cmp_link _ _ _ _ qq65 qq33) :); have qq75 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq7 |qq2| qq36) true qq74 :); have qq79 := (fun (qq77 : Tropic.Good qq7 true true qq35) =>
        have qq78 := (Tropic.Step.sign_zero _ qq35 (Tropic.Op.maxX qq7 qq2 qq36) qq77 :); (Tropic.Step.cmp_link _ _ _ _ qq65 qq33 qq78 :) :); have qq81 := (fun (qq66 : ¬Tropic.Promo qq7 false qq35 qq2) =>
        have qq71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq37 9 qq2 19 rfl rfl) qq66 :); have qq72 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) qq71 2 :); have qq76 := (Tropic.Lin.plus _ _ _ _ _ qq72
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Lin.ofGood _ _ _ qq35 _ _ _ qq73 qq75) :); (Tropic.Lin.finish qq7 qq37 true qq35 true (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro qq7 qq37 8 qq35 19 rfl rfl)
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 19 9)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Lin.plus _ _ _ _ _ qq70 _ qq76) 0 (@Tropic.checked qq7 qq37 _ 19 rfl rfl) qq79 :) :); have qq82 := (Tropic.Step.promo_cmp _ _ _ _
        (Classical.byContradiction qq81) :); have qq83 := (Tropic.Step.cmp_link _ qq8 _ _ qq82 (Tropic.Step.cmp_link _ _ _ _ qq65 qq33) :); have qq84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq37 9 qq2 19 rfl rfl) _ _
        (Tropic.spot_intro qq7 qq37 1 qq4 19 rfl rfl) qq62 qq83 _ (@Tropic.Mag.plus qq7 qq37 qq8 _ (@Tropic.Mag.weak qq7 qq37 qq8 qq8 qq4 _ (Tropic.spot_intro qq7 qq37 1 qq4 19 rfl rfl) qq35 _
        (Tropic.spot_intro qq7 qq37 8 qq35 19 rfl rfl) qq65 qq33 (@Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq37 qq8 qq8 qq35 _ (Tropic.spot_intro qq7 qq37 8 qq35 19 rfl rfl) qq2 _
        (Tropic.spot_intro qq7 qq37 9 qq2 19 rfl rfl) qq82 (Tropic.Step.cmp_link _ _ _ _ qq65 qq33) (@Tropic.Mag.rootMark qq7 qq8))) (@Tropic.checked qq7 qq37 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq84 :) :);
        have qq86 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq37 8 qq35 19 rfl rfl) qq85 :); have qq87 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq7 qq37 0 qq3 19 rfl rfl) qq42 :);
        have qq93 := (fun (qq53 : ¬Tropic.Cmp qq7 qq8 qq4 qq34) => have qq88 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq37 2 qq34 19 rfl rfl) qq53 :); have qq89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 19 0))) qq87 (Tropic.Pack.spot (Nat.pow 19 2)) qq88 :); have qq90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) qq86 _ qq89 :); have qq91 := (Tropic.Lin.plus _ _ _ _ _
        (Tropic.Lin.plus _ _ _ _ _ qq56 _ qq64) _ qq90 :); (Tropic.Lin.finish qq7 qq37 false qq4 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro qq7 qq37 1 qq4 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
        (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 19 1))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 19 0))) (Tropic.Pack.spot (Nat.pow 19 2))))) qq91 0 (@Tropic.checked qq7 qq37 _ 19 rfl rfl) qq33 :) :); have qq95 := (fun (qq52 : ¬Tropic.Good qq7 false false (Tropic.Op.sub qq7 |qq3| qq3)) => Tropic.Step.cmp_link _ _ _ _
        (Classical.byContradiction qq93) qq33 (@Tropic.Op.maxComp qq7 qq3 _ qq52) :); have qq96 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq95) :); have qq97 := (Tropic.Lin.ofGood _ _ _ qq34 _ _ _
        (@Tropic.spot_intro qq7 qq37 6 _ 19 rfl rfl) qq96 :); have qq102 := (fun (qq99 : Tropic.Good qq7 true true qq34) => have qq100 := (Tropic.Step.sign_zero _ qq34 (@Tropic.Op.maxY qq7 qq3 _) qq99 :); (Tropic.Step.cmp_link _ _ _ _
        (Classical.byContradiction qq93) qq33 qq100 :) :); have qq104 := (fun (qq43 : ¬Tropic.Promo qq7 true qq34 qq3) => have qq50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq37 0 qq3 19 rfl rfl) qq43 :);
        have qq51 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) qq50 2 :); have qq98 := (Tropic.Lin.plus _ _ _ _ _ qq51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) qq97 :);
        (Tropic.Lin.finish qq7 qq37 true qq34 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro qq7 qq37 2 qq34 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 0)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 19 7))))))) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))
        (Tropic.Lin.plus _ _ _ _ _ qq49 _ qq98) 0 (@Tropic.checked qq7 qq37 _ 19 rfl rfl) qq102 :) :); have qq105 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq104) :); have qq106 := (Tropic.Step.cmp_link _ _ _ _
        (Classical.byContradiction qq93) qq33 :); have qq107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq37 1 qq4 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq37 2 qq34 19 rfl rfl) (Classical.byContradiction qq93) qq33
        (Tropic.Mag.rootMark qq7 qq8) :); have qq108 := (Tropic.Mag.weak _ _ _ qq8 _ _ (Tropic.spot_intro qq7 qq37 2 qq34 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq37 0 qq3 19 rfl rfl) qq105 qq106 (Tropic.Mag.rootMark qq7 qq8) :);
        have qq110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq37 0 qq3 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq37 1 qq4 19 rfl rfl) qq42 (Tropic.Step.cmp_link _ qq8 _ _ qq105 qq106) _
        (Tropic.Mag.plus _ _ _ _ qq107 _ qq108) qq109 :); (Tropic.Mag.finish _ _ qq110 :)
      exact qqq0 (id (Classical.byContradiction qq111))); intro h)
  have n : 0 ≤ q := by unfold q; (set_option backward.isDefEq.respectTransparency false in
                                  let qq2 := f.run r
                                  let qq3 := |qq2|
                                  let qq4 := f.run (-r)
                                  let qq5 := qq3 + |qq4|
                                  have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                  let qq8 := Tropic.Op.neg qq7 qq2
                                  let qq9 := Tropic.Step.zero qq7
                                  let qq10 := Tropic.Op.neg qq7 qq4
                                  let qq11 : (Tropic.Basis qq7) := { base := 33, env := Tropic.fork qq7 5 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq8) (Tropic.fork qq7 1 (fun h => qq2) fun h => qq9)) (Tropic.fork qq7 3 (fun h =>
                                                                       Tropic.Op.sub qq7 qq3 qq2) (Tropic.fork qq7 4 (fun h => qq3) fun h => Tropic.Op.sub qq7 qq3 qq8))) (Tropic.fork qq7 8 (Tropic.fork qq7 6 (fun h => qq10)
                                    (Tropic.fork qq7 7 (fun h => qq4) fun h => Tropic.Op.sub qq7 |qq4| qq4)) (Tropic.fork qq7 9 (fun h => |qq4|) (Tropic.fork qq7 10 (fun h => Tropic.Op.sub qq7 |qq4| qq10) fun h => qq5))) }
                                  have qq12 := Tropic.spot_intro qq7 qq11 3 (Tropic.Op.sub qq7 qq3 qq2) 33 rfl rfl
                                  have qq13 := Tropic.Lin.radd _ _ _ _ qq12 _ _ (Tropic.spot_intro qq7 qq11 1 qq2 33 rfl rfl) _ _ (Tropic.spot_intro qq7 qq11 4 qq3 33 rfl rfl) (Tropic.Op.subRow qq7 qq3 qq2)
                                  have qq14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq7 qq11 _ _ (@Tropic.spot_intro qq7 qq11 5 _ 33 rfl rfl) qq8 _ (@Tropic.spot_intro qq7 qq11 0 qq8 33 rfl rfl) qq3 _
                                    (Tropic.spot_intro qq7 qq11 4 qq3 33 rfl rfl) (@Tropic.Op.subRow qq7 qq3 qq8))
                                  have qq15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq13) _ qq14
                                  have qq16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq11 0 qq8 33 rfl rfl) _ _ (Tropic.spot_intro qq7 qq11 1 qq2 33 rfl rfl) _ _ (Tropic.spot_intro qq7 qq11 2 qq9 33 rfl rfl)
                                    (Tropic.Op.negRow qq7 qq2)
                                  have qq17 := Tropic.Lin.radd qq7 qq11 qq10 (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro qq7 qq11 6 qq10 33 rfl rfl) qq4 (Tropic.Pack.spot (Nat.pow 33 7))
                                    (Tropic.spot_intro qq7 qq11 7 qq4 33 rfl rfl) qq9 (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro qq7 qq11 2 qq9 33 rfl rfl) (Tropic.Op.negRow qq7 qq4)
                                  have qq18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq7 qq11 _ _ (@Tropic.spot_intro qq7 qq11 8 _ 33 rfl rfl) qq4 _ (Tropic.spot_intro qq7 qq11 7 qq4 33 rfl rfl) _ _
                                    (@Tropic.spot_intro qq7 qq11 9 _ 33 rfl rfl) (@Tropic.Op.subRow qq7 _ qq4))
                                  have qq19 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq7 qq11 _ (@Tropic.Lin.radd qq7 qq11 qq3 _ (Tropic.spot_intro qq7 qq11 4 qq3 33 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq11 9 _ 33 rfl rfl) qq5 _
                                    (@Tropic.spot_intro qq7 qq11 11 qq5 33 rfl rfl) rfl)) 2
                                  have qq20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq11 _ (@Tropic.Lin.radd qq7 qq11 _ _ (@Tropic.spot_intro qq7 qq11 10 _ 33 rfl rfl) qq10 _ (Tropic.spot_intro qq7 qq11 6 qq10 33 rfl rfl) _ _
                                    (@Tropic.spot_intro qq7 qq11 9 _ 33 rfl rfl) (@Tropic.Op.subRow qq7 _ qq10))) _ qq19
                                  have qq21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq17 _ qq18) _ qq20
                                  have qq22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq16 _ qq15) _ qq21
                                  have qq23 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq9)
                                  have qq24 := Tropic.Lin.ofGood _ _ _ qq5 _ _ _ (Tropic.spot_intro qq7 qq11 2 qq9 33 rfl rfl) qq23
                                  have qq25 := Tropic.Lin.times qq7 qq11 true qq5 (Tropic.Pack.spot (Nat.pow 33 2)) qq24 2
                                  have qq26 := Tropic.Lin.ofGood _ _ true qq5 false _ _ qq12 (Tropic.Op.maxX qq7 qq2 qq8)
                                  have qq27 := Tropic.Lin.plus _ _ _ _ _ qq25 (Tropic.Pack.spot (Nat.pow 33 3)) qq26
                                  have qq28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq5 _ qq22) _ qq27
                                  have qq29 := Tropic.spot_intro qq7 qq11 8 (Tropic.Op.sub qq7 |qq4| qq4) 33 rfl rfl
                                  have qq30 := Tropic.Lin.ofGood _ _ true qq5 false _ _ qq29 (Tropic.Op.maxX qq7 qq4 qq10)
                                  have qq31 := Tropic.spot_intro qq7 qq11 10 (Tropic.Op.sub qq7 |qq4| qq10) 33 rfl rfl
                                  have qq32 := Tropic.Lin.ofGood _ _ true qq5 false _ _ qq31 (Tropic.Op.maxY qq7 qq4 qq10)
                                  have qq33 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 8)) qq30 (Tropic.Pack.spot (Nat.pow 33 10)) qq32
                                  have qq34 := Tropic.spot_intro qq7 qq11 5 (Tropic.Op.sub qq7 qq3 qq8) 33 rfl rfl
                                  have qq35 := Tropic.Lin.ofGood _ _ true qq5 false _ _ qq34 (Tropic.Op.maxY qq7 qq2 qq8)
                                  have qq36 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 5)) qq35 _ qq33
                                  have qq37 := Tropic.checked qq7 qq11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
                                    (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                                    (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot
                                    (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot
                                    (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 7)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 6)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 9)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 2) (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 33 11)) 2))) 33 rfl rfl
                                  have qq39 := fun (qq1 : ¬0 ≤ qq5) => Tropic.Lin.finish qq7 qq11 true qq5 false (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro qq7 qq11 11 qq5 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))))
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))))) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))) (Tropic.Pack.times (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 33 2)) 2) (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot
                                    (Nat.pow 33 10))))) (Tropic.Lin.plus _ _ _ _ _ qq28 _ qq36) 1 qq37 qq1
                                  exact Classical.byContradiction qq39)
  refine ⟨hfloor q+1, by (set_option backward.isDefEq.respectTransparency false in
                          let qq2 := hfloor q + 1
                          have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                          have qq5 := Tropic.X.Map.weak qq4 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal 0 qq2
                          let qq6 : (Hy ℝ) := hintCast (hfloor q)
                          let qq7 := qq6 + 1
                          let qq8 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))
                          let qq9 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) qq8
                          let qq10 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))
                          have qq11 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq4) qq9 qq10
                          let qq12 := Tropic.Step.one qq4
                          have qq13 := Tropic.X.NF.add _ qq6 qq12 qq7 _ _ _ (@Eq.refl (Hy ℝ) qq7) (Tropic.X.NF.atom qq4 qq6) (Tropic.X.NF.one qq4) qq11
                          have qq14 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) q 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have qq15 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) qq10
                          have qq16 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq14 qq15
                          have qq17 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq4) qq10 qq9
                          have qq18 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq16 qq17
                          have qq19 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq4 qq7 q) qq13 (Tropic.X.NF.atom qq4 q) qq18
                          have qq22 := fun (qq20 : ¬Tropic.Good qq4 true false (Tropic.Op.sub qq4 qq7 q)) => Iff.mp (Tropic.Op.ltNot qq4 q qq7) (@And.right _ _ (@Cash.NSARules.hyper_floor q)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq4 qq7 q)
                            (@Tropic.Step.sign_cover qq4 _ qq20))
                          let qq23 : (Hy ℝ) := hintCast qq2
                          let qq24 := Tropic.Op.sub qq4 (hintCast 0) qq23
                          have qq25 := Tropic.X.D.good _ _ qq24 _ _ _ qq19 (Classical.byContradiction qq22)
                          have qq26 := Tropic.X.D.good qq4 true qq24 false q (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) q 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
                            (Tropic.X.NF.atom qq4 q) n
                          have qq27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) q 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq28 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq27 qq15
                          have qq29 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq28 qq17
                          let qq30 := Tropic.Step.zero qq4
                          have qq31 := Tropic.Op.aliasEq qq4 (hintCast 0) qq30 Cash.NSARules.int_zero
                          have qq32 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup qq4) qq10
                          have qq33 := Tropic.X.NF.scale qq4 qq30 (hintCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq4)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq4)) 0 1 0 0 rfl qq31 rfl qq32
                          let qq34 : (Hy ℝ) := hintCast 1
                          have qq35 := Tropic.Op.aliasEq qq4 qq34 qq12 Cash.NSARules.int_one
                          have qq36 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))
                          have qq37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq36 rfl
                          have qq38 := Tropic.X.NF.scale qq4 qq12 qq34 qq10 qq10 0 1 0 0 rfl qq35 (Tropic.X.NF.one qq4) qq37
                          let qq39 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq4) qq10 qq9
                          have qq40 := Tropic.X.NF.add qq4 qq6 qq34 (qq6 + qq34) qq9 qq10 qq39 rfl (Tropic.X.NF.atom qq4 qq6) qq38 qq11
                          have qq41 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq4) qq8
                          have qq42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq41 rfl
                          have qq43 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ qq37 qq42 qq17
                          have qq44 := Tropic.X.NF.scale qq4 (qq6 + qq34) qq23 qq39 qq39 0 1 0 0 rfl (@Tropic.Op.aliasEq qq4 qq23 _ (@Cash.NSARules.int_add _ _)) qq40 qq43
                          have qq45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have qq46 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have qq47 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq4))
                          have qq48 := @Cash.Proof.both _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ _ qq45 qq46 qq47
                          have qq49 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq4 (hintCast 0) qq23) qq33 qq44 qq48
                          have qq50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq52 := @Cash.Proof.both _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ _ qq50 qq51 qq47
                          have qq53 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq26 qq25 qq29) qq49 qq52
                          have qq54 := @Iff.mpr _ (Tropic.Good qq4 true true qq24) qq5 qq53
                          exact Classical.byContradiction (fun (qq1 : ¬0 ≤ qq2) => qq1 qq54)), by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                                                              let qq2 : (Hy ℝ) := hintCast (hfloor q)
                                                                                                              let qq3 := qq2 + 1
                                                                                                              have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                              let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                                                                                              let qq7 := Tropic.Step.one qq6
                                                                                                              have qq9 := fun (qq4 : Tropic.Good qq6 false false qq7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq4)
                                                                                                              let qq11 := Tropic.Step.two qq6
                                                                                                              let qq12 := Tropic.Op.sub qq6 q qq3
                                                                                                              let qq15 := Tropic.Op.sub qq6 qq2 q
                                                                                                              let qq16 : (Tropic.Basis qq6) := { base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq7) (Tropic.fork qq6 1
                                                                                                                                                   (fun h => qq3) fun h => qq12)) (Tropic.fork qq6 3 (fun h => q) (Tropic.fork qq6 4 (fun h =>
                                                                                                                qq2) fun h => qq15)) }
                                                                                                              have qq29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq16 4 qq2 13 rfl rfl) _ _
                                                                                                                (Tropic.spot_intro qq6 qq16 0 qq7 13 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 1 qq3 13 rfl rfl) rfl
                                                                                                              have qq30 := Tropic.Lin.rzPlus _ _ _ qq29 _ (@Tropic.Lin.rzPlus qq6 qq16 _ (@Tropic.Lin.radd qq6 qq16 qq15 _
                                                                                                                (@Tropic.spot_intro qq6 qq16 5 qq15 13 rfl rfl) q _ (Tropic.spot_intro qq6 qq16 3 q 13 rfl rfl) qq2 _
                                                                                                                (Tropic.spot_intro qq6 qq16 4 qq2 13 rfl rfl) (@Tropic.Op.subRow qq6 qq2 q)) _ (@Tropic.Lin.radd qq6 qq16 qq12 _
                                                                                                                (Tropic.spot_intro qq6 qq16 2 qq12 13 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq16 1 qq3 13 rfl rfl) q _
                                                                                                                (Tropic.spot_intro qq6 qq16 3 q 13 rfl rfl) (@Tropic.Op.subRow qq6 q qq3)))
                                                                                                              have qq32 := @Iff.mp _ (Tropic.Good qq6 true true qq15) (Tropic.Op.leSub qq6 qq2 q) (@And.left _ _ (@fb q))
                                                                                                              have qq33 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ (Tropic.spot_intro qq6 qq16 5 qq15 13 rfl rfl) qq32
                                                                                                              have qq44 := Tropic.checked qq6 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 13 2)))))) 13 rfl rfl
                                                                                                              have qq46 := fun (qq1 : ¬Grow (Scale.R.val p) qq3 1) => have qq14 := (Tropic.Step.cmp_z qq6 (Scale.R.val p) qq3 qq7 qq1 :);
                                                                                                                have qq20 := (fun (qq13 : Tropic.Cmp qq6 qq11 qq3 q) => have qq17 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                (Tropic.spot_intro qq6 qq16 3 q 13 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 0 qq7 13 rfl rfl) h
                                                                                                                (Tropic.Step.cmp_link _ _ _ _ qq13 qq14) (Tropic.Mag.rootMark qq6 (Scale.R.val p)) :); have qq18 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                (Tropic.spot_intro qq6 qq16 1 qq3 13 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 3 q 13 rfl rfl) qq13 qq14 (Tropic.Mag.twoMark qq6
                                                                                                                (Scale.R.val p)) :); have qq19 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq6 _ 0 qq7 13 rfl rfl) _ _
                                                                                                                (@Tropic.spot_intro qq6 _ 1 qq3 13 rfl rfl) qq1 qq9 _ (Tropic.Mag.plus _ _ _ _ qq17 _ qq18)
                                                                                                                (@Tropic.checked qq6 qq16 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq19 :) :);
                                                                                                                have qq21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq16 3 q 13 rfl rfl) qq20 :); have qq26 := (fun
                                                                                                                (qq10 : ¬Tropic.Cmp qq6 qq11 qq3 qq12) => have qq22 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                                (Tropic.spot_intro qq6 qq16 2 qq12 13 rfl rfl) qq10 :); have qq23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                                                (Nat.pow 13 3)) qq21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) qq22 :); have qq24 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                (@Tropic.Lin.ofZero qq6 _ _ qq3 _ (@Tropic.Lin.radd qq6 _ qq12 _ (@Tropic.spot_intro qq6 _ 2 qq12 13 rfl rfl) qq3 _
                                                                                                                (@Tropic.spot_intro qq6 _ 1 qq3 13 rfl rfl) q _ (@Tropic.spot_intro qq6 _ 3 q 13 rfl rfl)
                                                                                                                (@Tropic.Op.subRow qq6 q qq3))) _ qq23 :); (Tropic.Lin.finish qq6 qq16 false qq3 false (Tropic.Pack.spot (Nat.pow 13 1))
                                                                                                                (@Tropic.spot_intro qq6 _ 1 qq3 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) qq24 0
                                                                                                                (@Tropic.checked qq6 qq16 _ 13 rfl rfl) qq14 :) :); have qq27 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                (Tropic.spot_intro qq6 qq16 1 qq3 13 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 2 qq12 13 rfl rfl)
                                                                                                                (Classical.byContradiction qq26) qq14 (Tropic.Mag.twoMark qq6 (Scale.R.val p)) :); have qq39 := (fun
                                                                                                                (qq36 : Tropic.Good qq6 true false qq12) => have qq37 := (Tropic.Step.sign_zero _ _ qq36 (@Iff.mp _ _
                                                                                                                (@Tropic.Op.leSub qq6 q qq3) (@And.right _ _ (@fb q))) :); (Tropic.Step.cmp_link _ _ _ _
                                                                                                                (Classical.byContradiction qq26) qq14 qq37 :) :); have qq41 := (fun (qq28 : ¬Tropic.Cmp qq6 qq11 qq12 qq7) =>
                                                                                                                have qq31 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq16 0 qq7 13 rfl rfl) qq28 :);
                                                                                                                have qq34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) qq31 (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 13 5))) qq33 :); have qq35 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                (Tropic.Lin.ofZero _ _ true qq12 _ qq30) _ qq34 :); (Tropic.Lin.finish qq6 qq16 true qq12 false (Tropic.Pack.spot
                                                                                                                (Nat.pow 13 2)) (Tropic.spot_intro qq6 qq16 2 qq12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
                                                                                                                (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) qq35 0
                                                                                                                (@Tropic.checked qq6 qq16 _ 13 rfl rfl) qq39 :) :); have qq42 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                                (Classical.byContradiction qq26) qq14 :); have qq43 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                (Tropic.spot_intro qq6 qq16 2 qq12 13 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 0 qq7 13 rfl rfl)
                                                                                                                (Classical.byContradiction qq41) qq42 (Tropic.Mag.twoMark qq6 (Scale.R.val p)) :); have qq45 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                (Tropic.spot_intro qq6 qq16 0 qq7 13 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 1 qq3 13 rfl rfl) qq1 qq9 _
                                                                                                                (Tropic.Mag.plus _ _ _ _ qq27 _ qq43) qq44 :); (Tropic.Mag.finish _ _ qq45 :)
                                                                                                              exact Classical.byContradiction qq46), ?_⟩
  intro x a b; push_cast
  exact le_trans (show |f x| ≤ q by unfold q; (set_option backward.isDefEq.respectTransparency false in
                                               let qq2 := f.run x
                                               have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                               let qq5 := Tropic.Op.sub qq4 |qq2| (|f.run r| + |f.run (-r)|)
                                               let qq6 : (Tropic.Basis qq4) := { base := 63, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 |qq2| qq2) fun h => qq2)
                                                                                   (Tropic.fork qq4 2 (fun h => |qq2|) (Tropic.fork qq4 3 (fun h => Tropic.Op.sub qq4 |f.run r| (f.run r)) fun h => f.run r))) (Tropic.fork qq4 6
                                                                                   (Tropic.fork qq4 5 (fun h => |f.run r|) fun h => Tropic.Op.neg qq4 (f.run (-r))) (Tropic.fork qq4 7 (fun h => f.run (-r)) (Tropic.fork qq4 8 (fun h =>
                                                                                   Tropic.Step.zero qq4) fun h => Tropic.Op.sub qq4 |f.run (-r)| (f.run (-r)))))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => |f.run
                                                 (-r)|) fun h => Tropic.Op.sub qq4 |f.run (-r)| (Tropic.Op.neg qq4 (f.run (-r)))) (Tropic.fork qq4 12 (fun h => |f.run r| + |f.run (-r)|) (Tropic.fork qq4 13 (fun h => qq5) fun h =>
                                                 Tropic.Op.sub qq4 qq2 (f.run r)))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => Tropic.Op.neg qq4 qq2) fun h => Tropic.Op.sub qq4 |qq2| (Tropic.Op.neg qq4 qq2)) (Tropic.fork qq4 17
                                                 (fun h => Tropic.Op.neg qq4 (f.run r)) (Tropic.fork qq4 18 (fun h => Tropic.Op.sub qq4 |f.run r| (Tropic.Op.neg qq4 (f.run r))) fun h => Tropic.Op.sub qq4 (f.run (-r)) qq2)))) }
                                               have qq7 := Tropic.spot_intro qq4 qq6 3 (Tropic.Op.sub qq4 |f.run r| (f.run r)) 63 rfl rfl
                                               have qq8 := Tropic.spot_intro qq4 qq6 5 (|f.run r|) 63 rfl rfl
                                               have qq9 := Tropic.Lin.radd _ _ _ _ qq7 _ _ (Tropic.spot_intro qq4 qq6 4 (f.run r) 63 rfl rfl) _ _ qq8 (Tropic.Op.subRow qq4 (|f.run r|) (f.run r))
                                               have qq10 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ qq9) 2
                                               have qq11 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd qq4 qq6 _ _ (@Tropic.spot_intro qq4 qq6 0 _ 63 rfl rfl) qq2 _ (@Tropic.spot_intro qq4 qq6 1 qq2 63 rfl rfl) _ _
                                                 (@Tropic.spot_intro qq4 qq6 2 _ 63 rfl rfl) (@Tropic.Op.subRow qq4 _ qq2)) 2
                                               have qq12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 qq6 _ _ (@Tropic.spot_intro qq4 qq6 6 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq6 7 _ 63 rfl rfl) _ _
                                                 (@Tropic.spot_intro qq4 qq6 8 _ 63 rfl rfl) (@Tropic.Op.negRow qq4 _)) _ (@Tropic.Lin.rzNeg qq4 qq6 _ (@Tropic.Lin.radd qq4 qq6 _ _ (@Tropic.spot_intro qq4 qq6 9 _ 63 rfl rfl) _ _
                                                 (@Tropic.spot_intro qq4 qq6 7 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq6 10 _ 63 rfl rfl) (@Tropic.Op.subRow qq4 _ _)))
                                               have qq13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq11 _ qq10) _ qq12
                                               have qq14 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq4 qq6 _ (@Tropic.Lin.radd qq4 qq6 _ _ qq8 _ _ (@Tropic.spot_intro qq4 qq6 10 _ 63 rfl rfl) _ _
                                                 (@Tropic.spot_intro qq4 qq6 12 _ 63 rfl rfl) rfl)) 2
                                               have qq15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq6 _ (@Tropic.Lin.radd qq4 qq6 _ _ (@Tropic.spot_intro qq4 qq6 11 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq6 6 _ 63 rfl rfl) _ _
                                                 (@Tropic.spot_intro qq4 qq6 10 _ 63 rfl rfl) (@Tropic.Op.subRow qq4 _ _))) _ qq14
                                               have qq16 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq4 qq6 _ (@Tropic.Lin.radd qq4 qq6 qq5 _ (@Tropic.spot_intro qq4 qq6 13 qq5 63 rfl rfl) _ _
                                                 (@Tropic.spot_intro qq4 qq6 12 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq6 2 _ 63 rfl rfl) (@Tropic.Op.subRow qq4 _ _))) 2
                                               have qq17 := Tropic.Lin.rzPlus _ _ _ qq16 _ (@Tropic.Lin.rzTimes qq4 qq6 _ (@Tropic.Lin.radd qq4 qq6 _ _ (@Tropic.spot_intro qq4 qq6 14 _ 63 rfl rfl) _ _ (Tropic.spot_intro qq4 qq6 4
                                                 (f.run r) 63 rfl rfl) qq2 _ (@Tropic.spot_intro qq4 qq6 1 qq2 63 rfl rfl) (@Tropic.Op.subRow qq4 qq2 _)) 2)
                                               have qq18 := Tropic.Lin.rzPlus _ _ _ qq13 _ (Tropic.Lin.rzPlus _ _ _ qq15 _ qq17)
                                               have qq19 := Tropic.spot_intro qq4 qq6 8 (Tropic.Step.zero qq4) 63 rfl rfl
                                               have qq20 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq4)
                                               have qq21 := Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq19 (Tropic.Step.of_zero _ _ false qq20)
                                               have qq23 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq4 qq6 _ (@Tropic.Lin.radd qq4 qq6 _ _ (@Tropic.spot_intro qq4 qq6 15 _ 63 rfl rfl) qq2 _
                                                 (@Tropic.spot_intro qq4 qq6 1 qq2 63 rfl rfl) _ _ qq19 (@Tropic.Op.negRow qq4 qq2))) 2
                                               have qq24 := Tropic.Lin.rzPlus _ _ _ qq23 _ (@Tropic.Lin.rzTimes qq4 qq6 _ (@Tropic.Lin.radd qq4 qq6 _ _ (@Tropic.spot_intro qq4 qq6 16 _ 63 rfl rfl) _ _
                                                 (@Tropic.spot_intro qq4 qq6 15 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq6 2 _ 63 rfl rfl) (@Tropic.Op.subRow qq4 _ _)) 2)
                                               have qq25 := Tropic.spot_intro qq4 qq6 17 (Tropic.Op.neg qq4 (f.run r)) 63 rfl rfl
                                               have qq26 := Tropic.Lin.radd _ _ _ _ qq25 _ _ (Tropic.spot_intro qq4 qq6 4 (f.run r) 63 rfl rfl) _ _ qq19 (Tropic.Op.negRow qq4 (f.run r))
                                               have qq27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq9) _ (@Tropic.Lin.rzNeg qq4 qq6 _ (@Tropic.Lin.radd qq4 qq6 _ _ (@Tropic.spot_intro qq4 qq6 18 _ 63 rfl rfl) _ _ qq25 _ _ qq8
                                                 (@Tropic.Op.subRow qq4 _ _)))
                                               have qq28 := Tropic.Lin.rzPlus _ _ _ qq24 _ (Tropic.Lin.rzPlus _ _ _ qq26 _ qq27)
                                               have qq29 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq4 qq6 _ (@Tropic.Lin.radd qq4 qq6 _ _ (@Tropic.spot_intro qq4 qq6 11 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq6 6 _ 63 rfl rfl) _ _
                                                 (@Tropic.spot_intro qq4 qq6 10 _ 63 rfl rfl) (@Tropic.Op.subRow qq4 _ _))) 2
                                               have qq30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq4 qq6 _ (@Tropic.Lin.radd qq4 qq6 _ _ (@Tropic.spot_intro qq4 qq6 6 _ 63 rfl rfl) _ _
                                                 (@Tropic.spot_intro qq4 qq6 7 _ 63 rfl rfl) _ _ qq19 (@Tropic.Op.negRow qq4 _)) 2) _ qq29
                                               have qq31 := Tropic.Lin.rzPlus _ _ _ qq16 _ (@Tropic.Lin.rzTimes qq4 qq6 _ (@Tropic.Lin.radd qq4 qq6 _ _ (@Tropic.spot_intro qq4 qq6 19 _ 63 rfl rfl) qq2 _
                                                 (@Tropic.spot_intro qq4 qq6 1 qq2 63 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq6 7 _ 63 rfl rfl) (@Tropic.Op.subRow qq4 _ qq2)) 2)
                                               have qq32 := Tropic.Lin.rzPlus _ _ _ qq30 _ (Tropic.Lin.rzPlus _ _ _ qq14 _ qq31)
                                               have qq33 := Tropic.Lin.ofZero _ _ true qq5 _ (Tropic.Lin.rzPlus _ _ _ qq28 _ qq32)
                                               have qq34 := Tropic.spot_intro qq4 qq6 16 (Tropic.Op.sub qq4 |qq2| (Tropic.Op.neg qq4 qq2)) 63 rfl rfl
                                               have qq39 := Tropic.Op.maxX qq4 (f.run r) (Tropic.Op.neg qq4 (f.run r))
                                               have qq40 := Tropic.Lin.ofGood _ _ true qq5 false _ _ qq7 qq39
                                               have qq41 := Tropic.Op.maxY qq4 (f.run r) (Tropic.Op.neg qq4 (f.run r))
                                               have qq42 := Tropic.Lin.ofGood _ _ true qq5 false _ _ (@Tropic.spot_intro qq4 qq6 18 _ 63 rfl rfl) qq41
                                               have qq43 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 3)) qq40 (Tropic.Pack.spot (Nat.pow 63 18)) qq42
                                               have qq44 := Tropic.Lin.ofGood _ _ true qq5 false _ _ (@Tropic.spot_intro qq4 qq6 11 _ 63 rfl rfl) (@Tropic.Op.maxY qq4 _ _)
                                               have qq45 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 11)) qq44 2
                                               have qq46 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 (f.run (-r)) qq2)) (Tropic.Op.leSub qq4 (f.run (-r)) qq2) (@mono G f _ _ a)
                                               have qq47 := Tropic.Lin.ofGood _ _ _ qq5 _ _ _ (@Tropic.spot_intro qq4 qq6 19 _ 63 rfl rfl) qq46
                                               have qq48 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 19))) qq47 2
                                               have qq49 := Tropic.Lin.plus _ _ _ _ _ qq43 _ (Tropic.Lin.plus _ _ _ _ _ qq45 _ qq48)
                                               have qq61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 3)) qq40 2
                                               have qq62 := Tropic.Lin.ofGood _ _ true qq5 false _ _ (@Tropic.spot_intro qq4 qq6 9 _ 63 rfl rfl) (@Tropic.Op.maxX qq4 _ _)
                                               have qq63 := Tropic.Lin.plus _ _ _ _ _ qq61 (Tropic.Pack.spot (Nat.pow 63 9)) qq62
                                               have qq64 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 qq2 (f.run r))) (Tropic.Op.leSub qq4 qq2 (f.run r)) (@mono G f _ _ b)
                                               have qq65 := Tropic.Lin.ofGood _ _ _ qq5 _ _ _ (@Tropic.spot_intro qq4 qq6 14 _ 63 rfl rfl) qq64
                                               have qq66 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14))) qq65 2
                                               have qq67 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 11)) qq44 _ qq66
                                               have qq70 := fun (qq1 : ¬|qq2| ≤ |f.run r| + |f.run (-r)|) => have qq53 := (fun (qq51 : Tropic.Good qq4 true true qq5) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq4 _ _) qq51) :);
                                                 have qq55 := (fun (qq22 : ¬Tropic.Good qq4 false false (Tropic.Op.sub qq4 |qq2| qq2)) => have qq35 := (Tropic.Op.maxComp qq4 qq2 (Tropic.Op.neg qq4 qq2) qq22 :);
                                                 have qq36 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq4 |qq2| (Tropic.Op.neg qq4 qq2)) true qq35 :); have qq37 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 63 16))) (Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq34 qq36) 2 :); have qq38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 8)) qq21 _ qq37 :);
                                                 have qq50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq33 _ qq38) _ qq49 :); (Tropic.Lin.finish qq4 qq6 true qq5 true (Tropic.Pack.spot (Nat.pow 63 13))
                                                 (Tropic.spot_intro qq4 qq6 13 qq5 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 16)) (Tropic.Pack.spot (Nat.pow 63 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 17)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))))) (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 18)) (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5)))))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 6)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 63 8)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 63 10))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.Pack.spot
                                                 (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 63 13)) (Tropic.Pack.spot (Nat.pow 63 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 63 19)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.times
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 16))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 18))) (Tropic.Pack.plus
                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 11)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 19))) 2)))) qq50 1
                                                 (@Tropic.checked qq4 qq6 _ 63 rfl rfl) qq53 :) :); have qq56 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq55) :); have qq57 := (Tropic.Lin.ofGood _ _ _ qq5 _ _ _
                                                 (@Tropic.spot_intro qq4 qq6 0 _ 63 rfl rfl) qq56 :); have qq58 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0))) qq57 2 :);
                                                 have qq59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 8)) qq21 _ qq58 :); have qq60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq5 _ qq18) _ qq59 :);
                                                 have qq68 := (Tropic.Lin.plus _ _ _ _ _ qq60 _ (Tropic.Lin.plus _ _ _ _ _ qq63 _ qq67) :);
                                                 (Tropic.Lin.finish qq4 qq6 true qq5 true (Tropic.Pack.spot (Nat.pow 63 13)) (@Tropic.spot_intro _ _ 13 _ 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 63 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 63 5))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 6)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 63 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 9)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 63 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Pack.spot
                                                    (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5))
                                                    (Tropic.Pack.spot (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 63 13)) (Tropic.Pack.spot (Nat.pow 63 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 1)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8))
                                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 3)) 2) (Tropic.Pack.spot
                                                    (Nat.pow 63 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14))) 2)))) qq68 1
                                                    (@Tropic.checked qq4 qq6 _ 63 rfl rfl) qq53 :)
                                               exact Classical.byContradiction qq70)) (fb q).2

set_option maxHeartbeats 4000000 in
theorem Tame.gentle (t : f.Tame p) (h : X.Whole p) (k : Y.Whole p) :
    ∃ (g : Curve G) (d : ℝˢ), g.Gentle p d ∧ X.bend f = X.bend g ∧
      Y.bend f = Y.bend g ∧ Y.bend f.flip = Y.bend g.flip := by
  obtain ⟨r,_,m,x,y⟩ := h.fits k
  obtain ⟨b,n,bm,e⟩ := t.bound r m
  have nn : (0:ℝˢ) ≤ b := by exact_mod_cast n
  let u z := max (-(b:ℝˢ)) (min (f z) b)
  obtain ⟨g,l,q⟩ := fill (g := u) (by unfold u; exact fun I => @plot_fun.{1, 0, 1, 1} I (fun i => NSA.Obj.El.{0} (fixed.{0} Real)) (fun i x => Hy.{0} Real) (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0}) (fun i =>
                                        instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (fun i x => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (fun i z => @max.{0} (Hy.{0} Real) (@instMaxHy.{0} Real Real.instMax)
                                        (@Neg.neg.{0} (Hy.{0} Real) (@instNegHy.{0} Real Real.instNeg) (@hintCast.{0} Real Real.instIntCast b)) (@min.{0} (Hy.{0} Real) (@instMinHy.{0} Real Real.instMin) (@run G f z)
                                        (@hintCast.{0} Real Real.instIntCast b))) fun J r x a => @Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) fun ρ => Real) (fun ρ => Real) (fun ρ =>
                                        @max.{0} Real Real.instMax ρ.1.2 ρ.2) (fun i => Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fixed.{0} Real) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real)
                                        (fixed.{0} Real) Transfer.Prog.empty (@Neg.neg.{0} (Hy.{0} Real) (@instNegHy.{0} Real Real.instNeg) (@hintCast.{0} Real Real.instIntCast b))) (@min.{0} (Hy.{0} Real) (@instMinHy.{0} Real Real.instMin)
                                        (@run G f (x i)) (@hintCast.{0} Real Real.instIntCast b))) (fun i => fixed.{0} Real) (fun i => @instMaxHy._proof_1.{0} Real Real.instMax (@Neg.neg.{0} (Hy.{0} Real) (@instNegHy.{0} Real Real.instNeg)
                                        (@hintCast.{0} Real Real.instIntCast b)) (@min.{0} (Hy.{0} Real) (@instMinHy.{0} Real Real.instMin) (@run G f (x i)) (@hintCast.{0} Real Real.instIntCast b))) (@Transfer.Prog.plot_push.{0, 0} J
    (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@Neg.neg.{0} (Hy.{0} Real)
    (@instNegHy.{0} Real Real.instNeg) (@hintCast.{0} Real Real.instIntCast b))) (fun i => @min.{0} (Hy.{0} Real) (@instMinHy.{0} Real Real.instMin) (@run G f (x i)) (@hintCast.{0} Real Real.instIntCast b))
    (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real)))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real))))
    (NSA.instAllLegalEl.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real)))) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@Neg.neg.{0} (Hy.{0} Real)
    (@instNegHy.{0} Real Real.instNeg) (@hintCast.{0} Real Real.instIntCast b))) J) (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) fun ρ => Real) (fun ρ => Real) (fun ρ =>
    @min.{0} Real Real.instMin ρ.1.2 ρ.2) (fun i => Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fixed.{0} Real) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty
    (@run G f (x i))) (@hintCast.{0} Real Real.instIntCast b)) (fun i => fixed.{0} Real) (fun i => @instMinHy._proof_1.{0} Real Real.instMin (@run G f
    (x i)) (@hintCast.{0} Real Real.instIntCast b)) (@Transfer.Prog.plot_push.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@run G f (x i))) (fun i => @hintCast.{0} Real Real.instIntCast b) (@Transfer.Prog.plot_push.{0, 0} J PUnit.{1} (fun ρ => Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.empty) (fun i => @run G f (x i)) (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit))) (NSA.instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J) (@Plot.app.{1, 0, 1, 1} J (fun i => NSA.Obj.El.{0} (fixed.{0} Real)) (fun i x => NSA.Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0}) (fun i => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (fun i x => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (fun i => @run G f) (@Plot.app.{1, 0, 1, 1} J (fun i => Curve G) (fun i x => NSA.Obj.El.{0} (fixed.{0} Real) → NSA.Obj.El.{0} (fixed.{0} Real)) (Space.hom.{1, 1} (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0})) (Space.hom.{1, 1} (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0})) (fun i => @instLawHomInternalSpaceDyn G) (fun i x => @instLawForallHom.{1, 0, 1, 1} (NSA.Obj.El.{0} (fixed.{0} Real)) (fun a => NSA.Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) fun x_1 => (fun i x => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) i x) (fun x => @run G) (@legal_run G J) (fun i => f) (@legal_auto.{1, 1} (Curve G) (Space.hom.{1, 1} (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0})) (@instLawHomInternalSpaceDyn G) (@instAllLegal G) f J)) (fun i => x i) ‹@Plot.{1, 1} J (fun i => NSA.Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0}) (fun i => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) x›)) (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (NSA.instAllLegalEl.{0} (fixed.{0} Real)) (@hintCast.{0} Real Real.instIntCast b) J)))))
    (fun _ _ h => max_le_max le_rfl (min_le_min (f.mono h) le_rfl))
    nn bm (by intro; unfold u; (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1
                                let q2 := max (-hintCast b) (min (f.run qi1) (hintCast b))
                                let q3 := |q2|
                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                let q6 := Tropic.Op.sub q5 q2 (-hintCast b)
                                let q7 := Tropic.Op.neg q5 q2
                                let q8 := Tropic.Op.sub q5 q3 q7
                                let q9 := Tropic.Op.sub q5 q3 (hintCast b)
                                let q10 := Tropic.Op.sub q5 q3 q2
                                let q11 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => -hintCast b) (Tropic.fork q5 1 (fun h => hintCast b) fun h => Tropic.Step.zero q5))
                                                                   (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => q2) fun h => q7))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q8) (Tropic.fork q5 7 (fun h => q3) fun h =>
                                  q9)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q10) fun h => Tropic.Op.sub q5 (hintCast b) (min (f.run qi1) (hintCast b))) (Tropic.fork q5 11 (fun h => min (f.run qi1) (hintCast b)) fun h =>
                                  Tropic.Op.sub q5 q2 (min (f.run qi1) (hintCast b))))) }
                                have q12 := Tropic.spot_intro q5 q11 0 (-hintCast b) 19 rfl rfl
                                have q13 := Tropic.spot_intro q5 q11 1 (hintCast b) 19 rfl rfl
                                have q14 := Tropic.spot_intro q5 q11 2 (Tropic.Step.zero q5) 19 rfl rfl
                                have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.negRow q5 (hintCast b))
                                have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q6 19 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro q5 q11 4 q2 19 rfl rfl) (Tropic.Op.subRow q5 q2 (-hintCast b))
                                have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 6 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 7 q3 19 rfl rfl) (Tropic.Op.subRow q5 q3 q7)
                                have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q9 _ (@Tropic.spot_intro q5 q11 8 q9 19 rfl rfl) _ _ q13 q3 _ (Tropic.spot_intro q5 q11 7 q3 19 rfl rfl)
                                  (@Tropic.Op.subRow q5 q3 _)))
                                have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q7 _ (@Tropic.spot_intro q5 q11 5 q7 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q11 4 q2 19 rfl rfl) _ _ q14
                                  (@Tropic.Op.negRow q5 q2))) _ q19
                                have q21 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
                                have q22 := Tropic.Op.maxX q5 (-hintCast b) (min (f.run qi1) (hintCast b))
                                have q23 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q5 q11 3 q6 19 rfl rfl) q22
                                let q25 := Tropic.Step.two q5
                                have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 7 q3 19 rfl rfl) (Tropic.Op.subRow q5 q3 q2)
                                have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q9 _ (Tropic.spot_intro q5 q11 8 q9 19 rfl rfl) _ _ q13 q3 _ (Tropic.spot_intro q5 q11 7 q3 19 rfl rfl)
                                  (@Tropic.Op.subRow q5 q3 _)))
                                have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.rzNeg q5 q11 _ q15) _ q16) _ q27
                                have q29 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                have q30 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q14 (Tropic.Step.of_zero _ _ true q29)
                                have q31 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q30
                                have q32 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q13 nn) 2
                                have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 10 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 11 _ 19 rfl rfl) _ _ q13
                                  (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 12 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 11 _ 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q11 4 q2 19 rfl rfl)
                                  (@Tropic.Op.subRow q5 q2 _))
                                have q40 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q27)
                                have q41 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q11 10 _ 19 rfl rfl) (Tropic.Op.minY q5 (f.run qi1) (hintCast b))
                                have q42 := Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.spot (Nat.pow 19 10)) q41
                                have q44 := Tropic.spot_intro q5 q11 12 (Tropic.Op.sub q5 q2 (min (f.run qi1) (hintCast b))) 19 rfl rfl
                                have q79 := fun (q1 : ¬q3 ≤ hintCast b) => have q36 := (fun (q34 : Tropic.Good q5 false false q9) => have q35 := (@Iff.mpr _ (Tropic.Good q5 true true q9) (Tropic.Op.leSub q5 q3 (hintCast b))
                                  (Tropic.Step.of_zero _ _ true q34) :); (q1 q35 :) :); have q50 := (fun (q48 : Tropic.Good q5 true true q9) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q5 q3 (hintCast b)) q48) :); have q58 := (fun
                                  (q56 : ¬Tropic.Good q5 true false q9) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q5 q3 (hintCast b)) (@Tropic.Step.sign_cover q5 q9 q56)) :); have q59 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
                                  (Tropic.spot_intro q5 q11 8 q9 19 rfl rfl) (Classical.byContradiction q58) :); have q65 := (fun (q37 : ¬Tropic.Good q5 false false q6) => have q45 := (Tropic.Op.maxComp q5 (-hintCast b) (min (f.run qi1)
                                  (hintCast b)) q37 :); have q46 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q44 (Tropic.Step.of_zero _ _ true q45) :); have q52 := (fun (q38 : ¬Tropic.Cmp q5 q25 q9 q10) =>
                                  have q43 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) q38 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) q46
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q43 :); (Tropic.Lin.finish q5 q11 true q9 true (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q5 q11 8 q9 19 rfl rfl) (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.swap
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))) (Tropic.Pack.spot (Nat.pow 19 10)))
                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q47) 0
                                  (@Tropic.checked q5 q11 _ 19 rfl rfl) q50 :) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q36 :); have q54 := (Tropic.Step.of_zero _ q8 true
                                  (Tropic.Op.maxComp q5 q2 q7 q53) :); have q55 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q11 6 q8 19 rfl rfl) q54 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 19 6))) q55 (Tropic.Pack.spot (Nat.pow 19 8)) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q6 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)) _ q60 :); have q63 := (fun
                                  (q62 : Tropic.Good q5 true true q6) => q37 (Tropic.Step.sign_zero _ _ q22 q62) :); (Tropic.Lin.finish q5 q11 true q6 true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q5 q11 3 q6 19 rfl rfl)
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))))
                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.swap
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.spot (Nat.pow 19 8)))) q61 0 (@Tropic.checked q5 q11 _ 19 rfl rfl) q63 :) :); have q67 := (fun (q33 : Tropic.Cmp q5 q25 q9 q6) =>
                                  Tropic.Step.cmp_link _ _ _ _ q33 q36 (Classical.byContradiction q65) :); have q68 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 3 q6 19 rfl rfl) q67 :); have q73 := (fun
                                  (q24 : ¬Tropic.Cmp q5 q25 q9 q10) => have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) q24 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 3))) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ q31 _ (Tropic.Lin.plus _ _ _ _ _ q32 _ q70) :);
                                  (Tropic.Lin.finish q5 q11 true q9 true (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q5 q11 8 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                                  (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                  (Nat.pow 19 1)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))) q71 0 (@Tropic.checked q5 q11 _ 19 rfl rfl) q50 :) :);
                                  have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) q36 :); have q75 := (Tropic.Step.of_zero _ q8 true (Tropic.Op.maxComp q5 q2 q7 q74) :);
                                  have q76 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q11 6 q8 19 rfl rfl) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q23 (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 6))) q76 :); (Tropic.Lin.finish q5 q11 true q9 true (Tropic.Pack.spot (Nat.pow 19 8)) (@Tropic.spot_intro _ _ 8 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
                                                                                (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q77) 0
                                                                                (@Tropic.checked q5 q11 _ 19 rfl rfl) q50 :)
                                exact Classical.byContradiction q79))
  have agree (z : ℤˢ) (a : -(r:ℝˢ) ≤ z) (b : (z:ℝˢ) ≤ r) : f z = g z := by
    rw [q]; unfold u; (set_option backward.isDefEq.respectTransparency false in
                       rename_i qqi1
                       let qq2 := f.run (hintCast z)
                       let qq3 := min qq2 (hintCast qqi1)
                       let qq4 := max (-hintCast qqi1) qq3
                       have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                       let qq7 := Tropic.Op.sub qq6 qq2 qq3
                       let qq8 := Tropic.Op.sub qq6 qq4 qq3
                       let qq9 := Tropic.Op.sub qq6 qq2 qq4
                       let qq10 : (Tropic.Basis qq6) := { base := 27, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => -hintCast qqi1) fun h => hintCast qqi1) (Tropic.fork qq6 2 (fun h =>
                                                            Tropic.Step.zero qq6) fun h => qq7)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => qq3) fun h => qq2) (Tropic.fork qq6 6 (fun h => Tropic.Op.sub qq6 qq4 (-hintCast qqi1))
                                                            fun h => qq4))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq8) fun h => Tropic.Op.neg qq6 qq2) (Tropic.fork qq6 10 (fun h =>
                         Tropic.Op.sub qq6 |qq2| (Tropic.Op.neg qq6 qq2)) fun h => |qq2|)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => Tropic.Op.sub qq6 |qq2| (hintCast qqi1)) fun h => Tropic.Op.sub qq6 (hintCast qqi1) qq3)
                         (Tropic.fork qq6 14 (fun h => Tropic.Op.sub qq6 |qq2| qq2) fun h => qq9))) }
                       have qq11 := Tropic.spot_intro qq6 qq10 0 (-hintCast qqi1) 27 rfl rfl
                       have qq12 := Tropic.spot_intro qq6 qq10 1 (hintCast qqi1) 27 rfl rfl
                       have qq13 := Tropic.spot_intro qq6 qq10 2 (Tropic.Step.zero qq6) 27 rfl rfl
                       have qq14 := Tropic.Lin.radd _ _ _ _ qq11 _ _ qq12 _ _ qq13 (Tropic.Op.negRow qq6 (hintCast qqi1))
                       have qq15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq10 3 qq7 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq10 4 qq3 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq10 5 qq2 27 rfl rfl) (Tropic.Op.subRow qq6 qq2 qq3)
                       have qq16 := Tropic.Lin.rzPlus _ _ _ qq15 _ (@Tropic.Lin.radd qq6 qq10 _ _ (@Tropic.spot_intro qq6 qq10 6 _ 27 rfl rfl) _ _ qq11 qq4 _ (@Tropic.spot_intro qq6 qq10 7 qq4 27 rfl rfl) (@Tropic.Op.subRow qq6 qq4 _))
                       have qq17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq14) _ qq16
                       have qq18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq10 _ (@Tropic.Lin.radd qq6 qq10 qq8 _ (@Tropic.spot_intro qq6 qq10 8 qq8 27 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq10 4 qq3 27 rfl rfl) qq4 _
                         (@Tropic.spot_intro qq6 qq10 7 qq4 27 rfl rfl) (@Tropic.Op.subRow qq6 qq4 qq3))) _ (@Tropic.Lin.radd qq6 qq10 _ _ (@Tropic.spot_intro qq6 qq10 9 _ 27 rfl rfl) qq2 _
                         (Tropic.spot_intro qq6 qq10 5 qq2 27 rfl rfl) _ _ qq13 (@Tropic.Op.negRow qq6 qq2))
                       have qq19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq10 _ (@Tropic.Lin.radd qq6 qq10 _ _ (@Tropic.spot_intro qq6 qq10 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq10 9 _ 27 rfl rfl) _ _
                         (@Tropic.spot_intro qq6 qq10 11 _ 27 rfl rfl) (@Tropic.Op.subRow qq6 _ _))) _ (@Tropic.Lin.radd qq6 qq10 _ _ (@Tropic.spot_intro qq6 qq10 12 _ 27 rfl rfl) _ _ qq12 _ _ (@Tropic.spot_intro qq6 qq10 11 _ 27 rfl rfl)
                         (@Tropic.Op.subRow qq6 _ _))
                       have qq20 := Tropic.Lin.rzPlus _ _ _ qq17 _ (Tropic.Lin.rzPlus _ _ _ qq18 _ qq19)
                       have qq22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq10 _ (@Tropic.Lin.radd qq6 qq10 _ _ (@Tropic.spot_intro qq6 qq10 14 _ 27 rfl rfl) qq2 _ (Tropic.spot_intro qq6 qq10 5 qq2 27 rfl rfl) _ _
                         (@Tropic.spot_intro qq6 qq10 11 _ 27 rfl rfl) (@Tropic.Op.subRow qq6 _ qq2))) _ (@Tropic.Lin.radd qq6 qq10 _ _ (@Tropic.spot_intro qq6 qq10 12 _ 27 rfl rfl) _ _ qq12 _ _ (@Tropic.spot_intro qq6 qq10 11 _ 27 rfl rfl)
                         (@Tropic.Op.subRow qq6 _ _))
                       have qq23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq6 qq10 _ (@Tropic.Lin.rzNeg qq6 qq10 _ qq15) _ (@Tropic.Lin.radd qq6 qq10 _ _ (@Tropic.spot_intro qq6 qq10 13 _ 27 rfl rfl) qq3 _
                         (Tropic.spot_intro qq6 qq10 4 qq3 27 rfl rfl) _ _ qq12 (@Tropic.Op.subRow qq6 _ qq3))) _ qq22
                       have qq24 := Tropic.spot_intro qq6 qq10 13 (Tropic.Op.sub qq6 (hintCast qqi1) qq3) 27 rfl rfl
                       have qq27 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 |qq2| (hintCast qqi1))) (Tropic.Op.leSub qq6 (|qq2|) (hintCast qqi1)) (e _ a b)
                       have qq28 := Tropic.Lin.ofGood _ _ _ qq7 _ _ _ (@Tropic.spot_intro qq6 qq10 12 _ 27 rfl rfl) qq27
                       have qq29 := Tropic.Lin.ofGood _ _ true qq7 false _ _ (@Tropic.spot_intro qq6 qq10 14 _ 27 rfl rfl) (@Tropic.Op.maxX qq6 qq2 _)
                       have qq30 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 14)) qq29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) qq28
                       have qq35 := fun (qq21 : ¬Tropic.Good qq6 false false qq7) => have qq25 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp qq6 qq2 (hintCast qqi1) qq21) :); have qq26 := (Tropic.Lin.plus _ _ _ _ _
                         (Tropic.Lin.ofZero _ _ true qq7 _ qq23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq24 qq25) :); have qq33 := (fun (qq31 : Tropic.Good qq6 true true qq7) =>
                         have qq32 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX qq6 qq2 (hintCast qqi1)) qq31 :); (qq21 qq32 :) :);
                         (Tropic.Lin.finish qq6 qq10 true qq7 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro qq6 qq10 3 qq7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12))
                            (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Lin.plus _ _ _ _ _ qq26 _ qq30) 0 (@Tropic.checked qq6 qq10 _ 27 rfl rfl) qq33 :)
                       have qq36 := Tropic.Step.of_zero _ _ true (Classical.byContradiction qq35)
                       have qq37 := Tropic.Lin.ofGood _ _ _ qq8 _ _ _ (Tropic.spot_intro qq6 qq10 3 qq7 27 rfl rfl) qq36
                       have qq38 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq8 _ qq20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) qq37
                       let qq41 := Tropic.Step.two qq6
                       have qq42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq10 _ (@Tropic.Lin.radd qq6 qq10 qq8 _ (@Tropic.spot_intro qq6 qq10 8 qq8 27 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq10 4 qq3 27 rfl rfl) qq4 _
                         (@Tropic.spot_intro qq6 qq10 7 qq4 27 rfl rfl) (@Tropic.Op.subRow qq6 qq4 qq3))) _ (@Tropic.Lin.rzNeg qq6 qq10 _ (@Tropic.Lin.radd qq6 qq10 qq9 _ (Tropic.spot_intro qq6 qq10 15 qq9 27 rfl rfl) qq4 _
                         (@Tropic.spot_intro qq6 qq10 7 qq4 27 rfl rfl) qq2 _ (Tropic.spot_intro qq6 qq10 5 qq2 27 rfl rfl) (@Tropic.Op.subRow qq6 qq2 qq4)))
                       have qq43 := Tropic.Lin.ofZero _ _ false qq9 _ (Tropic.Lin.rzPlus _ _ _ qq15 _ qq42)
                       have qq59 := Tropic.Lin.ofGood _ _ true qq8 false _ _ (@Tropic.spot_intro qq6 qq10 10 _ 27 rfl rfl) (@Tropic.Op.maxY qq6 qq2 _)
                       have qq60 := Tropic.Lin.ofGood _ _ _ qq8 _ _ _ (@Tropic.spot_intro qq6 qq10 12 _ 27 rfl rfl) qq27
                       have qq61 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 10)) qq59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) qq60
                       have qq68 := fun (qq1 : ¬qq2 = qq4) => have qq47 := (fun (qq45 : Tropic.Good qq6 false false qq9) => qq1 (@Iff.mpr _ _ (@Tropic.Op.eqSub qq6 qq2 qq4) qq45) :); have qq49 := (fun (qq44 : Tropic.Cmp qq6 qq41 qq9 qq7) =>
                         Tropic.Step.cmp_link _ _ _ _ qq44 qq47 (Classical.byContradiction qq35) :); have qq50 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq10 3 qq7 27 rfl rfl) qq49 :); have qq54 := (fun
                         (qq40 : ¬Tropic.Cmp qq6 qq41 qq9 qq8) => have qq51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq10 8 qq8 27 rfl rfl) qq40 :); have qq52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 27 3))) qq50 (Tropic.Pack.spot (Nat.pow 27 8)) qq51 :); (Tropic.Lin.finish qq6 qq10 false qq9 true (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro qq6 qq10 15 qq9 27 rfl rfl)
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus
                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))
                         (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Lin.plus _ _ _ _ _ qq43 _ qq52) 0 (@Tropic.checked qq6 qq10 _ 27 rfl rfl) qq47 :) :); have qq56 := (fun (qq39 : ¬Tropic.Good qq6 false false (Tropic.Op.sub qq6 qq4
                         (-hintCast qqi1))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq54) qq47 (Tropic.Op.maxComp qq6 (-hintCast qqi1) qq3 qq39) :); have qq57 := (Tropic.Step.of_zero _ _ true
                         (Classical.byContradiction qq56) :); have qq58 := (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ (@Tropic.spot_intro qq6 qq10 6 _ 27 rfl rfl) qq57 :); have qq62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 27 6))) qq58 _ qq61 :); have qq66 := (fun (qq63 : Tropic.Good qq6 true true qq8) => have qq64 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY qq6 (-hintCast qqi1) qq3) qq63 :); (Tropic.Step.cmp_link _ _ _ _
                         (Classical.byContradiction qq54) qq47 qq64 :) :); (Tropic.Lin.finish qq6 qq10 true qq8 true (Tropic.Pack.spot (Nat.pow 27 8)) (@Tropic.spot_intro _ _ 8 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
                                                                              (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot
                                                                              (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 27 11))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ qq38 _ qq62) 0
                                                                              (@Tropic.checked qq6 qq10 _ 27 rfl rfl) qq66 :)
                       exact Classical.byContradiction qq68)
  have eq (Z : E.Ray) (k : Z.ZBox r) : Z.bend f = Z.bend g := by
    (suffices qqq0 : ∀ (w : NSA.Obj.El E.Ω), Flag.rescore (Z.val w) f.run f.mono f.mod f.legal = Flag.rescore (Z.val w) g.run g.mono g.mod g.legal from (by
        set_option backward.isDefEq.respectTransparency false in
        have qq1 := @id (∀ (w : NSA.Obj.El E.Ω), (Ray.bend Z f).val w = (Ray.bend Z g).val w) qqq0
        exact Ray.pilot_eq _ _ qq1)); intro w; (suffices qqq0 : ∀ (x30 : NSA.Obj.El (fixed ℝ)), ∀ (x31 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x30) → (Scale.Mod G x31) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x30)) x30) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-r)) x30) (x30 ≤ hintCast r))) → f.run x30 = g.run x30 from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have qq1 := @Stage.Eval.x G κ C (E.V w) (Z.val w) (Z.val w) (stageOf (Z.val w) (Z.val w))
                                                   have qq2 := Stage.Eval.rescore qq1 _ (@mono G f) (@mod G f) (@legal G f)
                                                   have qq3 := Stage.Eval.rescore qq1 _ (@mono G g) (@mod G g) (@legal G g)
                                                   have qq4 := Stage.usingHyp _ (Stage.Two.goal (Stage.Eval.eq_iff qq2 qq3)) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ qq1 _ r)) (k w)
                                                   exact Stage.finish _ qq4 qqq0))
    push_cast
    rintro z _ _ _ ⟨hz,a,b⟩
    rw [← hz]
    exact agree _ (by rwa [hz]) (by rwa [hz])
  refine ⟨g,_,l,eq _ x,eq _ y,?_⟩
  (suffices qqq0 : ∀ (w : NSA.Obj.El E.Ω), Flag.rescore (Y.val w) (Curve.flip f).run (Curve.flip f).mono (Curve.flip f).mod (Curve.flip f).legal = Flag.rescore (Y.val w) (Curve.flip g).run (Curve.flip g).mono (Curve.flip g).mod
     (Curve.flip g).legal from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq1 := @id (∀ (w : NSA.Obj.El E.Ω), (Ray.bend Y (Curve.flip f)).val w = (Ray.bend Y (Curve.flip g)).val w) qqq0
      exact Ray.pilot_eq _ _ qq1)); intro w; (suffices qqq0 : ∀ (x29 : NSA.Obj.El (fixed ℝ)), ∀ (x30 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x29) → (Scale.Mod G x30) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x29)) x29) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-r)) x29) (x29 ≤ hintCast r))) → (Curve.flip f).run x29 = (Curve.flip g).run x29 from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have qq1 := @Stage.Eval.x G κ C (E.V w) (Y.val w) (Y.val w) (stageOf (Y.val w) (Y.val w))
                                                 have qq2 := Stage.Eval.rescore qq1 _ (@mono G (Curve.flip f)) (@mod G (Curve.flip f)) (@legal G (Curve.flip f))
                                                 have qq3 := Stage.Eval.rescore qq1 _ (@mono G (Curve.flip g)) (@mod G (Curve.flip g)) (@legal G (Curve.flip g))
                                                 have qq4 := Stage.usingHyp _ (Stage.Two.goal (Stage.Eval.eq_iff qq2 qq3)) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ qq1 _ r)) (y w)
                                                 exact Stage.finish _ qq4 qqq0))
  push_cast
  rintro z _ _ _ ⟨hz,a,b⟩
  rw [flip_run,flip_run,← hz,← hintCast_neg]
  congr 1
  exact agree _ (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let qq3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                                let qq4 := Tropic.Op.sub qq3 (-hintCast r) (-hintCast (hfloor z))
                                have qq5 := Tropic.spot_intro qq3 ({ base := 19, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => -hintCast r) fun h => hintCast r) (Tropic.fork qq3 2 (fun h => Tropic.Step.zero qq3)
                                                                       fun h => -hintCast (hfloor z))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => hintCast (hfloor z)) fun h => qq4) (Tropic.fork qq3 6 (fun h => Tropic.Op.sub qq3
                                  (hintCast (hfloor z)) z) (Tropic.fork qq3 7 (fun h => z) fun h => Tropic.Op.sub qq3 z (hintCast r)))) }) 0 (-hintCast r) 19 rfl rfl
                                have qq6 := Tropic.spot_intro qq3 ({ base := 19, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => -hintCast r) fun h => hintCast r) (Tropic.fork qq3 2 (fun h => Tropic.Step.zero qq3)
                                                                       fun h => -hintCast (hfloor z))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => hintCast (hfloor z)) fun h => qq4) (Tropic.fork qq3 6 (fun h => Tropic.Op.sub qq3
                                  (hintCast (hfloor z)) z) (Tropic.fork qq3 7 (fun h => z) fun h => Tropic.Op.sub qq3 z (hintCast r)))) }) 1 (hintCast r) 19 rfl rfl
                                have qq7 := Tropic.spot_intro qq3 ({ base := 19, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => -hintCast r) fun h => hintCast r) (Tropic.fork qq3 2 (fun h => Tropic.Step.zero qq3)
                                                                       fun h => -hintCast (hfloor z))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => hintCast (hfloor z)) fun h => qq4) (Tropic.fork qq3 6 (fun h => Tropic.Op.sub qq3
                                  (hintCast (hfloor z)) z) (Tropic.fork qq3 7 (fun h => z) fun h => Tropic.Op.sub qq3 z (hintCast r)))) }) 2 (Tropic.Step.zero qq3) 19 rfl rfl
                                have qq8 := Tropic.Lin.radd _ _ _ _ qq5 _ _ qq6 _ _ qq7 (Tropic.Op.negRow qq3 (hintCast r))
                                have qq9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq3 _ 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro qq3 _ 4 _ 19 rfl rfl) _ _ qq7 (Tropic.Op.negRow qq3 (hintCast (hfloor z)))
                                have qq10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq8) _ qq9
                                have qq11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq3 _ _ (@Tropic.Lin.radd qq3 _ qq4 _ (@Tropic.spot_intro qq3 _ 5 qq4 19 rfl rfl) _ _ (@Tropic.spot_intro qq3 _ 3 _ 19 rfl rfl) _ _ qq5
                                  (@Tropic.Op.subRow qq3 _ _))) _ (@Tropic.Lin.rzPlus qq3 _ _ (@Tropic.Lin.radd qq3 _ _ _ (@Tropic.spot_intro qq3 _ 6 _ 19 rfl rfl) z _ (@Tropic.spot_intro qq3 _ 7 z 19 rfl rfl) _ _
                                  (@Tropic.spot_intro qq3 _ 4 _ 19 rfl rfl) (@Tropic.Op.subRow qq3 _ z)) _ (@Tropic.Lin.radd qq3 _ _ _ (@Tropic.spot_intro qq3 _ 8 _ 19 rfl rfl) _ _ qq6 z _ (@Tropic.spot_intro qq3 _ 7 z 19 rfl rfl)
                                  (@Tropic.Op.subRow qq3 z _)))
                                have qq12 := Tropic.Lin.ofZero _ _ true qq4 _ (Tropic.Lin.rzPlus _ _ _ qq10 _ qq11)
                                have qq13 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq3 _ z) hz)
                                have qq14 := Tropic.spot_intro qq3 ({ base := 19, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => -hintCast r) fun h => hintCast r) (Tropic.fork qq3 2 (fun h => Tropic.Step.zero qq3)
                                                                        fun h => -hintCast (hfloor z))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => hintCast (hfloor z)) fun h => qq4) (Tropic.fork qq3 6 (fun h => Tropic.Op.sub qq3
                                  (hintCast (hfloor z)) z) (Tropic.fork qq3 7 (fun h => z) fun h => Tropic.Op.sub qq3 z (hintCast r)))) }) 6 (Tropic.Op.sub qq3 (hintCast (hfloor z)) z) 19 rfl rfl
                                have qq15 := Tropic.spot_intro qq3 ({ base := 19, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => -hintCast r) fun h => hintCast r) (Tropic.fork qq3 2 (fun h => Tropic.Step.zero qq3)
                                                                        fun h => -hintCast (hfloor z))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => hintCast (hfloor z)) fun h => qq4) (Tropic.fork qq3 6 (fun h => Tropic.Op.sub qq3
                                  (hintCast (hfloor z)) z) (Tropic.fork qq3 7 (fun h => z) fun h => Tropic.Op.sub qq3 z (hintCast r)))) }) 8 (Tropic.Op.sub qq3 z (hintCast r)) 19 rfl rfl
                                have qq16 := @Iff.mp _ (Tropic.Good qq3 true true (Tropic.Op.sub qq3 z (hintCast r))) (Tropic.Op.leSub qq3 z (hintCast r)) b
                                have qq17 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Lin.ofGood _ _ _ qq4 _ _ _ qq14 qq13) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))
                                  (Tropic.Lin.ofGood _ _ _ qq4 _ _ _ qq15 qq16)
                                have qq22 := fun (qq1 : ¬LE.le (α := Hy ℝ) (-hintCast r) (-hintCast (hfloor z))) => have qq20 := (fun (qq18 : Tropic.Good qq3 true true qq4) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq3 _ _) qq18) :);
                                  (Tropic.Lin.finish qq3 ({ base := 19, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => -hintCast r) fun h => hintCast r) (Tropic.fork qq3 2 (fun h => Tropic.Step.zero qq3) fun h =>
                                                              -hintCast (hfloor z))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => hintCast (hfloor z)) fun h => qq4) (Tropic.fork qq3 6 (fun h => Tropic.Op.sub qq3 (hintCast (hfloor z)) z)
                                     (Tropic.fork qq3 7 (fun h => z) fun h => Tropic.Op.sub qq3 z (hintCast r)))) }) true qq4 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro _ _ 5 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Lin.plus _ _ _ _ _ qq12 _ qq17) 0 (@Tropic.checked qq3 _ _ 19 rfl rfl) qq20 :)
                                exact Classical.byContradiction qq22)) (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                                       let qq2 : (Hy ℝ) := hintCast (hfloor z)
                                                                                       let qq3 := -qq2
                                                                                       have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                       let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                                                       let qq6 := Tropic.Op.sub qq5 qq3 (hintCast r)
                                                                                       let qq7 := Tropic.Op.sub qq5 qq2 z
                                                                                       let qq8 := Tropic.Op.sub qq5 (-hintCast r) z
                                                                                       let qq9 : (Tropic.Basis qq5) := { base := 19, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq3) fun h => qq2)
                                                                                                                           (Tropic.fork qq5 2 (fun h => Tropic.Step.zero qq5) fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h =>
                                                                                         hintCast r) fun h => qq7) (Tropic.fork qq5 6 (fun h => z) (Tropic.fork qq5 7 (fun h => -hintCast r) fun h => qq8))) }
                                                                                       have qq10 := Tropic.spot_intro qq5 qq9 2 (Tropic.Step.zero qq5) 19 rfl rfl
                                                                                       have qq11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq9 0 qq3 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq9 1 qq2 19 rfl rfl) _ _ qq10
                                                                                         (Tropic.Op.negRow qq5 qq2)
                                                                                       have qq12 := Tropic.spot_intro qq5 qq9 4 (hintCast r) 19 rfl rfl
                                                                                       have qq13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq9 3 qq6 19 rfl rfl) _ _ qq12 _ _ (Tropic.spot_intro qq5 qq9 0 qq3 19 rfl rfl)
                                                                                         (Tropic.Op.subRow qq5 qq3 (hintCast r))
                                                                                       have qq14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq11) _ (Tropic.Lin.rzNeg _ _ _ qq13)
                                                                                       have qq15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq9 _ (@Tropic.Lin.radd qq5 qq9 qq7 _ (@Tropic.spot_intro qq5 qq9 5 qq7 19 rfl rfl) z _
                                                                                         (@Tropic.spot_intro qq5 qq9 6 z 19 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq9 1 qq2 19 rfl rfl) (@Tropic.Op.subRow qq5 qq2 z))) _
                                                                                         (@Tropic.Lin.rzPlus qq5 qq9 _ (@Tropic.Lin.radd qq5 qq9 _ _ (@Tropic.spot_intro qq5 qq9 7 _ 19 rfl rfl) _ _ qq12 _ _ qq10 (@Tropic.Op.negRow qq5 _)) _
                                                                                         (@Tropic.Lin.radd qq5 qq9 qq8 _ (@Tropic.spot_intro qq5 qq9 8 qq8 19 rfl rfl) z _ (@Tropic.spot_intro qq5 qq9 6 z 19 rfl rfl) _ _
                                                                                         (@Tropic.spot_intro qq5 qq9 7 _ 19 rfl rfl) (@Tropic.Op.subRow qq5 _ z)))
                                                                                       have qq16 := Tropic.Lin.ofZero _ _ true qq6 _ (Tropic.Lin.rzPlus _ _ _ qq14 _ qq15)
                                                                                       have qq17 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 qq2 z) hz)
                                                                                       have qq18 := Tropic.Lin.ofGood qq5 qq9 true qq6 false qq7 (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro qq5 qq9 5 qq7 19 rfl rfl) qq17
                                                                                       have qq19 := @Iff.mp _ (Tropic.Good qq5 true true qq8) (Tropic.Op.leSub qq5 (-hintCast r) z) a
                                                                                       have qq20 := Tropic.Lin.ofGood _ _ _ qq6 _ _ _ (Tropic.spot_intro qq5 qq9 8 qq8 19 rfl rfl) qq19
                                                                                       have qq21 := Tropic.Lin.plus qq5 qq9 true qq6 (Tropic.Pack.spot (Nat.pow 19 5)) qq18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) qq20
                                                                                       have qq26 := fun (qq1 : ¬qq3 ≤ hintCast r) => have qq24 := (fun (qq22 : Tropic.Good qq5 true true qq6) => qq1 (@Iff.mpr _ _
                                                                                         (@Tropic.Op.leSub qq5 qq3 _) qq22) :); (Tropic.Lin.finish qq5 qq9 true qq6 true (Tropic.Pack.spot (Nat.pow 19 3))
                                                                                                                                   (@Tropic.spot_intro _ _ 3 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 7))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Lin.plus _ _ _ _ _ qq16 _ qq21) 0
                                                                                                                                   (@Tropic.checked qq5 qq9 _ 19 rfl rfl) qq24 :)
                                                                                       exact Classical.byContradiction qq26))

end Curve

namespace Ray
variable {f : Curve G}

theorem Integral.bend (k : f.Whole) (h : X.Integral) : (X.bend f).Integral := by
  intro w; rw [bend_val]; (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) → @Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor
                             (f.run x))) (f.run x) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w))
                              have q2 := Stage.Eval.rescore q1 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f)
                              have q3 := Stage.usingHyp _ (Stage.Two.goal (stage_integral q2)) (Stage.Two.hyp (stage_integral q1)) (h w)
                              exact Stage.finish _ q3 q0))
  intro x _ _ _ hx; rw [← hx]; exact k _

theorem Whole.bend (t : f.Tame p) (k : f.Whole) (h : X.Whole p) : (X.bend f).Whole p := by
  have hz := h.integral.bend k
  obtain ⟨r,_,m,h⟩ := h
  obtain ⟨b,n,bm,g⟩ := t.bound _ m
  refine ⟨b,n,bm,fun w => ⟨hz w,?_⟩⟩
  rw [bend_val]
  (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-r)) x)
     (x ≤ hintCast r))) → @And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-b)) (f.run x)) (f.run x ≤ hintCast b) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w))
      have q2 := Stage.Eval.rescore q1 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f)
      have q3 := Stage.Eval.within_iff q2 (hintCast (-b)) (hintCast b)
      have q4 := Stage.usingHyp _ (Stage.Two.goal q3) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ r)) (h w)
      exact Stage.finish _ q4 q0))
  push_cast
  rintro x _ _ _ ⟨_,a,b⟩
  exact abs_le.mp (g _ a b)

theorem Near.bendZ (t : f.Tame p) (h : X.Whole p) (k : Y.Whole p) (e : X ≈ᵣ[p] Y) :
    X.bend f ≈ᵣ[p] Y.bend f := by
  obtain ⟨_,_,g,x,y,_⟩ := t.gentle h k
  rw [x,y]; exact e.bend g

end Ray

namespace Bay
variable {F : Bay E p} {f : Curve G} (t : f.Tame p)
include t

theorem Cal.bendZ (h : X.Whole p) (c : F.Cal X) : F.Cal (X.bend f) := by
  obtain ⟨_,_,g,x,_,_⟩ := t.gentle h h; rw [x]; exact c.bend g

theorem Beam.bendZ (h : X.Whole p) (k : X'.Whole p) (b : F.Beam X X') :
    F.Beam (X.bend f) (X'.bend f.flip) := by
  obtain ⟨_,_,g,x,_,y⟩ := t.gentle h k; rw [x,y]; exact b.bend g

theorem Span.bendZ (h : X.Whole p) (b : F.Span X) : F.Span (X.bend f) := by
  obtain ⟨_,_,g,x,_,_⟩ := t.gentle h h; rw [x]; exact b.bend g

end Bay
end OAI.NumberTheory.RankCircuits.XTR.Lab
