-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Via

/-!
# Charts for flag geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

namespace Obj.Flag
variable {V : C.Obj} {X Y : V.Flag}

/-- Flag values moderate at g. -/
def Fits (X : V.Flag) (g : Scale) := ∃ b, g.Mod b ∧ X.box b

theorem box.fits {b} (hx : X.box b) (mb : g.Mod b) : X.Fits g := ⟨_,mb,hx⟩

theorem Within.fits {a b} (hx : X.Within a b) (ma : g.Mod a) (mb : g.Mod b) : X.Fits g :=
  ⟨_,ma.neg.max mb,hx.mono (by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                let q4 := Tropic.Op.sub q3 (-max (-a) b) a
                                let q5 : (Tropic.Basis q3) := { base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -a) (Tropic.fork q3 1 (fun h => a) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
                                  Tropic.Op.sub q3 (max (-a) b) (-a)) fun h => max (-a) b) (Tropic.fork q3 5 (fun h => -max (-a) b) fun h => q4)) }
                                have q6 := Tropic.spot_intro q3 q5 2 (Tropic.Step.zero q3) 15 rfl rfl
                                have q7 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q5 0 (-a) 15 rfl rfl) _ _ (Tropic.spot_intro q3 q5 1 a 15 rfl rfl) _ _ q6 (Tropic.Op.negRow q3 a)
                                have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 q5 _ _ (@Tropic.spot_intro q3 q5 3 _ 15 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 (-a) 15 rfl rfl) _ _ (@Tropic.spot_intro q3 q5 4 _ 15 rfl rfl)
                                  (@Tropic.Op.subRow q3 _ _))
                                have q9 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q5 _ (@Tropic.Lin.radd q3 q5 _ _ (@Tropic.spot_intro q3 q5 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q3 q5 4 _ 15 rfl rfl) _ _ q6
                                  (@Tropic.Op.negRow q3 _))) _ (@Tropic.Lin.rzNeg q3 q5 _ (@Tropic.Lin.radd q3 q5 q4 _ (@Tropic.spot_intro q3 q5 6 q4 15 rfl rfl) a _ (Tropic.spot_intro q3 q5 1 a 15 rfl rfl) _ _
                                  (@Tropic.spot_intro q3 q5 5 _ 15 rfl rfl) (@Tropic.Op.subRow q3 _ a)))
                                have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q7 _ q8) _ q9
                                have q11 := Tropic.spot_intro q3 q5 3 (Tropic.Op.sub q3 (max (-a) b) (-a)) 15 rfl rfl
                                have q12 := Tropic.Lin.ofGood _ _ true q4 false _ _ q11 (Tropic.Op.maxX q3 (-a) b)
                                have q13 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 15 3)) q12
                                have q17 := fun (q1 : ¬-max (-a) b ≤ a) => have q15 := (fun (q14 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ a) q14) :);
                                  (Tropic.Lin.finish q3 q5 true q4 true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                     (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) (Tropic.Pack.spot (Nat.pow 15 3))) q13 0 (@Tropic.checked q3 q5 _ 15 rfl rfl) q15 :)
                                exact Classical.byContradiction q17)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                           let q4 := Tropic.Op.sub q3 b (max (-a) b)
                                                                           have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max (-a) b) b) fun h => b) (Tropic.fork q3 2
                                                                             (fun h => max (-a) b) fun h => q4) }) 0 (Tropic.Op.sub q3 (max (-a) b) b) 9 rfl rfl
                                                                           have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max (-a) b) b) fun h => b) (Tropic.fork q3 2
                                                                             (fun h => max (-a) b) fun h => q4) }) 1 b 9 rfl rfl
                                                                           have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max (-a) b) b) fun h => b) (Tropic.fork q3 2
                                                                             (fun h => max (-a) b) fun h => q4) }) 2 (max (-a) b) 9 rfl rfl
                                                                           have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (max (-a) b) b)
                                                                           have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 9 rfl rfl) _ _ q7 b _ q6 (@Tropic.Op.subRow q3 b _))
                                                                           have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                           have q11 := Tropic.Lin.ofGood _ _ true q4 false _ _ q5 (Tropic.Op.maxY q3 (-a) b)
                                                                           have q12 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 9 0)) q11
                                                                           have q16 := fun (q1 : ¬b ≤ max (-a) b) => have q14 := (fun (q13 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 b _) q13) :);
                                                                             (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max (-a) b) b) fun h => b) (Tropic.fork q3 2 (fun h =>
                                                                                max (-a) b) fun h => q4) }) true q4 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q12 0 (@Tropic.checked q3 _ _ 9 rfl rfl) q14 :)
                                                                           exact Classical.byContradiction q16))⟩

@[simp] theorem fits_same (X : V.Flag) : X.Fits G :=
  let ⟨_,m,_,h⟩ := X.exists_box; ⟨_,m,h⟩

theorem Fits.up {g' : Scale} (h : X.Fits g) (l : g ≤ g') : X.Fits g' :=
  let ⟨b,m,k⟩ := h; ⟨b,by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                           let q4 := Tropic.Step.one q3
                           let q6 := Tropic.Step.cost q3 (Scale.v g)
                           have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q8 := Tropic.Op.sub q3 2 (Scale.v g)
                           let q9 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => b) (Tropic.fork q3 4 (fun h =>
                             2) fun h => q8)) }
                           have q10 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl)
                           have q11 := Tropic.Mag.ofUnit _ _ (Scale.v g') _ (Tropic.Mag.negUnit _ _ _ q10)
                           have q13 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 q9 _ (@Tropic.Lin.rscale q3 q9 _ _ (@Tropic.spot_intro q3 q9 4 _ 11 rfl rfl) q4 _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) 1 2
                             (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 q9 q8 _ (@Tropic.spot_intro q3 q9 5 q8 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 (Scale.v g) 11 rfl rfl) _ _ (@Tropic.spot_intro q3 q9 4 _ 11 rfl rfl)
                             (@Tropic.Op.subRow q3 _ _)))
                           have q15 := @Iff.mp _ (Tropic.Good q3 true true q8) (Tropic.Op.leSub q3 2 (Scale.v g)) (Scale.two_le g)
                           have q16 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q9 5 q8 11 rfl rfl) q15
                           have q19 := fun (q12 : ¬Tropic.Promo q3 true q4 (Scale.v g)) => have q14 := (Tropic.Lin.ofNotPromo q3 q9 q4 true (Scale.v g) (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q9 2
                             (Scale.v g) 11 rfl rfl) q12 :); have q17 := (Tropic.Lin.plus q3 q9 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q16 :);
                             (Tropic.Lin.finish q3 q9 true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                (Tropic.Lin.plus _ _ _ _ _ q13 _ q17) 1 (@Tropic.checked q3 q9 _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                           have q20 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q19)
                           let q21 := Tropic.Step.two q3
                           have q26 := fun (q24 : Tropic.Good q3 false false q6) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q24)
                           have q36 := Tropic.checked q3 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                           have q38 := fun (q1 : ¬Scale.Mod g' b) => have q5 := (Tropic.Step.cmp_link q3 (Scale.v g) b q4 m (Tropic.Step.cmp_z q3 (Scale.v g') b q4 q1) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 2
                             (Scale.v g) 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) l (Tropic.Step.cmp_link _ q21 _ _ q20 q5) (Tropic.Mag.rootMark q3 (Scale.v g')) :); have q31 := (fun (q23 : Tropic.Cmp q3 q21 q6 q4) =>
                             have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) q23 q26 (Tropic.Mag.twoMark q3 (Scale.v g')) :);
                             have q28 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q11 _ q27) (@Tropic.checked q3 q9 _ 11 rfl rfl) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
                             (Tropic.spot_intro q3 q9 3 b 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) m (Tropic.Step.cmp_z q3 (Scale.v g') b q4 q1) q28 :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 3 b 11 rfl rfl) q1 q5 _ q29 (@Tropic.checked q3 q9 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :);
                             have q32 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 (Scale.v g) 11 rfl rfl) (Tropic.Step.cost_ub _ _ q31) q26 (Tropic.Mag.twoMark q3
                             (Scale.v g')) :); have q33 := (Tropic.Mag.plus _ _ _ _ q11 _ (Tropic.Mag.plus _ _ _ _ q22 _ q32) :); have q34 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) _ q33
                             (@Tropic.checked q3 q9 _ 11 rfl rfl) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 3 b 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) m (Tropic.Step.cmp_z q3
                             (Scale.v g') b q4 q1) q34 :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 3 b 11 rfl rfl) q1 q5 _ q35 q36 :); (Tropic.Mag.finish _ _ q37 :)
                           exact Classical.byContradiction q38),k⟩

theorem Fits.bound (h : X.Fits g) : ∃ b, 0 ≤ b ∧ g.Mod b ∧ X.box b :=
  let ⟨_,m,k⟩ := h; ⟨_,le_max_left ..,g.mod_zero.max m,k.mono (le_max_right ..)⟩

variable {κ₁ : HX.Sig G} {D : HX G κ₁} {W : D.Obj}

theorem Fits.both {Z : W.Flag} (h : X.Fits g) (k : Z.Fits g) :
    ∃ b, 0 ≤ b ∧ g.Mod b ∧ X.box b ∧ Z.box b :=
  let ⟨_,n,m,x⟩ := h.bound
  let ⟨_,r,z⟩ := k
  ⟨_,n.trans (le_max_left ..),m.max r,x.mono (le_max_left ..),z.mono (le_max_right ..)⟩

theorem Fits.map (f : CutMap V W) (h : X.Fits g) : (f.map X).Fits g :=
  let ⟨_,m,x⟩ := h; ⟨_,m,x.map f⟩

theorem Fits.inf (h : X.Fits g) (k : Y.Fits g) : (X ⊓ Y).Fits g :=
  let ⟨_,_,m,x,y⟩ := h.both k; ⟨_,m,x.inf y⟩

theorem Fits.sup (h : X.Fits g) (k : Y.Fits g) : (X ⊔ Y).Fits g :=
  let ⟨_,_,m,x,y⟩ := h.both k; ⟨_,m,x.sup y⟩

theorem Fits.add (h : X.Fits g) (k : Y.Fits g) : (X + Y).Fits g :=
  let ⟨_,m,x⟩ := h; let ⟨_,r,y⟩ := k; ⟨_,m.add r,x.add y⟩

theorem Fits.seg (h : X.Fits g) (k : Y.Fits g) (t) : (X.seg Y t).Fits g :=
  let ⟨_,_,m,x,y⟩ := h.both k; ⟨_,m,x.seg y t⟩

variable {a : ℝˢ} {ma : G.Mod a}

theorem fits_const (m : g.Mod a) : (V.const a ma).Fits g :=
  Within.fits ((within_iff _ _ _ ma ma).mpr ⟨le_rfl,le_rfl⟩) m m

@[simp] theorem fits_zero : (0 : V.Flag).Fits g := fits_const g.mod_zero

theorem Fits.shift (h : X.Fits g) (m : g.Mod a) : (X.shift a ma).Fits g :=
  plus_const X ▸ h.add (fits_const m)

theorem Fits.scale (h : X.Fits g) (m : g.Mod a) : (X.scale a ma).Fits g :=
  let ⟨_,r,x⟩ := h; ⟨_,(m.max g.mod_zero).mul r,x.scale a ma⟩

theorem fits_clip (m : g.Mod a) (p : 0 ≤ a) : (X.clip a ma).Fits g :=
  (clip_box p).fits m

theorem Fits.feed (h : X.Fits g) {W : C.Obj} {Z : W.Flag} (k : Z.Fits g) (f) :
    (X.feed f Z).Fits g :=
  let ⟨_,_,m,x,z⟩ := h.both k; ⟨_,m,x.zip z⟩

end Obj.Flag

/-- A carrier viewed at scale g, with a unit for lengths. -/
@[ext] structure Chart (C : HX G κ) (g : Scale) where
  carrier : C.Obj
  unit : G.R
  pos : 0 < unit
  bounded : g.Mod (carrier.dim / unit).val
  le : g ≤ G

namespace Chart

abbrev space (C : HX G κ) : Space.{2} :=
  ((internalSpace Dyn.{1}).prod (C.zoneSpace.prod C.zoneSpace)).prod
    (internalSpace Dyn.{0}).witness

instance : Law (C.Chart g) (space C) := Law.pull fun v => (v.carrier,v.unit)
instance : AllLegal (C.Chart g) := ⟨fun v => legal_all (v.carrier,v.unit)⟩

theorem legal_carrier : Legal (@carrier G κ C g) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Chart C g), Plot x → Plot fun i => (x i).carrier from fun I => plot_fun fun J r x a => h J x ‹Plot x›
  refine fun I v hv => (?_ : Plot fun i => (v i).carrier)
  exact hv.1

theorem legal_unit : Legal (@unit G κ C g) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Chart C g), Plot x → Plot fun i => (x i).unit from fun I => plot_fun fun J r x a => h J x ‹Plot x›
  refine fun I v hv => (?_ : Plot fun i => (v i).unit)
  exact hv.2

theorem legal_mk : Legal (@Chart.mk G κ C g) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x → ∀ (x_1 : NSA.Obj.El ↑I → Scale.R G), Plot (α := fun i => Scale.R G)
    (S := Space.witness (internalSpace Dyn)) x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), 0 < x_1 i), Plot (α := fun i => 0 < x_1 i) (S := trivialSpace Unit) x_2 → ∀ (x_3 : ∀ (i : NSA.Obj.El ↑I), Scale.Mod g ↑(Obj.dim (x i) / x_1 i)), Plot
    (α := fun i => Scale.Mod g ↑(Obj.dim (x i) / x_1 i)) (S := trivialSpace Unit) x_3 → ∀ (x_4 : ∀ (i : NSA.Obj.El ↑I), g ≤ G), Plot (α := fun i => g ≤ G) (S := trivialSpace Unit) x_4 → Plot (α := fun i => Chart C g) (S := space C) fun i =>
    { carrier := x i, unit := x_1 i, pos := x_2 i, bounded := x_3 i, le := x_4 i } from fun I => plot_fun (α := fun i => HX.Obj C) (β := fun i x => (unit : Scale.R G) → 0 < unit → Scale.Mod g ↑(Obj.dim x / unit) → g ≤ G → Chart C g)
    fun J r x a => plot_fun (α := fun i => Scale.R G) (β := fun i x_1 => 0 < x_1 → Scale.Mod g ↑(Obj.dim (x i) / x_1) → g ≤ G → Chart C g) fun J_1 r x_1 a => plot_fun (α := fun i => 0 < x_1 i) (β := fun i x_2 => Scale.Mod g ↑(Obj.dim (x
    (ieval r i)) / x_1 i) → g ≤ G → Chart C g) fun J_2 r_1 x_2 a => plot_fun (α := fun i => Scale.Mod g ↑(Obj.dim (x (ieval r (ieval r_1 i))) / x_1 (ieval r_1 i))) (β := fun i x => g ≤ G → Chart C g) fun J_3 r_2 x_3 a => plot_fun
    (α := fun i => g ≤ G) (β := fun i x => Chart C g) fun J_4 r_3 x_4 a => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (α := fun j => HX.Obj C) (S := Space.prod (internalSpace Dyn)
    (Space.prod C.zoneSpace C.zoneSpace)) (x := fun (j : NSA.Obj.El ↑J_3) => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (α := fun j => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (x := fun
    (j : NSA.Obj.El ↑J_2) => x (ieval r (ieval r_1 j))) (Plot.reindex (α := fun j => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (x := fun (j : NSA.Obj.El ↑J_1) => x (ieval r j)) (Plot.reindex
    (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (x := x) ‹Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x› r : Plot
    (α := fun j => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) fun j => x (ieval r j)) r_1 : Plot (α := fun j => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace))
    fun j => x (ieval r (ieval r_1 j))) r_2 : Plot (α := fun j => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) r_3) (fun j => x_1 (ieval r_1 (ieval r_2
    (ieval r_3 j)))) (Plot.reindex (α := fun j => Scale.R G) (S := Space.witness (internalSpace Dyn)) (x := fun (j : NSA.Obj.El ↑J_3) => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (α := fun j => Scale.R G) (S := Space.witness
    (internalSpace Dyn)) (x := fun (j : NSA.Obj.El ↑J_2) => x_1 (ieval r_1 j)) (Plot.reindex (α := fun i => Scale.R G) (S := Space.witness (internalSpace Dyn)) (x := x_1) ‹Plot (α := fun i => Scale.R G) (S := Space.witness (internalSpace Dyn)) x_1› r_1 : Plot (α := fun j => Scale.R G) (S := Space.witness (internalSpace Dyn)) fun j => x_1 (ieval r_1 j)) r_2 : Plot (α := fun j => Scale.R G) (S := Space.witness (internalSpace Dyn)) fun j => x_1 (ieval r_1 (ieval r_2 j))) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (α := fun j => 0 < x_1 (ieval r_1 (ieval r_2 j))) (x := fun (j : NSA.Obj.El ↑J_3) => (x_2 (ieval r_2 j) : 0 < x_1 (ieval r_1 (ieval r_2 j)))) (Plot.reindex (α := fun i => 0 < x_1 (ieval r_1 i)) (x := x_2) ‹Plot (α := fun i => 0 < x_1 (ieval r_1 i)) (S := trivialSpace Unit) x_2› r_2 : Plot (α := fun j => 0 < x_1 (ieval r_1 (ieval r_2 j))) (S := trivialSpace Unit) fun j => x_2 (ieval r_2 j)) r_3) (fun j => x_3 (ieval r_3 j)) (Plot.reindex (α := fun i => Scale.Mod g ↑(Obj.dim (x (ieval r (ieval r_1 (ieval r_2 i)))) / x_1 (ieval r_1 (ieval r_2 i)))) (x := x_3) ‹Plot (α := fun i => Scale.Mod g ↑(Obj.dim (x (ieval r (ieval r_1 (ieval r_2 i)))) / x_1 (ieval r_1 (ieval r_2 i)))) (S := trivialSpace Unit) x_3› r_3) x_4 ‹Plot (α := fun i => g ≤ G) (S := trivialSpace Unit) x_4›
  refine fun I X hx d hd p hp b hb e he => (?_ : Plot (α := fun i => Chart C g) (S := space C) fun i => { carrier := X i, unit := d i, pos := p i, bounded := b i, le := e i })
  exact ⟨hx,hd⟩

variable (V : C.Chart g)

def obs : Obs G := ⟨g,V.le,V.unit,V.pos⟩

@[simp] theorem obs_q : V.obs.q = g := rfl
@[simp] theorem obs_unit : V.obs.unit = V.unit := rfl

def rel (x : G.R) := x / V.unit

theorem legal_rel : Legal (@rel G g κ C) := by
  unfold rel; simp only [div_eq_mul_inv]
  change Legal (fun (v : C.Chart g) x => x * Scale.invNZ v.unit v.pos.ne')
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              Plot.app (Plot.app (Scale.legal_mul J_1) ‹Plot x_1›)
                (Plot.app
                  (Plot.app (Scale.legal_invNZ J_1)
                    (Plot.app (legal_unit J_1)
                      (Plot.app (Plot.asLegal ‹Plot x› J_1)
                        (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                  (plot_proof fun i => LT.lt.ne' (x (ieval r i)).pos))

abbrev Small (x : G.R) := g.Mod (V.rel x).val
abbrev Tiny (x : G.R) := g.Tiny (V.rel x).val

def read (x : G.R) := g.res (V.rel x).val
def read' (x) (_ : V.Small x) := V.read x

theorem legal_read' : Legal (@read' G g κ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Chart C g), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → Scale.R G), Plot x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), Small (x i) (x_1 i)), Plot x_2 → Plot fun i => read' (x i) (x_1 i) (x_2 i) from fun I =>
    plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j))
    (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I v hv x hx m hm => (?_ : Plot fun i => read' (v i) (x i) (m i))
  obtain ⟨f,e⟩ := (show Legal (fun i => (v i).rel (x i)) by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (legal_rel J) (Plot.app (Plot.asLegal hv J) ‹Plot x_1›)) (Plot.app (Plot.asLegal hx J) ‹Plot x_1›)).approxRes
  exact plot_iff_legal.mpr (legal_of_approx (fun i => f i) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_ieval_const f J) ‹Plot x›)
    (fun i => by (set_option backward.isDefEq.respectTransparency false in
                  have q2 := m i
                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                  let q6 := Tropic.Step.two q5
                  let q7 := ieval f i - Scale.R.val (read' (v i) (x i) q2)
                  let q8 := Scale.R.val (rel (v i) (x i))
                  let q9 := Scale.R.val (v i).unit
                  have q10 := Tropic.Op.subRow q5 (ieval f i) (Scale.R.val (x i) / q9)
                  let q11 := Tropic.Step.one q5
                  let q12 := Tropic.Step.cost q5 (Scale.v g)
                  have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q14 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8 - Scale.R.val (Scale.res g q8)) fun h => q11) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3
                                                     (fun h => Scale.R.val (Scale.res g q8)) fun h => ieval f i))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => ieval f i - q8) (Tropic.fork q5 6 (fun h => Scale.R.val (x i) / q9) fun h =>
                    q12)) (Tropic.fork q5 8 (fun h => Scale.v g) (Tropic.fork q5 9 (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v g)))) }
                  have q15 := Tropic.spot_intro q5 q14 5 (ieval f i - q8) 13 rfl rfl
                  have q16 := Tropic.spot_intro q5 q14 6 (Scale.R.val (x i) / q9) 13 rfl rfl
                  have q17 := Tropic.spot_intro q5 q14 4 (ieval f i) 13 rfl rfl
                  have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q10)
                  have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 3 _ 13 rfl rfl) _ _ q16 (@Tropic.Op.subRow q5 _ _))
                  have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ q7 _ (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 13 rfl rfl)
                    (@Tropic.Op.subRow q5 _ _)) _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
                  have q22 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q11 (ieval f i - q8)) (@Iff.refl _) (e i)
                  have q26 := Iff.mp (@RTrop.lt G 0 ((v i).unit)) (@pos G κ C g (v i))
                  have q27 := Tropic.Step.inv_good q5 q9 (Tropic.Op.inv q5 q9) rfl true true
                  have q28 := Tropic.Step.inv_good q5 q9 (Tropic.Op.inv q5 q9) rfl false false
                  have q31 := fun (q25 : Tropic.Good q5 false false q9) => have q29 := (Iff.mp q27 (Tropic.Step.of_zero _ _ true (Iff.mpr q28 q25)) :);
                    (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q9) q26 q29 :)
                  have q32 := Tropic.Step.cmp_link q5 (Scale.v G) q9 q11 (@Scale.R.mod G ((v i).unit)) q31
                  have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 1 q11 13 rfl rfl)
                  have q35 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q34)
                  have q36 := Tropic.spot_intro q5 q14 8 (Scale.v g) 13 rfl rfl
                  have q40 := fun (q38 : Tropic.Good q5 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
                  have q49 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _ (@Tropic.spot_intro q5 q14 9 _ 13 rfl rfl) q11 _ (Tropic.spot_intro q5 q14 1 q11 13 rfl rfl) 1 2
                    (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 10 _ 13 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro q5 q14 9 _ 13 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                  have q50 := Tropic.spot_intro q5 q14 10 (Tropic.Op.sub q5 2 (Scale.v g)) 13 rfl rfl
                  have q51 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v g))) (Tropic.Op.leSub q5 2 (Scale.v g)) (Scale.two_le g)
                  have q54 := fun (q48 : ¬Tropic.Promo q5 true q11 (Scale.v g)) => have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q48) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q50 q51) :); (Tropic.Lin.finish q5 q14 true q11 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q5 q14 1 q11 13 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                           (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) 1
                                                                                                           (@Tropic.checked q5 q14 _ 13 rfl rfl) (Tropic.Step.pos_one q5) :)
                  have q55 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54)
                  have q56 := Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q5 q14 1 q11 13 rfl rfl) (@le G κ C g (v i)) (Tropic.Step.cmp_link _ q6 _ _ q55 q32) (Tropic.Mag.rootMark q5 (Scale.v G))
                  have q69 := fun (q1 : ¬AlmostEq (Scale.v g) (ieval f i) (Scale.R.val (read' (v i) (x i) q2))) => have q24 := (fun (q23 : ¬Tropic.Cmp q5 (Scale.v g) q11 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :);
                    have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q32 :); have q61 := (fun (q21 : Tropic.Cmp q5 q6 q7 (ieval f i - q8)) => have q44 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q5 q14 2 q7 13 rfl rfl) _ _ q15 q21 q33 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q46 := (fun (q37 : Tropic.Cmp q5 q6 q12 q11) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q5 q14 7 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q11 13 rfl rfl) q37 q40 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _
                    (Tropic.spot_intro q5 q14 7 q12 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q41) (@Tropic.checked q5 q14 _ 13 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q11 13 rfl rfl) _ _
                    (Tropic.spot_intro q5 q14 2 q7 13 rfl rfl) (Classical.byContradiction q24) q32 q42 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 1 q11 13 rfl rfl) q22
                    (Tropic.Step.cmp_link _ _ _ _ q21 q33) _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) (@Tropic.checked q5 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Mag.weak _ _ _ q6 _ _
                    (Tropic.spot_intro q5 q14 7 q12 13 rfl rfl) _ _ q36 (Tropic.Step.cost_ub _ _ q46) q40 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q57 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q47 _ q56) :);
                    have q58 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q14 7 q12 13 rfl rfl) _ q57 (@Tropic.checked q5 q14 _ 13 rfl rfl) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q5 q14 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q7 13 rfl rfl) (Classical.byContradiction q24) q32 q58 :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _
                    (Tropic.spot_intro q5 q14 1 q11 13 rfl rfl) q22 (Tropic.Step.cmp_link _ _ _ _ q21 q33) _ (Tropic.Mag.plus _ _ _ _ q59 _ q44) (@Tropic.checked q5 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q66 := (fun
                    (q3 : ¬Tropic.Cmp q5 q6 q7 (q8 - Scale.R.val (Scale.res g q8))) => have q62 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q5 q14 0 _ 13 rfl rfl) q3 :); have q63 := (Tropic.Lin.plus _ _ _ _
                    (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q61) (Tropic.Pack.spot (Nat.pow 13 0)) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q20) _ q63 :);
                    (Tropic.Lin.finish q5 q14 false q7 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                    (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0)))) q64 0 (@Tropic.checked q5 q14 _ 13 rfl rfl) q33 :) :);
                    have q67 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q33 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl)
                    (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g _) q2)) q67 _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ _ q11 _ (Tropic.spot_intro q5 q14 1 q11 13 rfl rfl) q7 _
                    (Tropic.spot_intro q5 q14 2 q7 13 rfl rfl) (Classical.byContradiction q24) q32 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q14 _ q6 q7 _ (Tropic.spot_intro q5 q14 2 q7 13 rfl rfl) _ _
                    (@Tropic.spot_intro q5 q14 0 _ 13 rfl rfl) (Classical.byContradiction q66) q33 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :)
                  exact Classical.byContradiction q69)))

theorem small_dim : V.Small V.carrier.dim := V.bounded

theorem read_add {x y} (m : V.Small x) (n : V.Small y) :
    V.read (x+y) = V.read x + V.read y := by
  unfold read rel; rw [add_div,Scale.R.val_add]; exact Scale.res_add m n

theorem read_sub {x y} (m : V.Small x) (n : V.Small y) :
    V.read (x-y) = V.read x - V.read y := by
  unfold read rel; rw [sub_div,Scale.R.val_sub]; exact Scale.res_sub m n

theorem read_mono {x y} (m : V.Small x) (n : V.Small y) (h : x ≤ y) :
    V.read x ≤ V.read y := by
  have : V.rel x ≤ V.rel y := div_le_div_of_nonneg_right h V.pos.le
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := read V x
   let q3 := read V y
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Scale.R.val (Scale.res g (Scale.R.val (rel V x)))
   let q8 := Scale.R.val (Scale.res g (Scale.R.val (rel V y)))
   let q9 := Tropic.Op.sub q6 q7 q8
   let q10 := Scale.R.val (rel V y) - q8
   let q11 := Tropic.Step.one q6
   let q12 := Scale.R.val V.unit
   let q13 := Scale.R.val x / q12
   let q14 := Scale.R.val y / q12
   let q15 := Tropic.Op.sub q6 q13 q14
   let q16 := Scale.R.val (rel V x) - q7
   let q17 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q11) (Tropic.fork q6 2 (fun h => q9) fun h => q8)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7)
     fun h => q15) (Tropic.fork q6 6 (fun h => q14) (Tropic.fork q6 7 (fun h => q13) fun h => q16))) }
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 2 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q7 17 rfl rfl) (Tropic.Op.subRow q6 q7 q8)
   have q19 := Tropic.Lin.radd q6 q17 q15 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q6 q17 5 q15 17 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q6 q17 6 q14 17 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 17 7))
     (Tropic.spot_intro q6 q17 7 q13 17 rfl rfl) (Tropic.Op.subRow q6 q13 q14)
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q14 17 rfl rfl) (Tropic.Op.subRow q6 q14 q8)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (@Tropic.spot_intro q6 q17 8 q16 17 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 4 q7 17 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 7 q13 17 rfl rfl)
     (@Tropic.Op.subRow q6 q13 q7))) _ q21
   have q23 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
   have q24 := @Iff.mp (Scale.R.val (rel V x) ≤ Scale.R.val (rel V y)) (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 q13 q14) (Iff.mp (@RTrop.le G (rel V x) (rel V y)) this)
   have q25 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q17 5 q15 17 rfl rfl) q24
   have q26 := Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q25
   let q29 := Scale.R.val q2
   let q30 := Scale.R.val q3
   let q33 := Tropic.Step.two q6
   let q44 := Tropic.Op.inv q6 q12
   have q48 := fun (q43 : Tropic.Good q6 false false q12) => have q45 := (Iff.mpr (Tropic.Step.inv_good q6 q12 q44 rfl false false) q43 :); have q46 := (Iff.mp (Tropic.Step.inv_good q6 q12 q44 rfl true true)
     (Tropic.Step.of_zero _ _ true q45) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q12) (Iff.mp (@RTrop.lt G 0 V.unit)
                                               (@pos G κ C g V)) q46 :)
   have q49 := Tropic.Step.cmp_link q6 (Scale.v G) q12 q11 (@Scale.R.mod G V.unit) q48
   have q52 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v g) q11 q16) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g _) m)
   have q53 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q65 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v g) q11 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g _) n)
   have q67 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q69 := fun (q1 : ¬q2 ≤ q3) => have q32 := (fun (q28 : Tropic.Good q6 false false q9) => have q31 := (@Iff.mpr (q29 ≤ q30) (Tropic.Good q6 true true q9) (Tropic.Op.leSub q6 q7 q8) (Tropic.Step.of_zero _ _ true q28) :); (q1 (Iff.mpr
     (@RTrop.le g q2 q3) q31) :) :); have q39 := (fun (q36 : q29 = q30) => have q37 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q7 q8) q36) :); have q38 := (@Iff.mpr (q29 ≤ q30) (Tropic.Good q6 true true q9)
     (Tropic.Op.leSub q6 q7 q8) q37 :); (q1 (Iff.mpr (@RTrop.le g q2 q3) q38) :) :); have q40 := (Tropic.Op.impApp _ _ (@Scale.R.gap g q2 q3) (Iff.mpr (Iff.refl (¬q29 = q30)) q39) :); have q42 := (fun (q35 : ¬Tropic.Cmp q6
     (Scale.v g) q11 q9) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 (q29 - q30)) (@Iff.refl _) q40 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q11 17 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 2 q9 17 rfl rfl) (Classical.byContradiction q42) q49 (Tropic.Mag.rootMark q6 (Scale.v g)) :); have q55 := (fun (q27 : Tropic.Promo q6 false q9 q16) => have q34 := (Tropic.Step.cmp_link _ q33 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q27) q32 :); have q51 := (Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q6 q17 2 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q17 8 q16 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q27) q32
     (Tropic.Mag.twoMark q6 (Scale.v g)) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 8 q16 17 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q11 17 rfl rfl) q52 q34 _ (Tropic.Mag.plus _ _ _ _ q50 _ q51) q53 :);
     (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofNotPromo q6 q17 q9 false q16 (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q6 q17 8 q16 17 rfl rfl) q55 :); have q61 := (fun (q59 : Tropic.Good q6 true true q9) =>
     have q60 := (Iff.mpr (@RTrop.le g q2 q3) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q7 q8) q59) :); (q1 q60 :) :); have q63 := (fun (q4 : ¬Tropic.Promo q6 true q9 q10) => have q57 := (Tropic.Lin.ofNotPromo q6 q17 q9 true q10 (Tropic.Pack.spot
     (Nat.pow 17 0)) (Tropic.spot_intro q6 q17 0 q10 17 rfl rfl) q4 :); have q58 := (Tropic.Lin.plus q6 q17 true q9 (Tropic.Pack.spot (Nat.pow 17 8)) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q57 :);
     (Tropic.Lin.finish q6 q17 true q9 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q6 _ 2 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
     (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q58) 0 (@Tropic.checked q6 q17 _ 17 rfl rfl) q61 :) :);
     have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :); have q66 := (Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q6 q17 2 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q10 17 rfl rfl) q64 q32
     (Tropic.Mag.twoMark q6 (Scale.v g)) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q11 17 rfl rfl) q65 (Tropic.Step.cmp_link _ q33 _ _ q64 q32) _
     (Tropic.Mag.plus _ _ _ _ q50 _ q66) q67 :); (Tropic.Mag.finish _ _ q68 :)
   exact Classical.byContradiction q69)

@[simp] theorem read_zero : V.read 0 = 0 := by (set_option backward.isDefEq.respectTransparency false in
                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                let q5 := Scale.R.val V.unit
                                                let q6 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5
                                                let q7 := Tropic.Step.one q4
                                                let q9 := Tropic.Step.zero q4
                                                have q10 := Tropic.Op.scaleMul _ _ _ q6 _ _ (Tropic.Op.divRow q4 q9 q5) (Tropic.Op.zeroRow q4)
                                                let q11 := Scale.R.val (Scale.res g (Scale.R.val (rel V 0)))
                                                let q12 := Scale.R.val (rel V 0) - q11
                                                let q13 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (read V 0)) (@Scale.R.val g 0)
                                                let q14 := Tropic.Op.inv q4 q5
                                                let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q7) fun h => q13)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                                  (fun h => q6) fun h => q14) (Tropic.fork q4 5 (fun h => q11) fun h => q9)) }
                                                have q16 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q15 3 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q14 11 rfl rfl) _ _ q10
                                                have q17 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                have q19 := fun (q8 : ¬Tropic.Good q4 false false q6) => Tropic.Lin.finish q4 q15 false q6 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q4 _ 3 q6 11 rfl rfl) (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 0)))) q17 0
                                                  (@Tropic.checked q4 q15 _ 11 rfl rfl) q8
                                                have q21 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v g) q6 q7) => Tropic.Step.cmp_z _ _ _ _ q2 (Classical.byContradiction q19)
                                                have q22 := Tropic.Op.impApp _ _ (@Scale.res_approx g (Scale.R.val (rel V 0))) (Classical.byContradiction q21)
                                                have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q7 q12) (@Iff.refl _) q22
                                                let q25 := Tropic.Step.two q4
                                                have q26 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzPlus q4 q15 _ q16 _ (@Tropic.Lin.radd q4 q15 q12 _ (@Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) q11 _
                                                  (Tropic.spot_intro q4 q15 5 q11 11 rfl rfl) q6 _ (Tropic.spot_intro q4 q15 3 q6 11 rfl rfl) (@Tropic.Op.subRow q4 q6 q11)))
                                                have q41 := fun (q37 : Tropic.Good q4 false false q5) => have q38 := (Iff.mpr (Tropic.Step.inv_good q4 q5 q14 rfl false false) q37 :); have q39 := (Iff.mp
                                                  (Tropic.Step.inv_good q4 q5 q14 rfl true true) (Tropic.Step.of_zero _ _ true q38) :);
                                                  (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q9 q5) (Iff.mp (@RTrop.lt G 0 V.unit) (@pos G κ C g V)) q39 :)
                                                have q42 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q7 (@Scale.R.mod G V.unit) q41
                                                have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q12 _ (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) q11 _
                                                  (Tropic.spot_intro q4 q15 5 q11 11 rfl rfl) q6 _ (Tropic.spot_intro q4 q15 3 q6 11 rfl rfl) (@Tropic.Op.subRow q4 q6 q11)))
                                                have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q13 _ (Tropic.spot_intro q4 q15 2 q13 11 rfl rfl) q9 _
                                                  (@Tropic.spot_intro q4 q15 6 q9 11 rfl rfl) q11 _ (Tropic.spot_intro q4 q15 5 q11 11 rfl rfl) (@Tropic.Op.subRow q4 q11 q9))) _ q45
                                                have q47 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q4 q15 6 q9 11 rfl rfl) rfl
                                                have q56 := fun (q1 : ¬read V 0 = 0) => have q30 := (fun (q29 : Tropic.Good q4 false false q11) => q1 (@Iff.mpr _ _ (@RTrop.eq g _ _) q29) :); have q32 := (fun
                                                  (q24 : ¬Tropic.Cmp q4 q25 q11 q12) => have q27 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) q24 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ q26
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q27 :); (Tropic.Lin.finish q4 q15 false q11 false (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q4 q15 5 q11 11 rfl rfl)
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 0)))
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 11 0)))) q28 0 (@Tropic.checked q4 q15 _ 11 rfl rfl) q30 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q30 :); have q36 := (fun
                                                  (q34 : ¬Tropic.Cmp q4 (Scale.v g) q7 q13) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q13) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap g _ _) (@Iff.mpr _ _ (@Iff.refl _) q30)) (@Iff.mpr _ _
                                                  (@Iff.refl _) q34) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q13 11 rfl rfl) (Classical.byContradiction q36) q42
                                                  (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q42 :); have q53 := (fun (q44 : ¬Tropic.Cmp q4 q25 q13 q12) =>
                                                  have q48 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) q44 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 6)) q47
                                                  (Tropic.Pack.spot (Nat.pow 11 0)) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q46) _ q49 :); (Tropic.Lin.finish q4 q15 false q13 true (Tropic.Pack.spot
                                                  (Nat.pow 11 2)) (Tropic.spot_intro q4 q15 2 q13 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                  (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 11 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                  (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 0)))) q50 0
                                                  (@Tropic.checked q4 q15 _ 11 rfl rfl) q51 :) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q13 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl)
                                                  (Classical.byContradiction q53) q51 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
                                                  (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q23 q33 _ (Tropic.Mag.plus _ _ _ _ q43 _ q54) (@Tropic.checked q4 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :)
                                                exact Classical.byContradiction q56)

theorem read_eq_zero {x} (m : V.Small x) : V.read x = 0 ↔ V.Tiny x := by (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 := read V x
                                                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                          let q8 := Tropic.Step.two q7
                                                                          let q9 := Scale.R.val V.unit
                                                                          let q10 := Scale.R.val x / q9
                                                                          let q11 := Scale.R.val (Scale.res g (Scale.R.val (rel V x)))
                                                                          let q12 := Scale.R.val (rel V x) - q11
                                                                          let q13 := Tropic.Step.one q7
                                                                          let q14 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q2) (@Scale.R.val g 0)
                                                                          let q15 := Tropic.Step.zero q7
                                                                          let q16 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q13) fun h => q14))
                                                                                                             (Tropic.fork q7 3 (fun h => q12) (Tropic.fork q7 4 (fun h => q11) fun h => q15)) }
                                                                          let q26 := Tropic.Op.inv q7 q9
                                                                          have q30 := fun (q25 : Tropic.Good q7 false false q9) => have q27 := (Iff.mpr (Tropic.Step.inv_good q7 q9 q26 rfl false false) q25 :); have q28 := (Iff.mp
                                                                            (Tropic.Step.inv_good q7 q9 q26 rfl true true) (Tropic.Step.of_zero _ _ true q27) :);
                                                                            (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q15 q9) (Iff.mp (@RTrop.lt G 0 V.unit)
                                                                               (@pos G κ C g V)) q28 :)
                                                                          have q31 := Tropic.Step.cmp_link q7 (Scale.v G) q9 q13 (@Scale.R.mod G V.unit) q30
                                                                          have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q14 _ (Tropic.spot_intro q7 q16 2 q14 11 rfl rfl) q15 _
                                                                            (@Tropic.spot_intro q7 q16 5 q15 11 rfl rfl) q11 _ (Tropic.spot_intro q7 q16 4 q11 11 rfl rfl) (@Tropic.Op.subRow q7 q11 q15))) _ (@Tropic.Lin.rzNeg q7 q16 _
                                                                            (@Tropic.Lin.radd q7 q16 q12 _ (Tropic.spot_intro q7 q16 3 q12 11 rfl rfl) q11 _ (Tropic.spot_intro q7 q16 4 q11 11 rfl rfl) q10 _
                                                                            (@Tropic.spot_intro q7 q16 0 q10 11 rfl rfl) (@Tropic.Op.subRow q7 q10 q11)))
                                                                          have q42 := Tropic.Lin.ofGood _ _ false q14 false _ _ (Tropic.spot_intro q7 q16 5 q15 11 rfl rfl) rfl
                                                                          have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q14 _ q41) (Tropic.Pack.spot (Nat.pow 11 5)) q42
                                                                          have q47 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (Scale.R.val q2) (@Scale.R.val g 0)))
                                                                          have q75 := fun (q1 : ¬(q2 = 0 ↔ Tiny V x)) => have q37 := (fun (q4 : q2 = 0) => have q17 := (@Iff.mp _ (Tropic.Good q7 false false q11) (@RTrop.eq g q2 0) q4 :);
                                                                            have q18 := (Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q7 q16 4 q11 11 rfl rfl) q17 :); have q24 := (fun (q22 : ¬Tropic.Cmp q7
                                                                            (Scale.v g) q13 q10) => have q23 := (Tropic.Op.iffPos _ (Tiny V x) (@Iff.mpr _ _ (@RTrop.eq g q2 0) q17) (@Iff.mpr _ _ (@Iff.refl _) q22) :); (q1 q23 :) :);
                                                                            have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q31 :); have q34 := (fun (q5 : ¬Tropic.Cmp q7 q8 q10 q12) =>
                                                                            have q19 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q16 3 q12 11 rfl rfl) q5 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 11 4))) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q19 :); have q21 := (Tropic.Lin.plus _ _ _ _ _
                                                                            (@Tropic.Lin.ofZero q7 _ _ q10 _ (@Tropic.Lin.radd q7 _ q12 _ (@Tropic.spot_intro q7 _ 3 q12 11 rfl rfl) q11 _ (@Tropic.spot_intro q7 _ 4 q11 11 rfl rfl) q10 _
                                                                            (@Tropic.spot_intro q7 _ 0 q10 11 rfl rfl) (@Tropic.Op.subRow q7 q10 q11))) _ q20 :); (Tropic.Lin.finish q7 q16 false q10 true (Tropic.Pack.spot (Nat.pow 11 0))
                                                                            (@Tropic.spot_intro q7 _ 0 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                            (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 11 3))))) q21 0 (@Tropic.checked q7 q16 _ 11 rfl rfl) q32 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
                                                                            (Classical.byContradiction q34) q32 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) _ _
                                                                            (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g _) m)) q35 _ (@Tropic.Mag.plus q7 q16 _ _
                                                                            (@Tropic.Mag.weak q7 q16 _ _ q13 _ (@Tropic.spot_intro q7 q16 1 q13 11 rfl rfl) q10 _ (@Tropic.spot_intro q7 q16 0 q10 11 rfl rfl)
                                                                            (Classical.byContradiction q24) q31 (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 q16 _ q8 q10 _ (@Tropic.spot_intro q7 q16 0 q10 11 rfl rfl) q12 _
                                                                            (Tropic.spot_intro q7 q16 3 q12 11 rfl rfl) (Classical.byContradiction q34) q32 (@Tropic.Mag.twoMark q7 _))) (@Tropic.checked q7 q16 _ 11 rfl rfl) :);
                                                                            (Tropic.Mag.finish _ _ q36 :) :); have q38 := (fun (q3 : ¬¬Grow (Scale.v g) 1 (Scale.R.val (rel V x))) => q1 (Tropic.Op.iffNeg _ (Tiny V x) q37 q3) :);
                                                                            have q39 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v g) q13 q10) (@Iff.refl _) (Classical.byContradiction q38) :); have q62 := (fun
                                                                            (q48 : Tropic.Good q7 false false q11) => have q50 := (Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q7 q16 4 q11 11 rfl rfl) q48 :); have q56 := (fun
                                                                            (q54 : ¬Tropic.Cmp q7 (Scale.v g) q13 q10) => have q55 := (Tropic.Op.iffPos _ (Tiny V x) (@Iff.mpr _ _ (@RTrop.eq g q2 0) q48) (@Iff.mpr _ _ (@Iff.refl _) q54) :);
                                                                            (q1 q55 :) :); have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q31 :); have q59 := (fun (q49 : ¬Tropic.Cmp q7 q8 q10 q12) =>
                                                                            have q51 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q16 3 q12 11 rfl rfl) q49 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 11 4))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _
                                                                            (@Tropic.Lin.ofZero q7 q16 _ q10 _ (@Tropic.Lin.radd q7 q16 q12 _ (Tropic.spot_intro q7 q16 3 q12 11 rfl rfl) q11 _
                                                                            (Tropic.spot_intro q7 q16 4 q11 11 rfl rfl) q10 _ (Tropic.spot_intro q7 q16 0 q10 11 rfl rfl) (@Tropic.Op.subRow q7 q10 q11))) _ q52 :);
                                                                            (Tropic.Lin.finish q7 q16 false q10 true (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q7 q16 0 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q53 0 (@Tropic.checked q7 q16 _ 11 rfl rfl) q57 :) :);
                                                                            have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q57 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                            (Tropic.spot_intro q7 q16 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q13 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                                            (@Scale.res_approx g _) m)) q60 _ (@Tropic.Mag.plus q7 q16 _ _ (@Tropic.Mag.weak q7 q16 _ _ q13 _ (Tropic.spot_intro q7 q16 1 q13 11 rfl rfl) q10 _
                                                                            (Tropic.spot_intro q7 q16 0 q10 11 rfl rfl) (Classical.byContradiction q56) q31 (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 q16 _ q8 q10 _
                                                                            (Tropic.spot_intro q7 q16 0 q10 11 rfl rfl) q12 _ (Tropic.spot_intro q7 q16 3 q12 11 rfl rfl) (Classical.byContradiction q59) q57 (@Tropic.Mag.twoMark q7 _)))
                                                                            (@Tropic.checked q7 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :); have q63 := (@Iff.mpr _ (¬Tropic.Good q7 false false q11) q47 q62 :); have q65 := (fun
                                                                            (q46 : ¬Tropic.Cmp q7 (Scale.v g) q13 q14) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q14) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.R.gap g q2 0) q63) (@Iff.mpr _ _
                                                                            (@Iff.refl _) q46) :); have q66 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q31 :); have q68 := (fun (q45 : Tropic.Cmp q7 q8 q14 q12) =>
                                                                            have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q13 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                            (@Tropic.Op.impApp _ _ (@Scale.res_approx g _) m)) (Tropic.Step.cmp_link _ _ _ _ q45 q66) _ (@Tropic.Mag.plus q7 q16 _ _ (@Tropic.Mag.weak q7 q16 _ _ q13 _
                                                                            (Tropic.spot_intro q7 q16 1 q13 11 rfl rfl) q14 _ (Tropic.spot_intro q7 q16 2 q14 11 rfl rfl) (Classical.byContradiction q65) q31 (@Tropic.Mag.rootMark q7 _)) _
                                                                            (@Tropic.Mag.weak q7 q16 _ q8 q14 _ (Tropic.spot_intro q7 q16 2 q14 11 rfl rfl) q12 _ (Tropic.spot_intro q7 q16 3 q12 11 rfl rfl) q45 q66
                                                                            (@Tropic.Mag.twoMark q7 _))) (@Tropic.checked q7 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                            (Tropic.spot_intro q7 q16 3 q12 11 rfl rfl) q68 :); have q72 := (fun (q40 : ¬Tropic.Cmp q7 q8 q14 q10) => have q44 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                            (Tropic.spot_intro q7 q16 0 q10 11 rfl rfl) q40 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q44 (Tropic.Pack.spot
                                                                            (Nat.pow 11 3)) q69 :); (Tropic.Lin.finish q7 q16 false q14 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q7 q16 2 q14 11 rfl rfl) (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 5)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                            (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q70) 0 (@Tropic.checked q7 q16 _ 11 rfl rfl) q66 :) :);
                                                                            have q73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q66 :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                            (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q39 q73 _ (@Tropic.Mag.plus q7 q16 _ _ (@Tropic.Mag.weak q7 q16 _ _ q13 _
                                                                            (Tropic.spot_intro q7 q16 1 q13 11 rfl rfl) q14 _ (Tropic.spot_intro q7 q16 2 q14 11 rfl rfl) (Classical.byContradiction q65) q31 (@Tropic.Mag.rootMark q7 _)) _
                                                                            (@Tropic.Mag.weak q7 q16 _ q8 q14 _ (Tropic.spot_intro q7 q16 2 q14 11 rfl rfl) q10 _ (Tropic.spot_intro q7 q16 0 q10 11 rfl rfl)
                                                                            (Classical.byContradiction q72) q66 (@Tropic.Mag.twoMark q7 _))) (@Tropic.checked q7 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :)
                                                                          exact Classical.byContradiction q75)

theorem read_eq {x y} (m : V.Small x) (n : V.Small y) :
    V.read x = V.read y ↔ V.Tiny (x-y) := by
  rw [← sub_eq_zero,← V.read_sub m n,V.read_eq_zero (by (set_option backward.isDefEq.respectTransparency false in
                                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                         let q5 := Scale.R.val V.unit
                                                         let q6 := Tropic.Op.inv q4 q5
                                                         have q10 := fun (q2 : Tropic.Good q4 false false q5) => have q7 := (Iff.mpr (Tropic.Step.inv_good q4 q5 q6 rfl false false) q2 :); have q8 := (Iff.mp
                                                           (Tropic.Step.inv_good q4 q5 q6 rfl true true) (Tropic.Step.of_zero _ _ true q7) :);
                                                           (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (Iff.mp (@RTrop.lt G 0 V.unit)
                                                              (@pos G κ C g V)) q8 :)
                                                         let q11 := Tropic.Step.one q4
                                                         have q12 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q11 (@Scale.R.mod G V.unit) q10
                                                         let q14 := Tropic.Step.two q4
                                                         let q15 := Scale.R.val x - Scale.R.val y
                                                         have q16 := Tropic.Op.subRow q4 (Scale.R.val x) (Scale.R.val y)
                                                         let q17 := Scale.R.val (x - y) / q5
                                                         let q18 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q17) (Tropic.fork q4 2 (fun h => q15) fun h => q6))
                                                                                            (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.R.val y) fun h => Scale.R.val y / q5) (Tropic.fork q4 6 (fun h => Scale.R.val x) fun h =>
                                                           Scale.R.val x / q5)) }
                                                         have q19 := Tropic.spot_intro q4 q18 4 (Scale.R.val y) 13 rfl rfl
                                                         have q20 := Tropic.spot_intro q4 q18 6 (Scale.R.val x) 13 rfl rfl
                                                         have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q18 2 q15 13 rfl rfl) _ _ q19 _ _ q20 q16
                                                         have q22 := Tropic.Lin.ofZero _ _ false q15 _ (Tropic.Lin.rzNeg _ _ _ q21)
                                                         have q24 := Tropic.spot_intro q4 q18 7 (Scale.R.val x / q5) 13 rfl rfl
                                                         have q30 := fun (q28 : Tropic.Good q4 false false q6) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4
                                                           (Tropic.Step.zero q4) q5) (Iff.mp (@RTrop.lt G 0 V.unit) (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q5 q6 rfl true true) (@Tropic.Step.of_zero q4 q6 _ q28))
                                                         have q38 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                                                         have q46 := Tropic.spot_intro q4 q18 5 (Scale.R.val y / q5) 13 rfl rfl
                                                         have q52 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                                                         have q54 := fun (q1 : ¬Small V (x - y)) => have q27 := (fun (q25 : Tropic.Good q4 false false q15) => have q26 := (Tropic.Step.prod_left q4 q15 q6 q17
                                                           (Tropic.Op.divRow q4 q15 q5) q25 :); (Tropic.Step.cmp_z q4 (Scale.v g) q17 q11 q1 q26 :) :); have q40 := (fun (q23 : Tropic.Cmp q4 q14 q15 (Scale.R.val x)) =>
                                                           have q31 := (Tropic.Step.prod_nz q4 (Scale.R.val x) q6 (Scale.R.val x / q5) (Tropic.Op.divRow q4 (Scale.R.val x) q5) (Tropic.Step.cmp_link _ _ _ _ q23 q27) q30 :);
                                                           have q32 := (Tropic.Mag.ofMul _ _ _ _ q20 _ _ (Tropic.spot_intro q4 q18 3 q6 13 rfl rfl) _ _ q24 (Tropic.Op.divRow q4 (Scale.R.val x) q5) q31 :); have q33 := (Tropic.Mag.ofUnit _ _
                                                           (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q32) :); have q34 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q18 _ _ (@Tropic.Mag.ofMul q4 q18 q15 _
                                                           (Tropic.spot_intro q4 q18 2 q15 13 rfl rfl) q6 _ (@Tropic.spot_intro q4 q18 3 q6 13 rfl rfl) q17 _ (Tropic.spot_intro q4 q18 1 q17 13 rfl rfl) (@Tropic.Op.divRow q4 q15 q5)
                                                           (@Tropic.Step.cmp_z q4 _ q17 q11 q1))) _ q33 :); have q35 := (Tropic.Mag.weak q4 q18 (Scale.v g) (Scale.v g) (Scale.R.val x / q5) (Tropic.Pack.spot (Nat.pow 13 7)) q24 q11
                                                           (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q4 q18 0 q11 13 rfl rfl) m q31 (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q4 q18 2 q15 13 rfl rfl) _ _ q20 q23 q27 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q37 := (Tropic.Mag.plus q4 q18 (Scale.v g) (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) q35 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 13 2)))) q36 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q17 13 rfl rfl) q1 q12 _
                                                           (Tropic.Mag.plus _ _ _ _ q34 _ q37) q38 :); (Tropic.Mag.finish _ _ q39 :) :); have q43 := (fun (q13 : ¬Tropic.Cmp q4 q14 q15 (Scale.R.val y)) =>
                                                           have q41 := (Tropic.Lin.plus q4 q18 false q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q20 q40) (Tropic.Pack.spot
                                                           (Nat.pow 13 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q19 q13) :); (Tropic.Lin.finish q4 q18 false q15 true (Tropic.Pack.spot (Nat.pow 13 2))
                                                           (@Tropic.spot_intro q4 _ 2 q15 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                                           (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 4))))
                                                           (Tropic.Lin.plus _ _ _ _ _ q22 _ q41) 0 (@Tropic.checked q4 q18 _ 13 rfl rfl) q27 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q27 :);
                                                           have q45 := (Tropic.Step.prod_nz _ (Scale.R.val y) _ (Scale.R.val y / q5) (Tropic.Op.divRow q4 (Scale.R.val y) q5) q44 q30 :); have q47 := (Tropic.Mag.ofMul _ _ _ _ q19 _ _
                                                           (Tropic.spot_intro q4 q18 3 q6 13 rfl rfl) _ _ q46 (Tropic.Op.divRow q4 (Scale.R.val y) q5) q45 :); have q48 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _
                                                           (Tropic.Mag.negUnit _ _ _ q47) :); have q49 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q18 2 q15 13 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q6 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q4 q18 1 q17 13 rfl rfl) (Tropic.Op.divRow q4 q15 q5) (Tropic.Step.cmp_z q4 (Scale.v g) q17 q11 q1) :); have q50 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q49 :);
                                                           have q51 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q48) _ (@Tropic.Mag.plus q4 q18 _ _ (@Tropic.Mag.weak q4 q18 _ _ _ _ q46 q11 _
                                                           (Tropic.spot_intro q4 q18 0 q11 13 rfl rfl) n q45 (Tropic.Mag.rootMark q4 (Scale.v g))) _ (@Tropic.Mag.weak q4 q18 _ q14 q15 _ (Tropic.spot_intro q4 q18 2 q15 13 rfl rfl) _ _ q19
                                                           (Classical.byContradiction q43) q27 (Tropic.Mag.twoMark q4 (Scale.v g)))) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q11 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q4 q18 1 q17 13 rfl rfl) q1 q12 _ q51 q52 :); (Tropic.Mag.finish _ _ q53 :)
                                                         exact Classical.byContradiction q54))]

include V in
theorem up {a : ℝˢ} (m : g.Mod a) : G.Mod a := by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                   let q4 := Tropic.Step.one q3
                                                   let q6 := Tropic.Step.cost q3 (Scale.v g)
                                                   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q8 := Tropic.Op.sub q3 2 (Scale.v g)
                                                   let q9 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => a)
                                                     (Tropic.fork q3 4 (fun h => 2) fun h => q8)) }
                                                   have q10 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl)
                                                   have q11 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q10)
                                                   have q13 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 q9 _ (@Tropic.Lin.rscale q3 q9 _ _ (@Tropic.spot_intro q3 q9 4 _ 11 rfl rfl) q4 _
                                                     (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 q9 q8 _ (@Tropic.spot_intro q3 q9 5 q8 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2
                                                     (Scale.v g) 11 rfl rfl) _ _ (@Tropic.spot_intro q3 q9 4 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                                   have q15 := @Iff.mp _ (Tropic.Good q3 true true q8) (Tropic.Op.leSub q3 2 (Scale.v g)) (Scale.two_le g)
                                                   have q16 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q9 5 q8 11 rfl rfl) q15
                                                   have q19 := fun (q12 : ¬Tropic.Promo q3 true q4 (Scale.v g)) => have q14 := (Tropic.Lin.ofNotPromo q3 q9 q4 true (Scale.v g) (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q9 2
                                                     (Scale.v g) 11 rfl rfl) q12 :); have q17 := (Tropic.Lin.plus q3 q9 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q14 (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 11 5))) q16 :); (Tropic.Lin.finish q3 q9 true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                                                 (Tropic.Lin.plus _ _ _ _ _ q13 _ q17) 1 (@Tropic.checked q3 q9 _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                   have q20 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q19)
                                                   let q21 := Tropic.Step.two q3
                                                   have q26 := fun (q24 : Tropic.Good q3 false false q6) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q24)
                                                   have q36 := Tropic.checked q3 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                                   have q38 := fun (q1 : ¬Scale.Mod G a) => have q5 := (Tropic.Step.cmp_link q3 (Scale.v g) a q4 m (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q3 q9 2 (Scale.v g) 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) (@le G κ C g V) (Tropic.Step.cmp_link _ q21 _ _ q20 q5) (Tropic.Mag.rootMark q3
                                                     (Scale.v G)) :); have q31 := (fun (q23 : Tropic.Cmp q3 q21 q6 q4) => have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) q23 q26 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q28 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) _
                                                     (Tropic.Mag.plus _ _ _ _ q11 _ q27) (@Tropic.checked q3 q9 _ 11 rfl rfl) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 3 a 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) m (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1) q28 :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q3 q9 3 a 11 rfl rfl) q1 q5 _ q29 (@Tropic.checked q3 q9 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Mag.weak _ _ _ q21 _ _
                                                     (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 (Scale.v g) 11 rfl rfl) (Tropic.Step.cost_ub _ _ q31) q26 (Tropic.Mag.twoMark q3 (Scale.v G)) :);
                                                     have q33 := (Tropic.Mag.plus _ _ _ _ q11 _ (Tropic.Mag.plus _ _ _ _ q22 _ q32) :); have q34 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) _ q33
                                                     (@Tropic.checked q3 q9 _ 11 rfl rfl) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 3 a 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) m
                                                     (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1) q34 :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q3 q9 3 a 11 rfl rfl) q1 q5 _ q35 q36 :); (Tropic.Mag.finish _ _ q37 :)
                                                   exact Classical.byContradiction q38)

variable {X Y : V.carrier.Flag}

set_option maxHeartbeats 4000000 in
theorem small_pair (hx : X.Fits g) (hy : Y.Fits g) : V.Small (X.pair Y) := by
  obtain ⟨_,n,m,x,y⟩ := hx.both hy
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.R.val (Obj.Flag.pair X Y)
   let q5 := Tropic.Op.neg q3 q4
   let q6 := |q4|
   let q7 := Scale.R.val (Obj.dim V.carrier)
   let q8 := Scale.R.val (Scale.res G qi1 ^ 2) * q7
   let q9 := Tropic.Step.one q3
   let q10 := Scale.R.val V.unit
   let q11 := Tropic.Op.inv q3 q10
   let q12 := Scale.R.val (Scale.res G qi1)
   let q13 : (Tropic.Basis q3) := { base := 31, env := Tropic.fork q3 7 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 q6 q5))
                                      (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => q6) fun h => Tropic.Op.sub q3 q6 q4) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q6 q8) fun h => q8))) (Tropic.fork q3 11 (Tropic.fork q3 9
     (Tropic.fork q3 8 (fun h => q9) fun h => q4 / q10) (Tropic.fork q3 10 (fun h => q11) fun h => q12)) (Tropic.fork q3 13 (Tropic.fork q3 12 (fun h => q12 ^ 2) fun h => q7) (Tropic.fork q3 14 (fun h => q7 / q10) (Tropic.fork q3 15
     (fun h => qi1) fun h => qi1 - q12)))) }
   have q14 := Tropic.spot_intro q3 q13 2 (Tropic.Step.zero q3) 31 rfl rfl
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q13 0 q5 31 rfl rfl) _ _ (Tropic.spot_intro q3 q13 1 q4 31 rfl rfl) _ _ q14 (Tropic.Op.negRow q3 q4)
   have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 q13 3 _ 31 rfl rfl) _ _ (Tropic.spot_intro q3 q13 0 q5 31 rfl rfl) _ _ (Tropic.spot_intro q3 q13 4 q6 31 rfl rfl) (Tropic.Op.subRow q3 q6 q5)
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
   have q18 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Lin.ofGood _ _ false q4 true _ _ q14 rfl)
   let q20 := Tropic.Step.two q3
   have q21 := Tropic.spot_intro q3 q13 16 (qi1 - q12) 31 rfl rfl
   have q27 := fun (q23 : Tropic.Good q3 false false q10) => have q24 := (Iff.mpr (Tropic.Step.inv_good q3 q10 q11 rfl false false) q23 :); have q25 := (Iff.mp (Tropic.Step.inv_good q3 q10 q11 rfl true true)
     (Tropic.Step.of_zero _ _ true q24) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q10) (¬Tropic.Good q3 true true q10) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q10) (Iff.mp (@RTrop.lt G 0 V.unit)
                                               (@pos G κ C g V)) q25 :)
   have q28 := Tropic.Step.cmp_link q3 (Scale.v G) q10 q9 (@Scale.R.mod G V.unit) q27
   have q29 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Scale.v G) (Scale.v g))
   have q40 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.radd q3 q13 _ _ q21 q12 _ (Tropic.spot_intro q3 q13 11 q12 31 rfl rfl) qi1 _ (Tropic.spot_intro q3 q13 15 qi1 31 rfl rfl)
     (@Tropic.Op.subRow q3 qi1 q12)))
   have q42 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q13 8 q9 31 rfl rfl)
   have q43 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q42)
   have q45 := Tropic.spot_intro q3 q13 12 (q12 ^ 2 :) 31 rfl rfl
   have q49 := @Iff.mp (Scale.R.val |Obj.Flag.pair X Y| ≤ Scale.R.val (Scale.res G qi1 ^ 2 * Obj.dim V.carrier) :) (Tropic.Good q3 true true (Tropic.Op.sub q3 q6 q8)) (Tropic.Op.leSub q3 q6 q8) (@Iff.mp _ _ (@RTrop.le G _ _)
     (@Obj.Flag.box.pair_bound G κ C _ X Y qi1 x y n (@up G g κ C V qi1 m)))
   have q50 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q3 q13 6 _ 31 rfl rfl) q49
   have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.radd q3 q13 _ _ (@Tropic.spot_intro q3 q13 5 _ 31 rfl rfl) q4 _ (Tropic.spot_intro q3 q13 1 q4 31 rfl rfl) q6 _ (Tropic.spot_intro q3 q13 4 q6 31 rfl rfl)
     (@Tropic.Op.subRow q3 q6 q4))) _ (@Tropic.Lin.rzNeg q3 q13 _ q16)
   have q60 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q59)
   have q61 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
   have q62 := Tropic.Lin.plus _ _ _ _ _ q60 (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q14 q61)
   have q63 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q3 q13 5 _ 31 rfl rfl) (Tropic.Op.maxX q3 q4 q5)
   have q64 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q3 q13 3 _ 31 rfl rfl) (Tropic.Op.maxY q3 q4 q5)
   have q65 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 5)) q63 (Tropic.Pack.spot (Nat.pow 31 3)) q64
   have q67 := fun (q58 : ¬Tropic.Good q3 true false q6) => Tropic.Lin.finish q3 q13 true q6 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q3 q13 4 q6 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
     (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))))) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 3))))
     (Tropic.Lin.plus _ _ _ _ _ q62 _ q65) 1 (@Tropic.checked q3 q13 _ 31 rfl rfl) q58
   have q83 := fun (q81 : Tropic.Good q3 false false q11) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q10) (¬Tropic.Good q3 true true q10) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q10) (Iff.mp (@RTrop.lt G 0 V.unit)
     (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q3 q10 q11 rfl true true) (@Tropic.Step.of_zero q3 q11 _ q81))
   have q109 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Scale.v G) (Scale.v g))
   have q119 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.radd q3 q13 _ _ (@Tropic.spot_intro q3 q13 5 _ 31 rfl rfl) q4 _ (Tropic.spot_intro q3 q13 1 q4 31 rfl rfl) q6 _
     (Tropic.spot_intro q3 q13 4 q6 31 rfl rfl) (@Tropic.Op.subRow q3 q6 q4)))
   have q131 := fun (q1 : ¬Small V (Obj.Flag.pair X Y)) => have q32 := (Tropic.Step.cmp_z q3 (Scale.v g) (q4 / q10) q9 q1 :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q13 9 (q4 / q10) 31 rfl rfl) _ _
     (Tropic.spot_intro q3 q13 8 q9 31 rfl rfl) (@Scale.R.mod G (Obj.Flag.pair X Y / V.unit)) q32 (Tropic.Mag.leftMark _ _ _ _ q29) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q13 8 q9 31 rfl rfl) _ _
     (Tropic.spot_intro q3 q13 9 (q4 / q10) 31 rfl rfl) q1 q28 _ q33 (@Tropic.checked q3 q13 _ 31 rfl rfl) :); have q36 := (fun (q22 : ¬Tropic.Cmp q3 (Scale.v G) qi1 q9) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q13 15 qi1 31 rfl rfl) _ _ (Tropic.spot_intro q3 q13 8 q9 31 rfl rfl) m (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.rightMark _ _ _ _ q29) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q3 q13 8 q9 31 rfl rfl) _ _ (Tropic.spot_intro q3 q13 15 qi1 31 rfl rfl) q22 q28 _ q30 (@Tropic.checked q3 q13 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q34) :) :);
     have q37 := (Tropic.Op.impApp _ _ (@Scale.res_approx G qi1) (Classical.byContradiction q36) :); have q38 := (@Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q9 (qi1 - q12)) (@Iff.refl _) q37 :); have q44 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q43 2) _ (@Tropic.Mag.ofUnit q3 q13 _ _ (@Tropic.Mag.ofMul q3 q13 q4 _ (Tropic.spot_intro q3 q13 1 q4 31 rfl rfl) q11 _ (@Tropic.spot_intro q3 q13 10 q11 31 rfl rfl) _ _ (Tropic.spot_intro q3 q13 9
     (q4 / q10) 31 rfl rfl) (@Tropic.Op.divRow q3 q4 q10) q32)) :); have q57 := (fun (q54 : Tropic.Good q3 false false q4) => have q55 := (Tropic.Step.prod_left q3 q4 q11 (q4 / q10) (Tropic.Op.divRow q3 q4 q10) q54 :); (Tropic.Step.cmp_z q3
     (Scale.v g) (q4 / q10) q9 q1 q55 :) :); have q101 := (Tropic.Mag.strong _ _ (Tropic.Mag.join q3 (Scale.v G) (Scale.v g)) _ _ _ (Tropic.spot_intro q3 q13 8 q9 31 rfl rfl) _ _ (Tropic.spot_intro q3 q13 9 (q4 / q10) 31 rfl rfl) q1 q28 :);
     have q115 := (fun (q19 : Tropic.Cmp q3 q20 q4 q6) => have q69 := (fun (q53 : Tropic.Good q3 true true q6) => have q68 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q67) q53 :);
     (Tropic.Step.cmp_link _ _ _ _ q19 q57 q68 :) :); have q71 := (fun (q47 : ¬Tropic.Promo q3 true q6 q8) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q13 7 q8 31 rfl rfl) q47 :);
     have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q13 _ q6 _
     (@Tropic.Lin.radd q3 q13 _ _ (@Tropic.spot_intro q3 q13 6 _ 31 rfl rfl) q8 _ (@Tropic.spot_intro q3 q13 7 q8 31 rfl rfl) q6 _ (Tropic.spot_intro q3 q13 4 q6 31 rfl rfl) (@Tropic.Op.subRow q3 q6 q8))) _ q51 :);
     (Tropic.Lin.finish q3 q13 true q6 true (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q3 q13 4 q6 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot
     (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) q52 0
     (@Tropic.checked q3 q13 _ 31 rfl rfl) q69 :) :); have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :); have q75 := (fun (q46 : Tropic.Good q3 false false q12) => have q73 := (Tropic.Step.prod_left q3
     (q12 ^ 2 :) q7 q8 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q3 q12 _ 1 rfl) q46) :); (Tropic.Step.cmp_link _ q20 _ _ q72 (Tropic.Step.cmp_link _ _ _ _ q19 q57) q73 :) :); have q76 := (Tropic.Mag.ofPow _ _ _ _
     (Tropic.spot_intro q3 q13 11 q12 31 rfl rfl) _ _ q45 _ rfl q75 :); have q80 := (fun (q77 : Tropic.Good q3 false false q7) => have q78 := (Tropic.Step.prod_right q3 (q12 ^ 2 :) q7 q8 rfl q77 :); (Tropic.Step.cmp_link _ q20 _ _ q72
     (Tropic.Step.cmp_link _ _ _ _ q19 q57) q78 :) :); have q84 := (Tropic.Step.prod_nz q3 q7 q11 (q7 / q10) (Tropic.Op.divRow q3 q7 q10) q80 q83 :); have q85 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q3 q13 13 q7 31 rfl rfl) _ _
     (Tropic.spot_intro q3 q13 10 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q3 q13 14 _ 31 rfl rfl) (Tropic.Op.divRow q3 q7 q10) q84 :); have q86 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q85) :);
     have q87 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q13 _ _ (@Tropic.Mag.ofMul q3 q13 _ _ q45 q7 _ (@Tropic.spot_intro q3 q13 13 q7 31 rfl rfl) q8 _ (Tropic.spot_intro q3 q13 7 q8 31 rfl rfl) rfl
     (@Tropic.Step.cmp_link q3 q20 q6 q8 q72 (Tropic.Step.cmp_link _ _ _ _ q19 q57)))) _ q86 :); have q88 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q76 :); have q89 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q88 _ q87) :);
     have q91 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q3 q13 4 q6 31 rfl rfl) _ _ (Tropic.spot_intro q3 q13 7 q8 31 rfl rfl) q72 (Tropic.Step.cmp_link _ _ _ _ q19 q57) (Tropic.Mag.twoMark q3 (Scale.v g)) :); have q95 := (fun
     (q41 : Tropic.Cmp q3 q20 q12 qi1) => have q90 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 q13 _ _ _ _ (@Tropic.spot_intro q3 q13 14 _ 31 rfl rfl) q9 _ (Tropic.spot_intro q3 q13 8 q9 31 rfl rfl) (@small_dim G g κ C V) q84
     (@Tropic.Mag.rootMark q3 _)) _ (@Tropic.Mag.times q3 q13 _ _ (@Tropic.Mag.weak q3 q13 _ _ qi1 _ (Tropic.spot_intro q3 q13 15 qi1 31 rfl rfl) q9 _ (Tropic.spot_intro q3 q13 8 q9 31 rfl rfl) m
     (@Tropic.Step.cmp_link q3 q20 q12 qi1 q41 q75) (@Tropic.Mag.rootMark q3 _)) 2) :); have q92 := (Tropic.Mag.plus _ _ _ _ q91 _ (@Tropic.Mag.plus q3 q13 _ _ (@Tropic.Mag.times q3 q13 _ _ (@Tropic.Mag.weak q3 q13 _ q20 q12 _
     (Tropic.spot_intro q3 q13 11 q12 31 rfl rfl) qi1 _ (Tropic.spot_intro q3 q13 15 qi1 31 rfl rfl) q41 q75 (Tropic.Mag.twoMark q3 (Scale.v g))) 2) _ (@Tropic.Mag.weak q3 q13 _ q20 q4 _ (Tropic.spot_intro q3 q13 1 q4 31 rfl rfl) q6 _
     (Tropic.spot_intro q3 q13 4 q6 31 rfl rfl) q19 q57 (Tropic.Mag.twoMark q3 (Scale.v g)))) :); have q93 := (Tropic.Mag.plus _ _ _ _ q89 _ (Tropic.Mag.plus _ _ _ _ q90 _ q92) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q3 q13 8 q9 31 rfl rfl) _ _ (Tropic.spot_intro q3 q13 9 (q4 / q10) 31 rfl rfl) q1 q28 _ q93 (@Tropic.checked q3 q13 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q94 :) :);
     have q96 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q13 15 qi1 31 rfl rfl) q95 :); have q99 := (fun (q39 : ¬Tropic.Cmp q3 q20 q12 (qi1 - q12)) => have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 15))) q96 (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q21 q39) :); (Tropic.Lin.finish q3 q13 false q12 true (Tropic.Pack.spot (Nat.pow 31 11))
     (Tropic.spot_intro q3 q13 11 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.spot (Nat.pow 31 16)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q97) 0 (@Tropic.checked q3 q13 _ 31 rfl rfl) q75 :) :);
     have q100 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q75 :); have q102 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q3 (Scale.v G) (Scale.v g)) _ q76 :); have q103 := (Tropic.Step.cmp_link _ q20 _ _ q72
     (Tropic.Step.cmp_link _ _ _ _ q19 q57) :); have q104 := (Tropic.Mag.ofMul _ _ _ _ q45 _ _ (Tropic.spot_intro q3 q13 13 q7 31 rfl rfl) _ _ (Tropic.spot_intro q3 q13 7 q8 31 rfl rfl) rfl q103 :); have q105 := (Tropic.Mag.ofUnit _ _
     (Tropic.Mag.join q3 (Scale.v G) (Scale.v g)) _ q104 :); have q106 := (Tropic.Mag.plus _ _ _ _ q101 _ (Tropic.Mag.plus _ _ _ _ q102 _ q105) :); have q107 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q3 q13 _ _
     (@Tropic.Mag.times q3 q13 _ _ (@Tropic.Mag.ofUnit q3 q13 _ _ (Tropic.Mag.negUnit _ _ _ q42)) 2) _ (@Tropic.Mag.ofUnit q3 q13 _ _ (@Tropic.Mag.ofMul q3 q13 q4 _ (Tropic.spot_intro q3 q13 1 q4 31 rfl rfl) q11 _
     (Tropic.spot_intro q3 q13 10 q11 31 rfl rfl) _ _ (Tropic.spot_intro q3 q13 9 (q4 / q10) 31 rfl rfl) (Tropic.Op.divRow q3 q4 q10) q32))) _ q106 :); have q108 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q13 _ _
     (Tropic.Mag.negUnit _ _ _ q85)) _ (@Tropic.Mag.plus q3 q13 _ _ (@Tropic.Mag.weak q3 q13 _ _ _ _ (@Tropic.spot_intro q3 q13 14 _ 31 rfl rfl) q9 _ (Tropic.spot_intro q3 q13 8 q9 31 rfl rfl) (@small_dim G g κ C V) q84
     (Tropic.Mag.rightMark _ _ _ _ q29)) _ (@Tropic.Mag.strong q3 q13 _ _ _ _ q21 q9 _ (Tropic.spot_intro q3 q13 8 q9 31 rfl rfl) q38 q100)) :); have q110 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q3 q13 4 q6 31 rfl rfl) _ _
     (Tropic.spot_intro q3 q13 7 q8 31 rfl rfl) q72 (Tropic.Step.cmp_link _ _ _ _ q19 q57) q109 :); have q111 := (Tropic.Mag.plus _ _ _ _ q110 _ (@Tropic.Mag.plus q3 q13 _ _ (@Tropic.Mag.times q3 q13 _ _ (@Tropic.Mag.weak q3 q13 _ q20 q12 _
     (Tropic.spot_intro q3 q13 11 q12 31 rfl rfl) _ _ q21 (Classical.byContradiction q99) q75 q109) 2) _ (@Tropic.Mag.weak q3 q13 _ q20 q4 _ (Tropic.spot_intro q3 q13 1 q4 31 rfl rfl) q6 _
     (Tropic.spot_intro q3 q13 4 q6 31 rfl rfl) q19 q57 q109)) :); have q112 := (Tropic.Mag.plus _ _ _ _ q107 _ (Tropic.Mag.plus _ _ _ _ q108 _ q111) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _
     (Tropic.spot_intro q3 q13 8 q9 31 rfl rfl) q38 q100 _ q112 (@Tropic.checked q3 q13 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q113 q34) :) :); have q116 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q3 q13 4 q6 31 rfl rfl) q115 :); have q120 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q13 4 q6 31 rfl rfl) q115 :); have q124 := (fun (q118 : ¬Tropic.Cmp q3 q20 q4 (Tropic.Op.sub q3 q6 q4)) =>
     have q121 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q3 q13 5 _ 31 rfl rfl) q118 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q120 (Tropic.Pack.spot
     (Nat.pow 31 5)) q121 :); (Tropic.Lin.finish q3 q13 false q4 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q3 q13 1 q4 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.spot (Nat.pow 31 5))))
     (Tropic.Lin.plus _ _ _ _ _ q119 _ q122) 0 (@Tropic.checked q3 q13 _ 31 rfl rfl) q57 :) :); have q125 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) q57 :); have q127 := (fun (q117 : Tropic.Cmp q3 q20 q4
     (Tropic.Op.sub q3 q6 q5)) => Tropic.Step.cmp_link _ _ _ _ q117 q57 (Tropic.Op.maxComp q3 q4 q5 q125) :); have q128 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q3 q13 3 _ 31 rfl rfl) q127 :);
     have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 4)) q116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q128 :);
     (Tropic.Lin.finish q3 q13 false q4 true (Tropic.Pack.spot (Nat.pow 31 1)) (@Tropic.spot_intro _ _ 1 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 0)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))))
        (Tropic.Lin.plus _ _ _ _ _ q18 _ q129) 0 (@Tropic.checked q3 q13 _ 31 rfl rfl) q57 :)
   exact Classical.byContradiction q131)

set_option maxHeartbeats 4000000 in
theorem small_d₁ (hx : X.Fits g) (hy : Y.Fits g) : V.Small (X.d₁ Y) := by
  obtain ⟨_,_,m,x,y⟩ := hx.both hy
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.R.val (Obj.Flag.d₁ Y 0)
   let q5 := Scale.R.val (Obj.dim V.carrier)
   let q6 := Scale.R.val (max (Scale.res G qi1) 0) * q5
   let q7 := Tropic.Op.sub q3 q4 q6
   let q8 := Scale.R.val (Obj.Flag.d₁ 0 Y)
   let q9 := Scale.R.val (Obj.Flag.d₁ X 0)
   let q10 := Scale.R.val (Obj.Flag.d₁ X Y)
   let q11 := Tropic.Op.sub q3 q10 (q9 + q8)
   let q12 := Scale.R.val (Scale.res G qi1)
   let q13 := @max (NSA.Obj.El (fixed ℝ)) _ q12 (@Scale.R.val G 0)
   let q14 := Tropic.Step.zero q3
   let q15 := Tropic.Op.sub q3 q13 q14
   let q16 := Tropic.Step.one q3
   let q17 := Scale.R.val V.unit
   let q18 := q10 / q17
   let q19 := Tropic.Op.inv q3 q17
   let q20 := Tropic.Op.sub q3 q13 q12
   let q21 := qi1 - q12
   let q22 : (Tropic.Basis q3) := { base := 23, env := Tropic.fork q3 10 (Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q6) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q8)
                                      fun h => q8))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 q9 q6) (Tropic.fork q3 6 (fun h => q9) fun h => q9 + q8)) (Tropic.fork q3 8 (fun h => q11) (Tropic.fork q3 9 (fun h => q10)
                                      fun h => q15)))) (Tropic.fork q3 15 (Tropic.fork q3 12 (Tropic.fork q3 11 (fun h => q14) fun h => q13) (Tropic.fork q3 13 (fun h => q16) (Tropic.fork q3 14 (fun h => q18) fun h => q19)))
     (Tropic.fork q3 18 (Tropic.fork q3 16 (fun h => q5) (Tropic.fork q3 17 (fun h => q5 / q17) fun h => qi1)) (Tropic.fork q3 19 (fun h => q20) (Tropic.fork q3 20 (fun h => q12) fun h => q21)))) }
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q22 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 2 q4 23 rfl rfl) (Tropic.Op.subRow q3 q4 q6)
   have q24 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 q22 _ _ (@Tropic.spot_intro q3 q22 3 _ 23 rfl rfl) q8 _ (@Tropic.spot_intro q3 q22 4 q8 23 rfl rfl) q4 _ (Tropic.spot_intro q3 q22 2 q4 23 rfl rfl) (@Tropic.Op.subRow q3 q4 q8))
   have q25 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   let q28 := Tropic.Step.two q3
   have q34 := fun (q30 : Tropic.Good q3 false false q17) => have q31 := (Iff.mpr (Tropic.Step.inv_good q3 q17 q19 rfl false false) q30 :); have q32 := (Iff.mp (Tropic.Step.inv_good q3 q17 q19 rfl true true)
     (Tropic.Step.of_zero _ _ true q31) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q17) (¬Tropic.Good q3 true true q17) (Tropic.Op.ltNot q3 q14 q17) (Iff.mp (@RTrop.lt G 0 V.unit) (@pos G κ C g V)) q32 :)
   have q35 := Tropic.Step.cmp_link q3 (Scale.v G) q17 q16 (@Scale.R.mod G V.unit) q34
   let q36 := Tropic.Mag.join q3 (Scale.v G) (Scale.v g)
   have q37 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q3 q36)
   have q40 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q36)
   have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q22 19 q20 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 20 q12 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 12 q13 23 rfl rfl) (Tropic.Op.subRow q3 q13 q12)
   have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q22 _ (@Tropic.Lin.radd q3 q22 q15 _ (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl) q14 _ (@Tropic.spot_intro q3 q22 11 q14 23 rfl rfl) q13 _
     (Tropic.spot_intro q3 q22 12 q13 23 rfl rfl) (@Tropic.Op.subRow q3 q13 q14))) _ (@Tropic.Lin.rzNeg q3 q22 _ (@Tropic.Lin.radd q3 q22 q21 _ (Tropic.spot_intro q3 q22 21 q21 23 rfl rfl) q12 _
     (Tropic.spot_intro q3 q22 20 q12 23 rfl rfl) qi1 _ (Tropic.spot_intro q3 q22 18 qi1 23 rfl rfl) (@Tropic.Op.subRow q3 qi1 q12)))
   have q50 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q49)
   have q51 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q14)
   have q52 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q3 q22 11 q14 23 rfl rfl) q51
   have q53 := Tropic.Lin.plus _ _ _ _ _ q50 (Tropic.Pack.spot (Nat.pow 23 11)) q52
   have q56 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q3 q22 _ (@Tropic.Lin.radd q3 q22 q15 _ (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl) q14 _ (Tropic.spot_intro q3 q22 11 q14 23 rfl rfl) q13 _
     (Tropic.spot_intro q3 q22 12 q13 23 rfl rfl) (@Tropic.Op.subRow q3 q13 q14)))
   have q57 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q3 q22 11 q14 23 rfl rfl) rfl
   have q73 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl)
   have q74 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q73)
   have q81 := fun (q79 : Tropic.Good q3 false false q19) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q17) (¬Tropic.Good q3 true true q17) (Tropic.Op.ltNot q3 q14 q17) (Iff.mp (@RTrop.lt G 0 V.unit) (@pos G κ C g V))
     (@Iff.mp _ _ (Tropic.Step.inv_good q3 q17 q19 rfl true true) (@Tropic.Step.of_zero q3 q19 _ q79))
   have q115 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q22 _ _ (@Tropic.spot_intro q3 q22 5 _ 23 rfl rfl) q6 _ (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl) q9 _ (@Tropic.spot_intro q3 q22 6 q9 23 rfl rfl) (@Tropic.Op.subRow q3 q9 q6)) _
     (@Tropic.Lin.rzPlus q3 q22 _ (@Tropic.Lin.radd q3 q22 q9 _ (@Tropic.spot_intro q3 q22 6 q9 23 rfl rfl) q8 _ (@Tropic.spot_intro q3 q22 4 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q22 7 _ 23 rfl rfl) rfl) _
     (@Tropic.Lin.radd q3 q22 q11 _ (@Tropic.spot_intro q3 q22 8 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q22 7 _ 23 rfl rfl) q10 _ (Tropic.spot_intro q3 q22 9 q10 23 rfl rfl) (@Tropic.Op.subRow q3 q10 _)))
   have q125 := Tropic.checked q3 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 1))) 23 rfl rfl
   let q166 := Scale.R.val (max (Scale.res G qi1) 0 * Obj.dim V.carrier)
   have q167 := @Iff.mp (q9 ≤ q166) (Tropic.Good q3 true true (Tropic.Op.sub q3 q9 q6)) (Tropic.Op.leSub q3 q9 q6) (@Iff.mp _ _ (@RTrop.le G _ _) (@Obj.Flag.box.d₁_zero G κ C _ X qi1 x (@up G g κ C V qi1 m)))
   have q168 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q3 q22 5 _ 23 rfl rfl) q167
   have q170 := @Iff.mp (q10 ≤ Scale.R.val (Obj.Flag.d₁ X 0 + Obj.Flag.d₁ 0 Y)) (Tropic.Good q3 true true q11) (@Tropic.Op.leSub q3 q10 _) (@Iff.mp _ _ (@RTrop.le G _ _) (@Obj.Flag.d₁_triangle G κ C _ X _ Y))
   have q171 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q3 q22 8 q11 23 rfl rfl) q170
   have q175 := @Iff.mp _ (Tropic.Good q3 true false q10) (@RTrop.le G 0 (Obj.Flag.d₁ X Y)) (@Obj.Flag.d₁_nonneg G κ C V.carrier X Y)
   have q186 := @Iff.mp (q4 ≤ q166) (Tropic.Good q3 true true q7) (Tropic.Op.leSub q3 q4 q6) (@Iff.mp _ _ (@RTrop.le G _ _) (@Obj.Flag.box.d₁_zero G κ C _ Y qi1 y (@up G g κ C V qi1 m)))
   have q187 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q22 0 q7 23 rfl rfl) q186
   have q188 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q4 q8) (@Iff.mp _ _ (@RTrop.eq G _ _) (@Obj.Flag.d₁_comm G κ C _ Y _)))
   have q189 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q3 q22 3 _ 23 rfl rfl) q188
   have q190 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q187 (Tropic.Pack.spot (Nat.pow 23 3)) q189
   have q193 := fun (q1 : ¬Small V (Obj.Flag.d₁ X Y)) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q22 14 q18 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) (@Scale.R.mod G (Obj.Flag.d₁ X Y / V.unit))
     (Tropic.Step.cmp_z q3 (Scale.v g) q18 q16 q1) q40 :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 14 q18 23 rfl rfl) q1 q35 _ q41
     (@Tropic.checked q3 q22 _ 23 rfl rfl) :); have q44 := (fun (q29 : ¬Tropic.Cmp q3 (Scale.v G) qi1 q16) => have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q22 18 qi1 23 rfl rfl) _ _
     (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) m (Tropic.Step.cmp_z _ _ _ _ q29) q37 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) _ _
     (Tropic.spot_intro q3 q22 18 qi1 23 rfl rfl) q29 q35 _ q38 (@Tropic.checked q3 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q42) :) :); have q45 := (Tropic.Op.impApp _ _ (@Scale.res_approx G qi1)
     (Classical.byContradiction q44) :); have q46 := (@Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q16 q21) (@Iff.refl _) q45 :); have q63 := (fun (q61 : Tropic.Good q3 false false q10) => have q62 := (Tropic.Step.prod_left q3 q10 q19 q18
     (Tropic.Op.divRow q3 q10 q17) q61 :); (Tropic.Step.cmp_z q3 (Scale.v g) q18 q16 q1 q62 :) :); have q75 := (Tropic.Mag.plus _ _ _ _ q74 _ (@Tropic.Mag.ofUnit q3 q22 _ _ (@Tropic.Mag.ofMul q3 q22 q10 _
     (Tropic.spot_intro q3 q22 9 q10 23 rfl rfl) q19 _ (@Tropic.spot_intro q3 q22 15 q19 23 rfl rfl) q18 _ (Tropic.spot_intro q3 q22 14 q18 23 rfl rfl) (Tropic.Op.divRow q3 q10 q17) (Tropic.Step.cmp_z q3 (Scale.v g) q18 q16 q1))) :);
     have q105 := (Tropic.Mag.strong _ _ q36 _ _ _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 14 q18 23 rfl rfl) q1 q35 :); have q113 := (fun (q27 : Tropic.Cmp q3 q28 q10 q6) => have q65 := (fun
     (q60 : Tropic.Good q3 false false q13) => Tropic.Step.cmp_link _ _ _ _ q27 q63 (Tropic.Step.prod_left q3 q13 q5 q6 rfl q60) :); have q67 := (fun (q55 : ¬Tropic.Cmp q3 q28 q13 q15) =>
     have q58 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl) q55 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q57 (Tropic.Pack.spot (Nat.pow 23 10)) q58 :);
     (Tropic.Lin.finish q3 q22 false q13 false (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q3 q22 12 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10))
     (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q59) 0
     (@Tropic.checked q3 q22 _ 23 rfl rfl) q65 :) :); have q69 := (fun (q54 : ¬Tropic.Good q3 false false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q65 (Tropic.Op.maxComp q3 q12 q14 q54) :);
     have q70 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q69) :); have q71 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q3 q22 19 q20 23 rfl rfl) q70 :); have q78 := (fun (q76 : Tropic.Good q3 false false q5) =>
     Tropic.Step.cmp_link _ _ _ _ q27 q63 (Tropic.Step.prod_right q3 q13 q5 q6 rfl q76) :); have q82 := (Tropic.Step.prod_nz q3 q5 q19 (q5 / q17) (Tropic.Op.divRow q3 q5 q17) q78 q81 :); have q83 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q3 q22 16 q5 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 15 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q22 17 _ 23 rfl rfl) (Tropic.Op.divRow q3 q5 q17) q82 :); have q84 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _
     (Tropic.Mag.negUnit _ _ _ q83) :); have q85 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q22 _ _ (@Tropic.Mag.ofMul q3 q22 q13 _ (Tropic.spot_intro q3 q22 12 q13 23 rfl rfl) q5 _ (@Tropic.spot_intro q3 q22 16 q5 23 rfl rfl) q6 _
     (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl) rfl (@Tropic.Step.cmp_link q3 q28 q10 q6 q27 q63))) _ q84 :); have q86 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q65 :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q22 9 q10 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl) q27 q63 (Tropic.Mag.twoMark q3 (Scale.v g)) :); have q93 := (fun (q72 : Tropic.Cmp q3 q28 q15 qi1) => have q87 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q22 18 qi1 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) m (Tropic.Step.cmp_link _ _ _ _ q72 q86) (Tropic.Mag.rootMark q3 (Scale.v g)) :); have q88 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q3 q22 _ _ _ _ (@Tropic.spot_intro q3 q22 17 _ 23 rfl rfl) q16 _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) (@small_dim G g κ C V) q82 (@Tropic.Mag.rootMark q3 _)) _ q87 :);
     have q90 := (Tropic.Mag.plus _ _ _ _ q89 _ (@Tropic.Mag.plus q3 q22 _ _ (@Tropic.Mag.weak q3 q22 _ q28 q13 _ (Tropic.spot_intro q3 q22 12 q13 23 rfl rfl) q15 _ (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl)
     (Classical.byContradiction q67) q65 (Tropic.Mag.twoMark q3 (Scale.v g))) _ (@Tropic.Mag.weak q3 q22 _ q28 q15 _ (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl) qi1 _ (Tropic.spot_intro q3 q22 18 qi1 23 rfl rfl) q72 q86
     (Tropic.Mag.twoMark q3 (Scale.v g)))) :); have q91 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q75 _ q85) _ (Tropic.Mag.plus _ _ _ _ q88 _ q90) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 14 q18 23 rfl rfl) q1 q35 _ q91 (@Tropic.checked q3 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q3 q22 18 qi1 23 rfl rfl) q93 :); have q101 := (fun (q98 : Tropic.Good q3 true true q15) => have q99 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q3 q12 q14) q98 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q67) q65 q99 :) :); have q103 := (fun (q47 : ¬Tropic.Promo q3 false q15 q21) => have q95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q22 21 q21 23 rfl rfl) q47 :);
     have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q94 (Tropic.Pack.spot (Nat.pow 23 21)) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 19))) q71 _ q96 :); (Tropic.Lin.finish q3 q22 true q15 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))))) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 18))) (Tropic.Pack.spot (Nat.pow 23 21))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q97) 0 (@Tropic.checked q3 q22 _ 23 rfl rfl) q101 :) :); have q104 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q103) :);
     have q106 := (Tropic.Mag.plus _ _ _ _ q105 _ (@Tropic.Mag.ofUnit q3 q22 q36 _ (@Tropic.Mag.ofMul q3 q22 q13 _ (Tropic.spot_intro q3 q22 12 q13 23 rfl rfl) q5 _ (Tropic.spot_intro q3 q22 16 q5 23 rfl rfl) q6 _
     (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl) rfl (@Tropic.Step.cmp_link q3 q28 q10 q6 q27 q63))) :); have q107 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q3 q22 q36 _ (@Tropic.Mag.ofUnit q3 q22 q36 _ (Tropic.Mag.negUnit _ _ _ q73)) _
     (@Tropic.Mag.ofUnit q3 q22 q36 _ (@Tropic.Mag.ofMul q3 q22 q10 _ (Tropic.spot_intro q3 q22 9 q10 23 rfl rfl) q19 _ (Tropic.spot_intro q3 q22 15 q19 23 rfl rfl) q18 _ (Tropic.spot_intro q3 q22 14 q18 23 rfl rfl)
     (Tropic.Op.divRow q3 q10 q17) (Tropic.Step.cmp_z q3 (Scale.v g) q18 q16 q1)))) _ q106 :); have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q22 9 q10 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl) q27 q63
     (Tropic.Mag.twoMark q3 q36) :); have q109 := (Tropic.Mag.plus _ _ _ _ q108 _ (@Tropic.Mag.plus q3 q22 q36 _ (@Tropic.Mag.weak q3 q22 q36 q28 q13 _ (Tropic.spot_intro q3 q22 12 q13 23 rfl rfl) q15 _
     (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl) (Classical.byContradiction q67) q65 (Tropic.Mag.twoMark q3 q36)) _ (@Tropic.Mag.weak q3 q22 q36 q28 q15 _ (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl) q21 _
     (Tropic.spot_intro q3 q22 21 q21 23 rfl rfl) q104 q86 (Tropic.Mag.twoMark q3 q36))) :); have q110 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q3 q22 q36 _ (@Tropic.Mag.ofUnit q3 q22 q36 _ (Tropic.Mag.negUnit _ _ _ q83)) _
     (@Tropic.Mag.weak q3 q22 q36 _ _ _ (@Tropic.spot_intro q3 q22 17 _ 23 rfl rfl) q16 _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) (@small_dim G g κ C V) q82 q37)) _ q109 :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q3 q22 21 q21 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) q46 (Tropic.Step.cmp_link _ q28 _ _ q104 q86) _ (Tropic.Mag.plus _ _ _ _ q107 _ q110) (@Tropic.checked q3 q22 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q42) :) :); have q163 := (fun (q116 : Tropic.Promo q3 true q10 q6) => have q122 := (fun (q120 : Tropic.Good q3 false false q13) => Tropic.Step.cmp_link _ q28 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q116) q63 (Tropic.Step.prod_left q3 q13 q5 q6 rfl q120) :); have q127 := (fun (q119 : ¬Tropic.Cmp q3 q28 q13 q15) => have q123 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl) q119 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q57 (Tropic.Pack.spot (Nat.pow 23 10)) q123 :); (Tropic.Lin.finish q3 q22 false q13 false (Tropic.Pack.spot
     (Nat.pow 23 12)) (Tropic.spot_intro q3 q22 12 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q124) 0 q125 q122 :) :); have q129 := (fun
     (q118 : ¬Tropic.Good q3 false false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q127) q122 (Tropic.Op.maxComp q3 q12 q14 q118) :); have q130 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q129) :);
     have q131 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q3 q22 19 q20 23 rfl rfl) q130 :); have q135 := (fun (q133 : Tropic.Good q3 false false q5) => Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q116) q63
     (Tropic.Step.prod_right q3 q13 q5 q6 rfl q133) :); have q136 := (Tropic.Step.prod_nz q3 q5 q19 (q5 / q17) (Tropic.Op.divRow q3 q5 q17) q135 q81 :); have q137 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q3 q22 16 q5 23 rfl rfl) _ _
     (Tropic.spot_intro q3 q22 15 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q22 17 _ 23 rfl rfl) (Tropic.Op.divRow q3 q5 q17) q136 :); have q138 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q137) :);
     have q139 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q22 _ _ (@Tropic.Mag.ofMul q3 q22 q13 _ (Tropic.spot_intro q3 q22 12 q13 23 rfl rfl) q5 _ (Tropic.spot_intro q3 q22 16 q5 23 rfl rfl) q6 _
     (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl) rfl (@Tropic.Step.cmp_link q3 q28 q10 q6 (Tropic.Step.promo_cmp _ _ _ _ q116) q63))) _ q138 :); have q140 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q127) q122 :);
     have q146 := (fun (q132 : Tropic.Cmp q3 q28 q15 qi1) => have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q22 18 qi1 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) m (Tropic.Step.cmp_link _ _ _ _ q132 q140)
     (Tropic.Mag.rootMark q3 (Scale.v g)) :); have q142 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 q22 _ _ _ _ (@Tropic.spot_intro q3 q22 17 _ 23 rfl rfl) q16 _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) (@small_dim G g κ C V) q136
     (Tropic.Mag.rootMark q3 (Scale.v g))) _ q141 :); have q143 := (Tropic.Mag.plus _ _ _ _ q142 _ (@Tropic.Mag.plus q3 q22 _ _ (@Tropic.Mag.weak q3 q22 _ q28 q10 _ (Tropic.spot_intro q3 q22 9 q10 23 rfl rfl) q6 _
     (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q116) q63 (Tropic.Mag.twoMark q3 (Scale.v g))) _ (@Tropic.Mag.plus q3 q22 _ _ (@Tropic.Mag.weak q3 q22 _ q28 q13 _
     (Tropic.spot_intro q3 q22 12 q13 23 rfl rfl) q15 _ (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl) (Classical.byContradiction q127) q122 (Tropic.Mag.twoMark q3 (Scale.v g))) _ (@Tropic.Mag.weak q3 q22 _ q28 q15 _
     (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl) qi1 _ (Tropic.spot_intro q3 q22 18 qi1 23 rfl rfl) q132 q140 (Tropic.Mag.twoMark q3 (Scale.v g))))) :); have q144 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q75 _ q139) _ q143 :);
     have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 14 q18 23 rfl rfl) q1 q35 _ q144 (@Tropic.checked q3 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q145 :) :);
     have q147 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q22 18 qi1 23 rfl rfl) q146 :); have q154 := (fun (q151 : Tropic.Good q3 true true q15) => have q152 := (Tropic.Step.sign_zero _ q15
     (Tropic.Op.maxY q3 q12 q14) q151 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q127) q122 q152 :) :); have q156 := (fun (q117 : ¬Tropic.Promo q3 false q15 q21) => have q148 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q3 q22 21 q21 23 rfl rfl) q117 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q147 (Tropic.Pack.spot (Nat.pow 23 21)) q148 :); have q150 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) q131 _ q149 :); (Tropic.Lin.finish q3 q22 true q15 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21))
     (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))))) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.spot (Nat.pow 23 21))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q150) 0 (@Tropic.checked q3 q22 _ 23 rfl rfl) q154 :) :); have q157 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q156) :); have q158 := (Tropic.Mag.plus _ _ _ _ q105 _ (@Tropic.Mag.ofUnit q3 q22 q36 _ (@Tropic.Mag.ofMul q3 q22 q13 _ (Tropic.spot_intro q3 q22 12 q13 23 rfl rfl) q5 _
     (Tropic.spot_intro q3 q22 16 q5 23 rfl rfl) q6 _ (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl) rfl (@Tropic.Step.cmp_link q3 q28 q10 q6 (Tropic.Step.promo_cmp _ _ _ _ q116) q63))) :); have q159 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q3 q22 q36 _ (@Tropic.Mag.ofUnit q3 q22 q36 _ (Tropic.Mag.negUnit _ _ _ q73)) _ (@Tropic.Mag.ofUnit q3 q22 q36 _ (@Tropic.Mag.ofMul q3 q22 q10 _ (Tropic.spot_intro q3 q22 9 q10 23 rfl rfl) q19 _
     (Tropic.spot_intro q3 q22 15 q19 23 rfl rfl) q18 _ (Tropic.spot_intro q3 q22 14 q18 23 rfl rfl) (Tropic.Op.divRow q3 q10 q17) (Tropic.Step.cmp_z q3 (Scale.v g) q18 q16 q1)))) _ q158 :); have q160 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q3 q22 q36 _ (@Tropic.Mag.ofUnit q3 q22 q36 _ (Tropic.Mag.negUnit _ _ _ q137)) _ (@Tropic.Mag.weak q3 q22 q36 _ _ _ (@Tropic.spot_intro q3 q22 17 _ 23 rfl rfl) q16 _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl)
     (@small_dim G g κ C V) q136 q37)) _ (@Tropic.Mag.plus q3 q22 q36 _ (@Tropic.Mag.weak q3 q22 q36 q28 q10 _ (Tropic.spot_intro q3 q22 9 q10 23 rfl rfl) q6 _ (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q116) q63 (Tropic.Mag.twoMark q3 q36)) _ (@Tropic.Mag.plus q3 q22 q36 _ (@Tropic.Mag.weak q3 q22 q36 q28 q13 _ (Tropic.spot_intro q3 q22 12 q13 23 rfl rfl) q15 _
     (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl) (Classical.byContradiction q127) q122 (Tropic.Mag.twoMark q3 q36)) _ (@Tropic.Mag.weak q3 q22 q36 q28 q15 _ (Tropic.spot_intro q3 q22 10 q15 23 rfl rfl) q21 _
     (Tropic.spot_intro q3 q22 21 q21 23 rfl rfl) q157 q140 (Tropic.Mag.twoMark q3 q36)))) :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q22 21 q21 23 rfl rfl) _ _ (Tropic.spot_intro q3 q22 13 q16 23 rfl rfl) q46
     (Tropic.Step.cmp_link _ q28 _ _ q157 q140) _ (Tropic.Mag.plus _ _ _ _ q159 _ q160) (@Tropic.checked q3 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q161 q42) :) :);
     have q164 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl) q163 :); have q165 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q115) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 1))) q164 :); have q177 := (fun (q174 : Tropic.Good q3 true true q10) => have q176 := (Tropic.Step.prod_left q3 q10 q19 q18 (Tropic.Op.divRow q3 q10 q17) (Tropic.Step.sign_zero _ _ q175 q174) :); (Tropic.Step.cmp_z q3
     (Scale.v g) q18 q16 q1 q176 :) :); have q179 := (fun (q114 : ¬Tropic.Promo q3 true q10 q8) => have q169 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q22 4 q8 23 rfl rfl) q114 :); have q172 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q169 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q171 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q168 _ q172 :);
     (Tropic.Lin.finish q3 q22 true q10 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q3 q22 9 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))
     (Tropic.Lin.plus _ _ _ _ _ q165 _ q173) 0 (@Tropic.checked q3 q22 _ 23 rfl rfl) q177 :) :); have q180 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q179) :); have q183 := (fun (q26 : Tropic.Promo q3 true q8 q6) =>
     have q181 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q26) (Tropic.Step.cmp_link _ q28 _ _ q180 q63) :); have q182 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl) _ _
     (Tropic.spot_intro q3 q22 9 q10 23 rfl rfl) q113 q181 _ (@Tropic.Mag.plus q3 q22 q28 _ (@Tropic.Mag.weak q3 q22 q28 q28 q10 _ (Tropic.spot_intro q3 q22 9 q10 23 rfl rfl) q8 _ (Tropic.spot_intro q3 q22 4 q8 23 rfl rfl) q180 q63
     (@Tropic.Mag.rootMark q3 q28)) _ (@Tropic.Mag.weak q3 q22 q28 q28 q8 _ (Tropic.spot_intro q3 q22 4 q8 23 rfl rfl) q6 _ (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q26)
     (Tropic.Step.cmp_link _ q28 _ _ q180 q63) (@Tropic.Mag.rootMark q3 q28))) (@Tropic.checked q3 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q182 :) :); have q184 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q3 q22 1 q6 23 rfl rfl) q183 :); have q185 := (Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q184 :); have q191 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q179) :); (Tropic.Lin.finish q3 q22 true q8 true (Tropic.Pack.spot (Nat.pow 23 4)) (@Tropic.spot_intro _ _ 4 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q185 _ q190) 0 (@Tropic.checked q3 q22 _ 23 rfl rfl) q191 :)
   exact Classical.byContradiction q193)

theorem small_over (hx : X.Fits g) (hy : Y.Fits g) : V.Small (X.over Y) := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val V.unit
   let q6 := Tropic.Op.inv q4 q5
   have q10 := fun (q2 : Tropic.Good q4 false false q5) => have q7 := (Iff.mpr (Tropic.Step.inv_good q4 q5 q6 rfl false false) q2 :); have q8 := (Iff.mp (Tropic.Step.inv_good q4 q5 q6 rfl true true) (Tropic.Step.of_zero _ _ true q7) :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (Iff.mp (@RTrop.lt G 0 V.unit) (@pos G κ C g V)) q8 :)
   let q11 := Tropic.Step.one q4
   have q12 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q11 (@Scale.R.mod G V.unit) q10
   let q13 := Scale.R.val (Obj.Flag.d₁ X Y)
   let q15 := Scale.R.val (Obj.Flag.over X Y)
   let q16 := q15 / q5
   let q17 := Tropic.Op.sub q4 q15 q13
   let q18 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q16) fun h => q15)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q6) fun h => q13) (Tropic.fork q4 5
     (fun h => q13 / q5) fun h => q17)) }
   have q19 := @RTrop.le G (Obj.Flag.over X Y) (Obj.Flag.d₁ X Y)
   have q20 := Iff.mp q19 (@Obj.Flag.over_le_d₁ G κ C V.carrier X Y)
   have q21 := @Iff.mp _ (Tropic.Good q4 true true q17) (Tropic.Op.leSub q4 q15 q13) q20
   have q22 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q18 6 q17 13 rfl rfl) q21
   have q27 := @Iff.mp _ (Tropic.Good q4 true false q15) (@RTrop.le G 0 (Obj.Flag.over X Y)) (@Obj.Flag.over_nonneg G κ C V.carrier X Y)
   have q39 := fun (q37 : Tropic.Good q4 false false q6) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (Iff.mp (@RTrop.lt G 0 V.unit)
     (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q5 q6 rfl true true) (@Tropic.Step.of_zero q4 q6 _ q37))
   have q46 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot
     (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q48 := fun (q1 : ¬Small V (Obj.Flag.over X Y)) => have q29 := (fun (q26 : Tropic.Good q4 true true q15) => have q28 := (Tropic.Step.prod_left q4 q15 q6 q16 (Tropic.Op.divRow q4 q15 q5) (Tropic.Step.sign_zero _ _ q27 q26) :);
     (Tropic.Step.cmp_z q4 (Scale.v g) q16 q11 q1 q28 :) :); have q31 := (fun (q14 : ¬Tropic.Promo q4 true q15 q13) => have q23 := (Tropic.Lin.ofNotPromo q4 q18 q15 true q13 (Tropic.Pack.spot (Nat.pow 13 4))
     (Tropic.spot_intro q4 q18 4 q13 13 rfl rfl) q14 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q22 :);
     have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q15 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 13 rfl rfl) q13 _ (@Tropic.spot_intro q4 _ 4 q13 13 rfl rfl) q15 _
     (@Tropic.spot_intro q4 _ 2 q15 13 rfl rfl) (@Tropic.Op.subRow q4 q15 q13))) _ q24 :); (Tropic.Lin.finish q4 q18 true q15 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q15 13 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q25 0 (@Tropic.checked q4 q18 _ 13 rfl rfl) q29 :) :); have q32 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31) :); have q35 := (fun
     (q33 : Tropic.Good q4 false false q15) => have q34 := (Tropic.Step.prod_left q4 q15 q6 q16 (Tropic.Op.divRow q4 q15 q5) q33 :); (Tropic.Step.cmp_z q4 (Scale.v g) q16 q11 q1 q34 :) :); have q36 := (Tropic.Step.cmp_link _
     (Tropic.Step.two q4) _ _ q32 q35 :); have q40 := (Tropic.Step.prod_nz _ q13 _ (q13 / q5) (Tropic.Op.divRow q4 q13 q5) q36 q39 :); have q41 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q18 4 q13 13 rfl rfl) _ _
     (Tropic.spot_intro q4 q18 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 (q13 / q5) 13 rfl rfl) (Tropic.Op.divRow q4 q13 q5) q40 :); have q42 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q41) :);
     have q43 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q18 2 q15 13 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q16 13 rfl rfl) (Tropic.Op.divRow q4 q15 q5) (Tropic.Step.cmp_z q4
     (Scale.v g) q16 q11 q1) :); have q44 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q42) _ (@Tropic.Mag.plus q4 q18 _ _ (@Tropic.Mag.weak q4 q18 _ _ _ _
     (Tropic.spot_intro q4 q18 5 (q13 / q5) 13 rfl rfl) q11 _ (@Tropic.spot_intro q4 q18 0 q11 13 rfl rfl) (@small_d₁ G g κ C V X Y hx hy) q40 (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 q18 _ _ q15 _
     (Tropic.spot_intro q4 q18 2 q15 13 rfl rfl) q13 _ (Tropic.spot_intro q4 q18 4 q13 13 rfl rfl) q32 q35 (@Tropic.Mag.twoMark q4 _))) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q11 13 rfl rfl) _ _
     (Tropic.spot_intro q4 q18 1 q16 13 rfl rfl) q1 q12 _ q45 q46 :); (Tropic.Mag.finish _ _ q47 :)
   exact Classical.byContradiction q48)

theorem small_tr (hx : X.Fits g) : V.Small X.tr := by
  have k := V.small_pair hx (Obj.Flag.fits_const (ma := G.mod_one) g.mod_one)
  simpa using k

end Chart
end OAI.NumberTheory.RankCircuits.HX
