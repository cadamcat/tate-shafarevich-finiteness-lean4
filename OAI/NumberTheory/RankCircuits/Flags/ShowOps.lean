-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Show

/-!
# Operations on points
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open Obj

variable (V : C.Chart g)
variable {X Y Z T : V.carrier.Flag} {hx : X.Fits g} {hy : Y.Fits g}
  {hz : Z.Fits g} {ht : T.Fits g}

def rep (p : V.Point) := (V.show_surj p).choose

theorem repFits (p) : (V.rep p).Fits g := (V.show_surj p).choose_spec.choose

theorem show_rep (p) : V.showFlag (V.rep p) (V.repFits p) = p :=
  (V.show_surj p).choose_spec.choose_spec

private theorem tiny_rep (X : V.carrier.Flag) (hx : X.Fits g) :
    V.Tiny (X.d₁ (V.rep (V.showFlag X hx))) :=
  V.show_eq.mp (V.show_rep _).symm

@[no_expose] instance : Min V.Point :=
  ⟨fun p q => V.showFlag _ ((V.repFits p).inf (V.repFits q))⟩

private theorem show_inf_mono
    (h : V.showFlag X hx ≤ V.showFlag Y hy)
    (k : V.showFlag Z hz ≤ V.showFlag T ht) :
    V.showFlag _ (hx.inf hz) ≤ V.showFlag _ (hy.inf ht) := by
  rw [V.show_le] at h k ⊢
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Flag.over (X ⊓ Z) (Y ⊓ T)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (Flag.over Z T)
   let q6 := Scale.R.val V.unit
   let q8 := Scale.R.val q2
   let q9 := q5 / q6
   let q10 := Tropic.Step.one q4
   let q11 := Tropic.Op.inv q4 q6
   let q12 := q8 / q6
   let q13 := Scale.R.val (Flag.over X Y)
   let q14 := q13 + q5
   let q15 := Tropic.Op.sub q4 q8 q14
   let q16 := q13 / q6
   let q17 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q10) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3 (fun h => q11) fun h => q12))) (Tropic.fork q4 6
     (Tropic.fork q4 5 (fun h => q5) fun h => q13) (Tropic.fork q4 7 (fun h => q14) (Tropic.fork q4 8 (fun h => q15) fun h => q16))) }
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 6 q13 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 5 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 7 q14 13 rfl rfl) (@Eq.refl (Hy ℝ) q14)
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 8 q15 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 7 q14 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 2 q8 13 rfl rfl) (Tropic.Op.subRow q4 q8 q14)
   have q20 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
   have q29 := fun (q25 : Tropic.Good q4 false false q6) => have q26 := (Iff.mpr (Tropic.Step.inv_good q4 q6 q11 rfl false false) q25 :); have q27 := (Iff.mp (Tropic.Step.inv_good q4 q6 q11 rfl true true)
     (Tropic.Step.of_zero _ _ true q26) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q6) (Iff.mp (@RTrop.lt G 0 V.unit)
                                               (@pos G κ C g V)) q27 :)
   have q30 := Tropic.Step.cmp_link q4 (Scale.v G) q6 q10 (@Scale.R.mod G V.unit) q29
   let q34 := Tropic.Step.two q4
   have q38 := fun (q36 : Tropic.Good q4 false false q11) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q6) (Iff.mp (@RTrop.lt G 0 V.unit)
     (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q6 q11 rfl true true) (@Tropic.Step.of_zero q4 q11 _ q36))
   have q47 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q10 q16) (@Iff.refl _) h
   have q48 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q54 := @Iff.mp (q8 ≤ Scale.R.val (Flag.over X Y + Flag.over Z T)) (Tropic.Good q4 true true q15) (Tropic.Op.leSub q4 q8 q14) (@Iff.mp _ _ (@RTrop.le G q2 _) (@Flag.over_inf_inf G κ C _ X Y Z T))
   have q55 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q17 8 q15 13 rfl rfl) q54
   have q58 := @Flag.over_nonneg G κ C V.carrier (X ⊓ Z) (Y ⊓ T)
   have q59 := @Iff.mp _ (Tropic.Good q4 true false q8) (@RTrop.le G 0 q2) q58
   have q70 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q10 q9) (@Iff.refl _) k
   have q71 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q73 := fun (q1 : ¬Tiny V q2) => have q24 := (fun (q23 : ¬Tropic.Cmp q4 (Scale.v g) q10 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q33 := (fun (q22 : Tropic.Good q4 false false q8) =>
     have q31 := (Tropic.Step.prod_left q4 q8 q11 q12 (Tropic.Op.divRow q4 q8 q6) q22 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q30 q31 :) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 4 q12 13 rfl rfl) (Classical.byContradiction q24) q30 (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q24) q30 :); have q42 := (Tropic.Mag.ofMul q4 q17 q8 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q4 q17 2 q8 13 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 13 3))
     (Tropic.spot_intro q4 q17 3 q11 13 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q4 q17 4 q12 13 rfl rfl) (Tropic.Op.divRow q4 q8 q6) q41 :); have q43 := (Tropic.Mag.ofUnit q4 q17 (Scale.v g) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q42 :); have q50 := (fun (q21 : Tropic.Promo q4 true q8 q13) =>
     have q35 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21) q33 :); have q39 := (Tropic.Step.prod_nz _ q13 _ q16 (Tropic.Op.divRow q4 q13 q6) q35 q38 :); have q44 := (Tropic.Mag.weak _ _ _ q34 _ _
     (Tropic.spot_intro q4 q17 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 6 q13 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q21) q33 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q45 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q4 q17 _ _ (@Tropic.Mag.negUnit q4 q17 _ (@Tropic.Mag.ofMul q4 q17 q13 _ (Tropic.spot_intro q4 q17 6 q13 13 rfl rfl) q11 _ (Tropic.spot_intro q4 q17 3 q11 13 rfl rfl) q16 _
     (Tropic.spot_intro q4 q17 9 q16 13 rfl rfl) (Tropic.Op.divRow q4 q13 q6) q39))) _ q44 :); have q46 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q40) _ q45 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 9 q16 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q10 13 rfl rfl) q47 q39 _ q46 q48 :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 6 q13 13 rfl rfl) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q51 :); have q62 := (fun (q57 : Tropic.Good q4 true true q8) =>
     have q60 := (Tropic.Step.prod_left q4 q8 q11 q12 (Tropic.Op.divRow q4 q8 q6) (Tropic.Step.sign_zero _ _ q59 q57) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q30 q60 :) :); have q64 := (fun
     (q7 : ¬Tropic.Promo q4 true q8 q5) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 5 q5 13 rfl rfl) q7 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q53
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) q55 :); (Tropic.Lin.finish q4 q17 true q8 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8))
     (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q56) 0 (@Tropic.checked q4 q17 _ 13 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :);
     have q66 := (Tropic.Step.prod_nz q4 q5 q11 q9 (Tropic.Op.divRow q4 q5 q6) (Tropic.Step.cmp_link _ q34 _ _ q65 q33) q38 :); have q67 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (@Tropic.Mag.negUnit q4 q17 _ (@Tropic.Mag.ofMul q4 q17 q5 _
     (Tropic.spot_intro q4 q17 5 q5 13 rfl rfl) q11 _ (Tropic.spot_intro q4 q17 3 q11 13 rfl rfl) q9 _ (@Tropic.spot_intro q4 q17 0 q9 13 rfl rfl) (Tropic.Op.divRow q4 q5 q6) q66)) :); have q68 := (Tropic.Mag.weak _ _ _ q34 _ _
     (Tropic.spot_intro q4 q17 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 5 q5 13 rfl rfl) q65 q33 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q69 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q40) _
     (Tropic.Mag.plus _ _ _ _ q67 _ q68) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q10 13 rfl rfl) q70 q66 _ q69 q71 :); (Tropic.Mag.finish _ _ q72 :)
   exact Classical.byContradiction q73)

theorem show_inf (hx : X.Fits g) (hy : Y.Fits g) :
    V.showFlag (X ⊓ Y) (hx.inf hy) = V.showFlag X hx ⊓ V.showFlag Y hy :=
  le_antisymm
    (V.show_inf_mono (V.show_rep _).ge (V.show_rep _).ge)
    (V.show_inf_mono (V.show_rep _).le (V.show_rep _).le)

theorem legalPoint_inf : Legal (fun (v : C.Chart g) (p q : v.Point) => p ⊓ q) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Chart C g), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Point (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Point (x i)), Plot x_2 → Plot fun i => x_1 i ⊓ x_2 i from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I v hv p hp q hq => (?_ : Plot fun i => p i ⊓ q i)
  obtain ⟨x,l,m,rfl⟩ := exists_showFlag hp.asLegal
  obtain ⟨y,l',m',rfl⟩ := exists_showFlag hq.asLegal
  simp only [← show_inf]; exact Plot.app (Plot.app (Plot.app (legal_showFlag I) hv) (Plot.app (Plot.app (Plot.app (Flag.legal_inf I) (Plot.app (legal_carrier I) hv)) (Plot.app (l I) (plot_id I))) (Plot.app (l' I) (plot_id I)))) (plot_proof
    fun i => Flag.Fits.inf (m i) (m' i))

@[no_expose] instance : Max V.Point :=
  ⟨fun p q => V.showFlag _ ((V.repFits p).sup (V.repFits q))⟩

private theorem show_sup_mono
    (h : V.showFlag X hx ≤ V.showFlag Y hy)
    (k : V.showFlag Z hz ≤ V.showFlag T ht) :
    V.showFlag _ (hx.sup hz) ≤ V.showFlag _ (hy.sup ht) := by
  rw [V.show_le] at h k ⊢
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Flag.over (X ⊔ Z) (Y ⊔ T)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (Flag.over Z T)
   let q6 := Scale.R.val V.unit
   let q8 := Scale.R.val q2
   let q9 := q5 / q6
   let q10 := Tropic.Step.one q4
   let q11 := Tropic.Op.inv q4 q6
   let q12 := q8 / q6
   let q13 := Scale.R.val (Flag.over X Y)
   let q14 := q13 + q5
   let q15 := Tropic.Op.sub q4 q8 q14
   let q16 := q13 / q6
   let q17 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q10) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3 (fun h => q11) fun h => q12))) (Tropic.fork q4 6
     (Tropic.fork q4 5 (fun h => q5) fun h => q13) (Tropic.fork q4 7 (fun h => q14) (Tropic.fork q4 8 (fun h => q15) fun h => q16))) }
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 6 q13 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 5 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 7 q14 13 rfl rfl) (@Eq.refl (Hy ℝ) q14)
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 8 q15 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 7 q14 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 2 q8 13 rfl rfl) (Tropic.Op.subRow q4 q8 q14)
   have q20 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
   have q29 := fun (q25 : Tropic.Good q4 false false q6) => have q26 := (Iff.mpr (Tropic.Step.inv_good q4 q6 q11 rfl false false) q25 :); have q27 := (Iff.mp (Tropic.Step.inv_good q4 q6 q11 rfl true true)
     (Tropic.Step.of_zero _ _ true q26) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q6) (Iff.mp (@RTrop.lt G 0 V.unit)
                                               (@pos G κ C g V)) q27 :)
   have q30 := Tropic.Step.cmp_link q4 (Scale.v G) q6 q10 (@Scale.R.mod G V.unit) q29
   let q34 := Tropic.Step.two q4
   have q38 := fun (q36 : Tropic.Good q4 false false q11) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q6) (Iff.mp (@RTrop.lt G 0 V.unit)
     (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q6 q11 rfl true true) (@Tropic.Step.of_zero q4 q11 _ q36))
   have q47 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q10 q16) (@Iff.refl _) h
   have q48 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q54 := @Iff.mp (q8 ≤ Scale.R.val (Flag.over X Y + Flag.over Z T)) (Tropic.Good q4 true true q15) (Tropic.Op.leSub q4 q8 q14) (@Iff.mp _ _ (@RTrop.le G q2 _) (@Flag.over_sup_sup G κ C _ X Y Z T))
   have q55 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q17 8 q15 13 rfl rfl) q54
   have q58 := @Flag.over_nonneg G κ C V.carrier (X ⊔ Z) (Y ⊔ T)
   have q59 := @Iff.mp _ (Tropic.Good q4 true false q8) (@RTrop.le G 0 q2) q58
   have q70 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q10 q9) (@Iff.refl _) k
   have q71 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q73 := fun (q1 : ¬Tiny V q2) => have q24 := (fun (q23 : ¬Tropic.Cmp q4 (Scale.v g) q10 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q33 := (fun (q22 : Tropic.Good q4 false false q8) =>
     have q31 := (Tropic.Step.prod_left q4 q8 q11 q12 (Tropic.Op.divRow q4 q8 q6) q22 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q30 q31 :) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 4 q12 13 rfl rfl) (Classical.byContradiction q24) q30 (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q24) q30 :); have q42 := (Tropic.Mag.ofMul q4 q17 q8 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q4 q17 2 q8 13 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 13 3))
     (Tropic.spot_intro q4 q17 3 q11 13 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q4 q17 4 q12 13 rfl rfl) (Tropic.Op.divRow q4 q8 q6) q41 :); have q43 := (Tropic.Mag.ofUnit q4 q17 (Scale.v g) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q42 :); have q50 := (fun (q21 : Tropic.Promo q4 true q8 q13) =>
     have q35 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21) q33 :); have q39 := (Tropic.Step.prod_nz _ q13 _ q16 (Tropic.Op.divRow q4 q13 q6) q35 q38 :); have q44 := (Tropic.Mag.weak _ _ _ q34 _ _
     (Tropic.spot_intro q4 q17 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 6 q13 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q21) q33 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q45 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q4 q17 _ _ (@Tropic.Mag.negUnit q4 q17 _ (@Tropic.Mag.ofMul q4 q17 q13 _ (Tropic.spot_intro q4 q17 6 q13 13 rfl rfl) q11 _ (Tropic.spot_intro q4 q17 3 q11 13 rfl rfl) q16 _
     (Tropic.spot_intro q4 q17 9 q16 13 rfl rfl) (Tropic.Op.divRow q4 q13 q6) q39))) _ q44 :); have q46 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q40) _ q45 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 9 q16 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q10 13 rfl rfl) q47 q39 _ q46 q48 :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 6 q13 13 rfl rfl) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q51 :); have q62 := (fun (q57 : Tropic.Good q4 true true q8) =>
     have q60 := (Tropic.Step.prod_left q4 q8 q11 q12 (Tropic.Op.divRow q4 q8 q6) (Tropic.Step.sign_zero _ _ q59 q57) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q30 q60 :) :); have q64 := (fun
     (q7 : ¬Tropic.Promo q4 true q8 q5) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 5 q5 13 rfl rfl) q7 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q53
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) q55 :); (Tropic.Lin.finish q4 q17 true q8 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8))
     (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q56) 0 (@Tropic.checked q4 q17 _ 13 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :);
     have q66 := (Tropic.Step.prod_nz q4 q5 q11 q9 (Tropic.Op.divRow q4 q5 q6) (Tropic.Step.cmp_link _ q34 _ _ q65 q33) q38 :); have q67 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (@Tropic.Mag.negUnit q4 q17 _ (@Tropic.Mag.ofMul q4 q17 q5 _
     (Tropic.spot_intro q4 q17 5 q5 13 rfl rfl) q11 _ (Tropic.spot_intro q4 q17 3 q11 13 rfl rfl) q9 _ (@Tropic.spot_intro q4 q17 0 q9 13 rfl rfl) (Tropic.Op.divRow q4 q5 q6) q66)) :); have q68 := (Tropic.Mag.weak _ _ _ q34 _ _
     (Tropic.spot_intro q4 q17 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 5 q5 13 rfl rfl) q65 q33 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q69 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q40) _
     (Tropic.Mag.plus _ _ _ _ q67 _ q68) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q10 13 rfl rfl) q70 q66 _ q69 q71 :); (Tropic.Mag.finish _ _ q72 :)
   exact Classical.byContradiction q73)

theorem show_sup (hx : X.Fits g) (hy : Y.Fits g) :
    V.showFlag (X ⊔ Y) (hx.sup hy) = V.showFlag X hx ⊔ V.showFlag Y hy :=
  le_antisymm
    (V.show_sup_mono (V.show_rep _).ge (V.show_rep _).ge)
    (V.show_sup_mono (V.show_rep _).le (V.show_rep _).le)

theorem legalPoint_sup : Legal (fun (v : C.Chart g) (p q : v.Point) => p ⊔ q) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Chart C g), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Point (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Point (x i)), Plot x_2 → Plot fun i => x_1 i ⊔ x_2 i from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I v hv p hp q hq => (?_ : Plot fun i => p i ⊔ q i)
  obtain ⟨x,l,m,rfl⟩ := exists_showFlag hp.asLegal
  obtain ⟨y,l',m',rfl⟩ := exists_showFlag hq.asLegal
  simp only [← show_sup]; exact Plot.app (Plot.app (Plot.app (legal_showFlag I) hv) (Plot.app (Plot.app (Plot.app (Flag.legal_sup I) (Plot.app (legal_carrier I) hv)) (Plot.app (l I) (plot_id I))) (Plot.app (l' I) (plot_id I)))) (plot_proof
    fun i => Flag.Fits.sup (m i) (m' i))

@[no_expose] instance : Add V.Point :=
  ⟨fun p q => V.showFlag _ ((V.repFits p).add (V.repFits q))⟩

private theorem show_add_mono
    (h : V.showFlag X hx ≤ V.showFlag Y hy)
    (k : V.showFlag Z hz ≤ V.showFlag T ht) :
    V.showFlag _ (hx.add hz) ≤ V.showFlag _ (hy.add ht) := by
  rw [V.show_le] at h k ⊢
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Flag.over (X + Z) (Y + T)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (Flag.over Z T)
   let q6 := Scale.R.val V.unit
   let q8 := Scale.R.val q2
   let q9 := q5 / q6
   let q10 := Tropic.Step.one q4
   let q11 := Tropic.Op.inv q4 q6
   let q12 := q8 / q6
   let q13 := Scale.R.val (Flag.over X Y)
   let q14 := q13 + q5
   let q15 := Tropic.Op.sub q4 q8 q14
   let q16 := q13 / q6
   let q17 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q10) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3 (fun h => q11) fun h => q12))) (Tropic.fork q4 6
     (Tropic.fork q4 5 (fun h => q5) fun h => q13) (Tropic.fork q4 7 (fun h => q14) (Tropic.fork q4 8 (fun h => q15) fun h => q16))) }
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 6 q13 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 5 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 7 q14 13 rfl rfl) (@Eq.refl (Hy ℝ) q14)
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 8 q15 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 7 q14 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 2 q8 13 rfl rfl) (Tropic.Op.subRow q4 q8 q14)
   have q20 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
   have q29 := fun (q25 : Tropic.Good q4 false false q6) => have q26 := (Iff.mpr (Tropic.Step.inv_good q4 q6 q11 rfl false false) q25 :); have q27 := (Iff.mp (Tropic.Step.inv_good q4 q6 q11 rfl true true)
     (Tropic.Step.of_zero _ _ true q26) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q6) (Iff.mp (@RTrop.lt G 0 V.unit)
                                               (@pos G κ C g V)) q27 :)
   have q30 := Tropic.Step.cmp_link q4 (Scale.v G) q6 q10 (@Scale.R.mod G V.unit) q29
   let q34 := Tropic.Step.two q4
   have q38 := fun (q36 : Tropic.Good q4 false false q11) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q6) (Iff.mp (@RTrop.lt G 0 V.unit)
     (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q6 q11 rfl true true) (@Tropic.Step.of_zero q4 q11 _ q36))
   have q47 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q10 q16) (@Iff.refl _) h
   have q48 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q54 := @Iff.mp (q8 ≤ Scale.R.val (Flag.over X Y + Flag.over Z T)) (Tropic.Good q4 true true q15) (Tropic.Op.leSub q4 q8 q14) (@Iff.mp _ _ (@RTrop.le G q2 _) (@Flag.over_add_add G κ C _ X Y Z T))
   have q55 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q17 8 q15 13 rfl rfl) q54
   have q58 := @Flag.over_nonneg G κ C V.carrier (X + Z) (Y + T)
   have q59 := @Iff.mp _ (Tropic.Good q4 true false q8) (@RTrop.le G 0 q2) q58
   have q70 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q10 q9) (@Iff.refl _) k
   have q71 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q73 := fun (q1 : ¬Tiny V q2) => have q24 := (fun (q23 : ¬Tropic.Cmp q4 (Scale.v g) q10 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q33 := (fun (q22 : Tropic.Good q4 false false q8) =>
     have q31 := (Tropic.Step.prod_left q4 q8 q11 q12 (Tropic.Op.divRow q4 q8 q6) q22 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q30 q31 :) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 4 q12 13 rfl rfl) (Classical.byContradiction q24) q30 (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q24) q30 :); have q42 := (Tropic.Mag.ofMul q4 q17 q8 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q4 q17 2 q8 13 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 13 3))
     (Tropic.spot_intro q4 q17 3 q11 13 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q4 q17 4 q12 13 rfl rfl) (Tropic.Op.divRow q4 q8 q6) q41 :); have q43 := (Tropic.Mag.ofUnit q4 q17 (Scale.v g) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q42 :); have q50 := (fun (q21 : Tropic.Promo q4 true q8 q13) =>
     have q35 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21) q33 :); have q39 := (Tropic.Step.prod_nz _ q13 _ q16 (Tropic.Op.divRow q4 q13 q6) q35 q38 :); have q44 := (Tropic.Mag.weak _ _ _ q34 _ _
     (Tropic.spot_intro q4 q17 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 6 q13 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q21) q33 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q45 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q4 q17 _ _ (@Tropic.Mag.negUnit q4 q17 _ (@Tropic.Mag.ofMul q4 q17 q13 _ (Tropic.spot_intro q4 q17 6 q13 13 rfl rfl) q11 _ (Tropic.spot_intro q4 q17 3 q11 13 rfl rfl) q16 _
     (Tropic.spot_intro q4 q17 9 q16 13 rfl rfl) (Tropic.Op.divRow q4 q13 q6) q39))) _ q44 :); have q46 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q40) _ q45 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 9 q16 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q10 13 rfl rfl) q47 q39 _ q46 q48 :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 6 q13 13 rfl rfl) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q51 :); have q62 := (fun (q57 : Tropic.Good q4 true true q8) =>
     have q60 := (Tropic.Step.prod_left q4 q8 q11 q12 (Tropic.Op.divRow q4 q8 q6) (Tropic.Step.sign_zero _ _ q59 q57) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q30 q60 :) :); have q64 := (fun
     (q7 : ¬Tropic.Promo q4 true q8 q5) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 5 q5 13 rfl rfl) q7 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q53
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) q55 :); (Tropic.Lin.finish q4 q17 true q8 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8))
     (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q56) 0 (@Tropic.checked q4 q17 _ 13 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :);
     have q66 := (Tropic.Step.prod_nz q4 q5 q11 q9 (Tropic.Op.divRow q4 q5 q6) (Tropic.Step.cmp_link _ q34 _ _ q65 q33) q38 :); have q67 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (@Tropic.Mag.negUnit q4 q17 _ (@Tropic.Mag.ofMul q4 q17 q5 _
     (Tropic.spot_intro q4 q17 5 q5 13 rfl rfl) q11 _ (Tropic.spot_intro q4 q17 3 q11 13 rfl rfl) q9 _ (@Tropic.spot_intro q4 q17 0 q9 13 rfl rfl) (Tropic.Op.divRow q4 q5 q6) q66)) :); have q68 := (Tropic.Mag.weak _ _ _ q34 _ _
     (Tropic.spot_intro q4 q17 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 5 q5 13 rfl rfl) q65 q33 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q69 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q40) _
     (Tropic.Mag.plus _ _ _ _ q67 _ q68) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q10 13 rfl rfl) q70 q66 _ q69 q71 :); (Tropic.Mag.finish _ _ q72 :)
   exact Classical.byContradiction q73)

theorem show_add (hx : X.Fits g) (hy : Y.Fits g) :
    V.showFlag (X + Y) (hx.add hy) = V.showFlag X hx + V.showFlag Y hy :=
  le_antisymm
    (V.show_add_mono (V.show_rep _).ge (V.show_rep _).ge)
    (V.show_add_mono (V.show_rep _).le (V.show_rep _).le)

theorem legalPoint_add : Legal (fun (v : C.Chart g) (p q : v.Point) => p + q) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Chart C g), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Point (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Point (x i)), Plot x_2 → Plot fun i => x_1 i + x_2 i from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I v hv p hp q hq => (?_ : Plot fun i => p i + q i)
  obtain ⟨x,l,m,rfl⟩ := exists_showFlag hp.asLegal
  obtain ⟨y,l',m',rfl⟩ := exists_showFlag hq.asLegal
  simp only [← show_add]; exact Plot.app (Plot.app (Plot.app (legal_showFlag I) hv) (Plot.app (Plot.app (Plot.app (Flag.legal_add I) (Plot.app (legal_carrier I) hv)) (Plot.app (l I) (plot_id I))) (Plot.app (l' I) (plot_id I)))) (plot_proof
    fun i => Flag.Fits.add (m i) (m' i))

instance : Lattice V.Point where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left p q := by
    rw [← V.show_rep p,← V.show_rep q,← show_sup]
    exact V.show_mono le_sup_left
  le_sup_right p q := by
    rw [← V.show_rep p,← V.show_rep q,← show_sup]
    exact V.show_mono le_sup_right
  inf_le_left p q := by
    rw [← V.show_rep p,← V.show_rep q,← show_inf]
    exact V.show_mono inf_le_left
  inf_le_right p q := by
    rw [← V.show_rep p,← V.show_rep q,← show_inf]
    exact V.show_mono inf_le_right
  sup_le := by
    intro p q r
    rw [← V.show_rep p,← V.show_rep q,← V.show_rep r,← show_sup]
    exact fun h k => (V.show_sup_mono h k).trans (V.show_mono (le_of_eq (sup_idem _)))
  le_inf := by
    intro p q r
    rw [← V.show_rep p,← V.show_rep q,← V.show_rep r,← show_inf]
    exact fun h k => le_trans (V.show_mono (inf_idem _).ge) (V.show_inf_mono h k)

theorem addPoint_mono {p q z t : V.Point} : p ≤ q → z ≤ t → p + z ≤ q + t := by
  rw [← V.show_rep p,← V.show_rep q,← V.show_rep z,← V.show_rep t,
      ← show_add, ← show_add]
  exact V.show_add_mono

def constant (a : g.R) :=
  V.showFlag (V.carrier.const a.val (V.up a.mod)) (Flag.fits_const a.mod)

set_option maxHeartbeats 4000000 in
theorem show_const {a : ℝˢ} (m : g.Mod a) {ma : G.Mod a} :
    V.showFlag (V.carrier.const a ma) (Flag.fits_const m) = V.constant (g.res a) := by
  rw [constant,V.show_eq,Flag.d₁_const]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (Scale.res g a)
   let q3 := Scale.res G q2
   let q4 := |Scale.res G a - q3|
   let q5 := q4 * dim V.carrier
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Scale.R.val (Scale.res G a) - Scale.R.val q3
   let q10 := a - q2
   let q11 := Tropic.Step.one q8
   let q12 := |Scale.R.val (Scale.res G a - q3)|
   let q13 := Scale.R.val (dim V.carrier)
   let q14 := Scale.R.val V.unit
   let q15 := Tropic.Op.inv q8 q14
   let q16 := Tropic.Op.sub q8 q12 q9
   let q17 := a - Scale.R.val (Scale.res G a)
   let q18 := q2 - Scale.R.val q3
   let q19 := Tropic.Op.sub q8 q12 (Tropic.Op.neg q8 q9)
   let q20 := Tropic.Step.cost q8 (Scale.v g)
   have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q22 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q11) (Tropic.fork q8 2 (fun h => q12) (Tropic.fork q8 3 (fun h => q13) fun h =>
                                      Scale.R.val q4 * q13))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => Scale.R.val q5 / q14) fun h => q13 / q14)) (Tropic.fork q8 8 (fun h => q9) (Tropic.fork q8 9
                                      (fun h => q16) fun h => Scale.R.val q3)))) (Tropic.fork q8 16 (Tropic.fork q8 13 (Tropic.fork q8 11 (fun h => Scale.R.val (Scale.res G a)) (Tropic.fork q8 12 (fun h => q17) fun h => a))
     (Tropic.fork q8 14 (fun h => q18) (Tropic.fork q8 15 (fun h => q2) fun h => Tropic.Op.neg q8 q9))) (Tropic.fork q8 19 (Tropic.fork q8 17 (fun h => Tropic.Step.zero q8) (Tropic.fork q8 18 (fun h => q19) fun h => q20)) (Tropic.fork q8 20
     (fun h => Scale.v g) (Tropic.fork q8 21 (fun h => 2) fun h => Tropic.Op.sub q8 2 (Scale.v g))))) }
   have q23 := Tropic.spot_intro q8 q22 10 (Scale.R.val q3) 23 rfl rfl
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 14 q18 23 rfl rfl) _ _ q23 _ _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) (Tropic.Op.subRow q8 q2 (Scale.R.val q3))
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) (Tropic.Op.subRow q8 a q2)
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ (Tropic.Lin.rzNeg _ _ _ q25)
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 _ _ (@Tropic.Lin.radd q8 _ q9 _ (@Tropic.spot_intro q8 _ 8 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 11 _ 23 rfl rfl)
     (@Tropic.Op.subRow q8 _ _)) _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 12 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 11 _ 23 rfl rfl) a _ (@Tropic.spot_intro q8 _ 13 a 23 rfl rfl) (@Tropic.Op.subRow q8 a _))) _ q26
   let q30 := Tropic.Step.two q8
   have q38 := fun (q34 : Tropic.Good q8 false false q14) => have q35 := (Iff.mpr (Tropic.Step.inv_good q8 q14 q15 rfl false false) q34 :); have q36 := (Iff.mp (Tropic.Step.inv_good q8 q14 q15 rfl true true)
     (Tropic.Step.of_zero _ _ true q35) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q14) (Iff.mp (@RTrop.lt G 0 V.unit)
                                               (@pos G κ C g V)) q36 :)
   have q39 := Tropic.Step.cmp_link q8 (Scale.v G) q14 q11 (@Scale.R.mod G V.unit) q38
   have q42 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl)
   have q43 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q42)
   have q49 := Tropic.spot_intro q8 q22 20 (Scale.v g) 23 rfl rfl
   have q53 := fun (q51 : Tropic.Good q8 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q51)
   have q62 := fun (q60 : Tropic.Good q8 false false q15) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q14) (Iff.mp (@RTrop.lt G 0 V.unit)
     (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q8 q14 q15 rfl true true) (@Tropic.Step.of_zero q8 q15 _ q60))
   have q74 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q8 q22 _ (@Tropic.Lin.rscale q8 q22 _ _ (@Tropic.spot_intro q8 q22 21 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) 1 2 (@Tropic.Op.castRow q8 2)) _
     (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 22 _ 23 rfl rfl) _ _ q49 _ _ (@Tropic.spot_intro q8 q22 21 _ 23 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
   have q75 := Tropic.spot_intro q8 q22 22 (Tropic.Op.sub q8 2 (Scale.v g)) 23 rfl rfl
   have q76 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 (Scale.v g))) (Tropic.Op.leSub q8 2 (Scale.v g)) (Scale.two_le g)
   have q79 := fun (q73 : ¬Tropic.Promo q8 true q11 (Scale.v g)) => have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q49 q73) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 22))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q75 q76) :); (Tropic.Lin.finish q8 q22 true q11 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22)))))
                                                                          (Tropic.Lin.plus _ _ _ _ _ q74 _ q77) 1 (@Tropic.checked q8 q22 _ 23 rfl rfl) (Tropic.Step.pos_one q8) :)
   have q80 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79)
   have q81 := Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@le G κ C g V) (Tropic.Step.cmp_link _ q30 _ _ q80 q39) (Tropic.Mag.rootMark q8 (Scale.v G))
   have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 16 _ 23 rfl rfl) q9 _ (@Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 17 _ 23 rfl rfl) (@Tropic.Op.negRow q8 q9)) _
     (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q19 _ (@Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 16 _ 23 rfl rfl) q12 _ (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) (@Tropic.Op.subRow q8 q12 _)))
   have q91 := Tropic.spot_intro q8 q22 17 (Tropic.Step.zero q8) 23 rfl rfl
   have q92 := Tropic.Lin.ofGood _ _ false q12 false _ _ q91 rfl
   have q93 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q90) (Tropic.Pack.spot (Nat.pow 23 17)) q92
   have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q17 _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 11 _ 23 rfl rfl) a _ (Tropic.spot_intro q8 q22 13 a 23 rfl rfl)
     (@Tropic.Op.subRow q8 a _))) _ q25
   have q98 := Tropic.spot_intro q8 q22 11 (Scale.R.val (Scale.res G a)) 23 rfl rfl
   have q103 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 9 q16 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) (Tropic.Op.subRow q8 q12 q9)
   have q104 := Tropic.Lin.rzPlus _ _ _ q103 _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q19 _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 16 _ 23 rfl rfl) q12 _
     (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) (@Tropic.Op.subRow q8 q12 _)))
   have q105 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 16 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) _ _ q91 (@Tropic.Op.negRow q8 q9)) _ q104
   have q106 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q8))
   have q107 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q105) (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q91 q106)
   have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) _ _ q23 _ _ q98 (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.rzNeg q8 q22 _
     (@Tropic.Lin.radd q8 q22 q17 _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) _ _ q98 a _ (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) (@Tropic.Op.subRow q8 a _)))
   have q123 := Tropic.Lin.rzPlus _ _ _ q122 _ (@Tropic.Lin.rzPlus q8 q22 _ q24 _ q25)
   have q330 := fun (q268 : ¬Tropic.Cmp q8 (Scale.v G) q2 q11) => have q310 := (fun (q281 : ¬Tropic.Good q8 true true q2) => have q298 := (fun (q284 : ¬Tropic.Good q8 false false a) => have q288 := (fun (q286 : Tropic.Promo q8 true q2 a) =>
     have q287 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q268 q39 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ _ a _
     (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) ma q284 (Tropic.Mag.rootMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q22 _ q30 q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) a _
     (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) (@Tropic.Step.promo_cmp q8 q2 a _ q286) (@Tropic.Step.cmp_z q8 _ q2 q11 q268) (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q287 :) :);
     have q289 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) q288 :); have q294 := (fun (q285 : ¬Tropic.Promo q8 false q2 q10) => have q290 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q285 :); have q291 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q289 (Tropic.Pack.spot (Nat.pow 23 0)) q290 :); have q292 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q8 q22 _ q2 _ (Tropic.Lin.rzNeg _ _ _ q25)) _ q291 :); (Tropic.Lin.finish q8 q22 true q2 true (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))
     (Tropic.Pack.spot (Nat.pow 23 0)))) q292 0 (@Tropic.checked q8 q22 _ 23 rfl rfl) q281 :) :); have q295 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q294) :); have q296 := (Tropic.Step.cmp_link _ q30 _ _ q295
     (Tropic.Step.cmp_z _ _ _ _ q268) :); have q297 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx g a) m)) q296 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.strong q8 q22 _ _ q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q268 q39) _
     (@Tropic.Mag.weak q8 q22 _ q30 q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q295 (Tropic.Step.cmp_z _ _ _ _ q268) (Tropic.Mag.twoMark q8 (Scale.v g))))
     (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q297 :) :); have q299 := (Tropic.Step.of_zero q8 a true (Classical.byContradiction q298) :); have q300 := (fun (q283 : Tropic.Promo q8 true q2 a) =>
     Tropic.Step.promo_sign _ _ _ _ q283 q299 :); have q301 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) q300 :); have q306 := (fun (q282 : ¬Tropic.Promo q8 false q2 q10) =>
     have q302 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q282 :); have q303 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q301 (Tropic.Pack.spot
     (Nat.pow 23 0)) q302 :); have q304 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q2 _ (Tropic.Lin.rzNeg _ _ _ q25)) _ q303 :); (Tropic.Lin.finish q8 q22 true q2 true (Tropic.Pack.spot (Nat.pow 23 15))
     (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.spot (Nat.pow 23 0)))) q304 0 (@Tropic.checked q8 q22 _ 23 rfl rfl) q281 :) :); have q307 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q306) :); have q308 := (Tropic.Step.cmp_link _ q30 _ _ q307 (Tropic.Step.cmp_z _ _ _ _ q268) :); have q309 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) q308 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.strong q8 q22 _ _ q11 _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q268 q39) _ (@Tropic.Mag.weak q8 q22 _ q30 q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q10 _
     (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q307 (Tropic.Step.cmp_z _ _ _ _ q268) (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q309 :) :); have q312 := (fun
     (q280 : Tropic.Good q8 true false q2) => have q311 := (Tropic.Step.sign_zero _ _ q280 (Classical.byContradiction q310) :); (Tropic.Step.cmp_z _ _ _ _ q268 q311 :) :); have q318 := (fun (q271 : ¬Tropic.Good q8 false false a) =>
     have q275 := (fun (q273 : Tropic.Promo q8 false q2 a) => have q274 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q268 q39 _ (@Tropic.Mag.plus q8 q22 _ _
     (@Tropic.Mag.weak q8 q22 _ _ a _ (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) ma q271 (Tropic.Mag.rootMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q22 _ q30 q2 _
     (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) a _ (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) (@Tropic.Step.promo_cmp q8 q2 a _ q273) (@Tropic.Step.cmp_z q8 _ q2 q11 q268) (Tropic.Mag.twoMark q8 (Scale.v G))))
     (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q274 :) :); have q276 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) q275 :); have q314 := (fun (q272 : ¬Tropic.Promo q8 true q2 q10) =>
     have q277 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q272 :); have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q276 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 0))) q277 :); have q279 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q2 _ q25) _ q278 :); (Tropic.Lin.finish q8 q22 true q2 false (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q279 0 (@Tropic.checked q8 q22 _ 23 rfl rfl) q312 :) :); have q315 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q314) :);
     have q316 := (Tropic.Step.cmp_link _ q30 _ _ q315 (Tropic.Step.cmp_z _ _ _ _ q268) :); have q317 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) q316 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.strong q8 q22 _ _ q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q2 _
     (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q268 q39) _ (@Tropic.Mag.weak q8 q22 _ q30 q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q315 (Tropic.Step.cmp_z _ _ _ _ q268)
     (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q317 :) :); have q319 := (Tropic.Step.of_zero q8 a false (Classical.byContradiction q318) :); have q320 := (fun
     (q270 : Tropic.Promo q8 false q2 a) => Tropic.Step.promo_sign _ _ _ _ q270 q319 :); have q321 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) q320 :); have q326 := (fun
     (q269 : ¬Tropic.Promo q8 true q2 q10) => have q322 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q269 :); have q323 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q321
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q322 :); have q324 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q2 _ q25) _ q323 :); (Tropic.Lin.finish q8 q22 true q2 false (Tropic.Pack.spot (Nat.pow 23 15))
     (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q324 0 (@Tropic.checked q8 q22 _ 23 rfl rfl) q312 :) :); have q327 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q326) :); have q328 := (Tropic.Step.cmp_link _ q30 _ _ q327 (Tropic.Step.cmp_z _ _ _ _ q268) :); have q329 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) q328 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.strong q8 q22 _ _ q11 _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q268 q39) _ (@Tropic.Mag.weak q8 q22 _ q30 q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q10 _
     (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q327 (Tropic.Step.cmp_z _ _ _ _ q268) (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q329 :)
   have q331 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q330)
   have q332 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q11 q18) (@Iff.refl _) q331
   have q347 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q9 _ q105) (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q91 rfl)
   have q355 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 16 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) _ _ q91 (@Tropic.Op.negRow q8 q9))) _
     (@Tropic.Lin.rzPlus q8 q22 _ (@Tropic.Lin.rzNeg q8 q22 _ q103) _ (@Tropic.Lin.radd q8 q22 q19 _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 16 _ 23 rfl rfl) q12 _
     (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) (@Tropic.Op.subRow q8 q12 _)))
   have q356 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q8))
   have q357 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q355) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q91 q356)
   have q391 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q11 q10) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)
   have q392 := Tropic.checked q8 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 9))))))))) 23 rfl rfl
   have q394 := fun (q1 : ¬Tiny V q5) => have q33 := (fun (q32 : ¬Tropic.Cmp q8 (Scale.v g) q11 (Scale.R.val q5 / q14)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q41 := (fun (q31 : Tropic.Good q8 false false q12) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q39 (@Tropic.Step.prod_left q8 _ q15 _ (@Tropic.Op.divRow q8 _ q14) (@Tropic.Step.prod_left q8 q12 q13 _ rfl q31)) :); have q46 := (fun (q44 : Tropic.Good q8 false false
     (Scale.R.val q4 * q13)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q39 (@Tropic.Step.prod_left q8 _ q15 _ (@Tropic.Op.divRow q8 _ q14) q44) :); have q47 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 3 q13 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 4 _ 23 rfl rfl) rfl q46 :); have q48 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q47) _
     (@Tropic.Mag.ofUnit q8 q22 _ _ (@Tropic.Mag.ofMul q8 q22 _ _ (@Tropic.spot_intro q8 q22 4 _ 23 rfl rfl) q15 _ (@Tropic.spot_intro q8 q22 5 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (@Tropic.Op.divRow q8 _ q14)
     (@Tropic.Step.cmp_link q8 _ q11 _ (Classical.byContradiction q33) q39))) :); have q59 := (fun (q57 : Tropic.Good q8 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q39 (@Tropic.Step.prod_left q8 _ q15 _
     (@Tropic.Op.divRow q8 _ q14) (@Tropic.Step.prod_right q8 q12 q13 _ rfl q57)) :); have q63 := (Tropic.Step.prod_nz q8 q13 q15 (q13 / q14) (Tropic.Op.divRow q8 q13 q14) q59 q62 :); have q64 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q8 q22 3 q13 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 7 _ 23 rfl rfl) (Tropic.Op.divRow q8 q13 q14) q63 :); have q65 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _
     (Tropic.Mag.negUnit _ _ _ q64) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 q22 7 _ 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Scale.R.mod G (dim V.carrier / V.unit)) q63
     (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q88 := (fun (q29 : Tropic.Cmp q8 q30 q12 q17) => have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) q29 q41 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q71 := (fun (q50 : Tropic.Cmp q8 q30 q20 q11) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q50 q53 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q55 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q43 _ q54) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl)
     (Classical.byContradiction q33) q39 q55 :); have q68 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q56 _ q65) _ (Tropic.Mag.plus _ _ _ _ q67 _ q66) :); have q69 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q43 _ q48) _ q68 :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx G a) ma)) (Tropic.Step.cmp_link _ _ _ _ q29 q41) _ q69 (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :) :); have q72 := (Tropic.Mag.weak _ _ _ q30 _ _
     (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ _ q49 (Tropic.Step.cost_ub _ _ q71) q53 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q82 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q72 _ q81) :);
     have q83 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ q82 (@Tropic.checked q8 q22 _ 23 rfl rfl) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _
     (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (Classical.byContradiction q33) q39 q83 :); have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q65) _ (Tropic.Mag.plus _ _ _ _ q67 _ q66) :);
     have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q48) _ q85 :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G a) ma)) (Tropic.Step.cmp_link _ _ _ _ q29 q41) _ q86 (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :) :); have q131 := (Tropic.Mag.ofUnit _ _
     (Scale.v G) _ q47 :); have q168 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q22 _ _ (@Tropic.Mag.ofMul q8 q22 _ _ (@Tropic.spot_intro q8 q22 4 _ 23 rfl rfl) q15 _ (Tropic.spot_intro q8 q22 5 q15 23 rfl rfl) _ _
     (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (@Tropic.Op.divRow q8 _ q14) (@Tropic.Step.cmp_link q8 _ q11 _ (Classical.byContradiction q33) q39))) _ (@Tropic.Mag.weak q8 q22 _ _ q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _
     (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (Classical.byContradiction q33) q39 (@Tropic.Mag.rootMark q8 _)) :); have q169 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.ofUnit q8 q22 _ _
     (Tropic.Mag.negUnit _ _ _ q42)) _ (@Tropic.Mag.ofUnit q8 q22 _ _ q47)) _ q168 :); have q256 := (fun (q95 : Tropic.Cmp q8 q30 q12 q19) => have q112 := (fun (q110 : ¬Tropic.Good q8 false false q16) => Tropic.Step.cmp_link _ _ _ _ q95 q41
     (@Tropic.Op.maxComp q8 q9 _ q110) :); have q113 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q112) :); have q114 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q8 q22 9 q16 23 rfl rfl) q113 :);
     have q118 := (fun (q116 : Tropic.Good q8 true true q19) => have q117 := (Tropic.Step.sign_zero _ q19 (@Tropic.Op.maxY q8 q9 _) q116 :); (Tropic.Step.cmp_link _ _ _ _ q95 q41 q117 :) :); have q120 := (fun
     (q102 : ¬Tropic.Promo q8 true q19 q9) => have q108 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q102 :); have q109 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 8))) q108 2 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ q109 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q114 :); (Tropic.Lin.finish q8 q22 true q19 true (Tropic.Pack.spot (Nat.pow 23 18))
     (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q115) 0 (@Tropic.checked q8 q22 _ 23 rfl rfl) q118 :) :);
     have q125 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q120) :); have q126 := (Tropic.Step.cmp_link _ q30 _ _ q125 (Tropic.Step.cmp_link _ _ _ _ q95 q41) :); have q145 := (fun (q124 : Tropic.Promo q8 false q9 q17) =>
     have q127 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q124) q126 :); have q136 := (fun (q128 : Tropic.Cmp q8 q30 q20 q11) => have q129 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (Classical.byContradiction q33) q39 (@Tropic.Mag.forceMark q8 q22 _ _ _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _
     (@Tropic.Mag.plus q8 q22 _ _ q43 _ (@Tropic.Mag.weak q8 q22 _ q30 q20 _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q128 q53 (Tropic.Mag.twoMark q8 (Scale.v G))))
     (@Tropic.checked q8 q22 _ 23 rfl rfl)) :); have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q22 _ _ (@Tropic.Mag.ofMul q8 q22 _ _ (@Tropic.spot_intro q8 q22 4 _ 23 rfl rfl) q15 _
     (Tropic.spot_intro q8 q22 5 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (@Tropic.Op.divRow q8 _ q14) (@Tropic.Step.cmp_link q8 _ q11 _ (Classical.byContradiction q33) q39))) _ q129 :);
     have q132 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q131) _ q130 :); have q133 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 q22 7 _ 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl)
     (@small_dim G g κ C V) q63 (@Tropic.Mag.forceMark q8 q22 _ _ _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ (@Tropic.Mag.plus q8 q22 _ _ q43 _ (@Tropic.Mag.weak q8 q22 _ q30 q20 _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) q11 _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q128 q53 (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q22 _ 23 rfl rfl)) :); have q134 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q65 _ q133) _
     (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q12 _ (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) q19 _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q95 q41 (Tropic.Mag.twoMark q8 (Scale.v G))) _
     (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q17 _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q124) q126 (Tropic.Mag.twoMark q8
     (Scale.v G))) _ (@Tropic.Mag.weak q8 q22 _ q30 q19 _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q125 (Tropic.Step.cmp_link _ _ _ _ q95 q41) (Tropic.Mag.twoMark q8 (Scale.v G))))) :);
     have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G a) ma)) q127 _
     (Tropic.Mag.plus _ _ _ _ q132 _ q134) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q135 :) :); have q137 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ _ q49
     (Tropic.Step.cost_ub _ _ q136) q53 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q138 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q137 _ q81) :); have q139 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ q138 (@Tropic.checked q8 q22 _ 23 rfl rfl) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl)
     (Classical.byContradiction q33) q39 q139 :); have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q22 _ _ (@Tropic.Mag.ofMul q8 q22 _ _ (@Tropic.spot_intro q8 q22 4 _ 23 rfl rfl) q15 _
     (Tropic.spot_intro q8 q22 5 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (@Tropic.Op.divRow q8 _ q14) (@Tropic.Step.cmp_link q8 _ q11 _ (Classical.byContradiction q33) q39))) _ q140 :);
     have q142 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q131) _ q141 :); have q143 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q22 _ _ q65 _ (@Tropic.Mag.weak q8 q22 _ _ _ _
     (@Tropic.spot_intro q8 q22 7 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@small_dim G g κ C V) q63 q139)) _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q12 _
     (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) q19 _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q95 q41 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q9 _
     (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q17 _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q124) q126 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q22 _ q30 q19 _
     (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q125 (Tropic.Step.cmp_link _ _ _ _ q95 q41) (Tropic.Mag.twoMark q8 (Scale.v G))))) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G a) ma)) q127 _ (Tropic.Mag.plus _ _ _ _ q142 _ q143)
     (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q144 :) :); have q146 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) q145 :); have q147 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q9 _ q123) (Tropic.Pack.spot (Nat.pow 23 12)) q146 :); have q170 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q95 q41
     (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q174 := (fun (q166 : Tropic.Promo q8 true q9 q10) => have q167 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q166) q126 :); have q171 := (Tropic.Mag.plus _ _ _ _ q170 _
     (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q166) q126 (Tropic.Mag.twoMark q8
     (Scale.v g))) _ (@Tropic.Mag.weak q8 q22 _ q30 q19 _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q125 (Tropic.Step.cmp_link _ _ _ _ q95 q41) (Tropic.Mag.twoMark q8 (Scale.v g)))) :);
     have q172 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.ofUnit q8 q22 _ _ (Tropic.Mag.negUnit _ _ _ q64)) _ (@Tropic.Mag.weak q8 q22 _ _ _ _ (@Tropic.spot_intro q8 q22 7 _ 23 rfl rfl) q11 _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@small_dim G g κ C V) q63 (@Tropic.Mag.rootMark q8 _))) _ q171 :); have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) q167 _ (Tropic.Mag.plus _ _ _ _ q169 _ q172) (@Tropic.checked q8 q22 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q173 :) :); have q175 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q174 :); have q180 := (fun (q101 : ¬Tropic.Cmp q8 (Scale.v G) q11 q18) => have q164 := (fun
     (q148 : Tropic.Promo q8 true q9 q18) => have q149 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q148) q126 :); have q154 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q22 _ _ q65 _ q67) _
     (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q12 _ (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) q19 _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q95 q41 (Tropic.Mag.twoMark q8 (Scale.v G))) _
     (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q18 _ (Tropic.spot_intro q8 q22 14 q18 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q148) q126 (Tropic.Mag.twoMark q8
     (Scale.v G))) _ (@Tropic.Mag.weak q8 q22 _ q30 q19 _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q125 (Tropic.Step.cmp_link _ _ _ _ q95 q41) (Tropic.Mag.twoMark q8 (Scale.v G))))) :);
     have q156 := (fun (q150 : Tropic.Cmp q8 q30 q20 q11) => have q151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (Classical.byContradiction q33) q39
     (@Tropic.Mag.forceMark q8 q22 _ _ _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ (@Tropic.Mag.plus q8 q22 _ _ q43 _ (@Tropic.Mag.weak q8 q22 _ q30 q20 _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) q11 _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q150 q53 (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q22 _ 23 rfl rfl)) :); have q152 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q22 _ _ (@Tropic.Mag.ofMul q8 q22 _ _
     (@Tropic.spot_intro q8 q22 4 _ 23 rfl rfl) q15 _ (Tropic.spot_intro q8 q22 5 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (@Tropic.Op.divRow q8 _ q14) (@Tropic.Step.cmp_link q8 _ q11 _
     (Classical.byContradiction q33) q39))) _ q151 :); have q153 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q131) _ q152 :); have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 14 q18 23 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q101 q149 _ (Tropic.Mag.plus _ _ _ _ q153 _ q154) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q155 :) :); have q157 := (Tropic.Mag.weak _ _ _ q30 _ _
     (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ _ q49 (Tropic.Step.cost_ub _ _ q156) q53 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q158 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q157 _ q81) :);
     have q159 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ q158 (@Tropic.checked q8 q22 _ 23 rfl rfl) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _
     (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (Classical.byContradiction q33) q39 q159 :); have q161 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q22 _ _ (@Tropic.Mag.ofMul q8 q22 _ _ (@Tropic.spot_intro q8 q22 4 _ 23 rfl rfl) q15 _
     (Tropic.spot_intro q8 q22 5 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (@Tropic.Op.divRow q8 _ q14) (@Tropic.Step.cmp_link q8 _ q11 _ (Classical.byContradiction q33) q39))) _ q160 :);
     have q162 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q131) _ q161 :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 14 q18 23 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q101 q149 _ (Tropic.Mag.plus _ _ _ _ q162 _ q154) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q163 :) :); have q165 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 14 q18 23 rfl rfl) q164 :); have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q165 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q175 :); have q178 := (fun
     (q121 : ¬Tropic.Good q8 true true q9) => Tropic.Lin.finish q8 q22 true q9 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot
     (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))))
     (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q147 _ q176) 0
     (@Tropic.checked q8 q22 _ 23 rfl rfl) q121 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q120) (Classical.byContradiction q178) :) :); have q182 := (fun (q100 : Tropic.Cmp q8 (Scale.v G) q2 q11) => @Iff.mp _
     (¬Tropic.Cmp q8 (Scale.v G) q11 q18) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q100) (Classical.byContradiction q180) :); have q187 := (fun (q99 : Tropic.Promo q8 false q2 (Scale.R.val (Scale.res G a))) =>
     have q183 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q99) (Tropic.Step.cmp_z _ _ _ _ q182) :); have q184 := (Tropic.Mag.weak _ _ _ _ _ _ q98 _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Scale.R.mod G
     (Scale.res G a)) q183 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q185 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) _ _ q98 (Tropic.Step.promo_cmp _ _ _ _ q99) (Tropic.Step.cmp_z _ _ _ _ q182)
     (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q182 q39 _ (Tropic.Mag.plus _ _ _ _ q184 _ q185)
     (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q186 :) :); have q188 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q97) (Tropic.Pack.spot (Nat.pow 23 11))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q98 q187) :); have q190 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Scale.R.mod G (Scale.res G a - q3)) q126
     (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q208 := (fun (q191 : Tropic.Cmp q8 q30 q9 q17) => have q199 := (fun (q192 : Tropic.Cmp q8 q30 q20 q11) => have q193 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (Classical.byContradiction q33) q39 (@Tropic.Mag.forceMark q8 q22 _ _ _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _
     (@Tropic.Mag.plus q8 q22 _ _ q43 _ (@Tropic.Mag.weak q8 q22 _ q30 q20 _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q192 q53 (Tropic.Mag.twoMark q8 (Scale.v G))))
     (@Tropic.checked q8 q22 _ 23 rfl rfl)) :); have q194 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q22 _ _ (@Tropic.Mag.ofMul q8 q22 _ _ (@Tropic.spot_intro q8 q22 4 _ 23 rfl rfl) q15 _
     (Tropic.spot_intro q8 q22 5 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (@Tropic.Op.divRow q8 _ q14) (@Tropic.Step.cmp_link q8 _ q11 _ (Classical.byContradiction q33) q39))) _ q193 :);
     have q195 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q131) _ q194 :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 q22 7 _ 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl)
     (@small_dim G g κ C V) q63 (@Tropic.Mag.forceMark q8 q22 _ _ _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ (@Tropic.Mag.plus q8 q22 _ _ q43 _ (@Tropic.Mag.weak q8 q22 _ q30 q20 _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) q11 _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q192 q53 (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q22 _ 23 rfl rfl)) :); have q197 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q65 _ q196) _
     (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q12 _ (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) q19 _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q95 q41 (Tropic.Mag.twoMark q8 (Scale.v G))) _
     (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q17 _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) q191 q126 (Tropic.Mag.twoMark q8 (Scale.v G))) _
     (@Tropic.Mag.weak q8 q22 _ q30 q19 _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q125 (Tropic.Step.cmp_link _ _ _ _ q95 q41) (Tropic.Mag.twoMark q8 (Scale.v G))))) :);
     have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G a) ma))
     (Tropic.Step.cmp_link _ _ _ _ q191 q126) _ (Tropic.Mag.plus _ _ _ _ q195 _ q197) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q198 :) :); have q200 := (Tropic.Mag.weak _ _ _ q30 _ _
     (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ _ q49 (Tropic.Step.cost_ub _ _ q199) q53 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q201 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q200 _ q81) :);
     have q202 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ q201 (@Tropic.checked q8 q22 _ 23 rfl rfl) :); have q203 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _
     (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (Classical.byContradiction q33) q39 q202 :); have q204 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q22 _ _ (@Tropic.Mag.ofMul q8 q22 _ _ (@Tropic.spot_intro q8 q22 4 _ 23 rfl rfl) q15 _
     (Tropic.spot_intro q8 q22 5 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (@Tropic.Op.divRow q8 _ q14) (@Tropic.Step.cmp_link q8 _ q11 _ (Classical.byContradiction q33) q39))) _ q203 :);
     have q205 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q131) _ q204 :); have q206 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q22 _ _ q65 _ (@Tropic.Mag.weak q8 q22 _ _ _ _
     (@Tropic.spot_intro q8 q22 7 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@small_dim G g κ C V) q63 q202)) _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q12 _
     (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) q19 _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q95 q41 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q9 _
     (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q17 _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) q191 q126 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q22 _ q30 q19 _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q9 _
     (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q125 (Tropic.Step.cmp_link _ _ _ _ q95 q41) (Tropic.Mag.twoMark q8 (Scale.v G))))) :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G a) ma)) (Tropic.Step.cmp_link _ _ _ _ q191 q126) _ (Tropic.Mag.plus _ _ _ _ q205 _ q206)
     (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q207 :) :); have q214 := (fun (q189 : Tropic.Promo q8 false q2 q17) => have q209 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q189)
     (Tropic.Step.cmp_z _ _ _ _ q182) :); have q210 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q208 q209 :);
     have q211 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q189) (Tropic.Step.cmp_z _ _ _ _ q182) (Tropic.Mag.twoMark q8
     (Scale.v G)) :); have q212 := (Tropic.Mag.plus _ _ _ _ q190 _ (Tropic.Mag.plus _ _ _ _ q210 _ q211) :); have q213 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q182 q39 _ q212 (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q213 :) :); have q215 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) q214 :); have q248 := (fun (q219 : ¬Tropic.Good q8 true true q2) => have q236 := (fun (q222 : ¬Tropic.Good q8 false false a) => have q226 := (fun (q224 : Tropic.Promo q8 true q2 a) =>
     have q225 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q182 q39 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ _ a _
     (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) ma q222 (Tropic.Mag.rootMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q22 _ q30 q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) a _
     (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) (@Tropic.Step.promo_cmp q8 q2 a _ q224) (Tropic.Step.cmp_z _ _ _ _ q182) (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q225 :) :);
     have q227 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) q226 :); have q232 := (fun (q223 : ¬Tropic.Promo q8 false q2 q10) => have q228 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q223 :); have q229 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q227 (Tropic.Pack.spot (Nat.pow 23 0)) q228 :); have q230 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q8 q22 _ q2 _ (Tropic.Lin.rzNeg _ _ _ q25)) _ q229 :); (Tropic.Lin.finish q8 q22 true q2 true (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))
     (Tropic.Pack.spot (Nat.pow 23 0)))) q230 0 (@Tropic.checked q8 q22 _ 23 rfl rfl) q219 :) :); have q233 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q232) :); have q234 := (Tropic.Step.cmp_link _ q30 _ _ q233
     (Tropic.Step.cmp_z _ _ _ _ q182) :); have q235 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx g a) m)) q234 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.strong q8 q22 _ _ q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q182 q39) _
     (@Tropic.Mag.weak q8 q22 _ q30 q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q233 (Tropic.Step.cmp_z _ _ _ _ q182) (Tropic.Mag.twoMark q8 (Scale.v g))))
     (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q235 :) :); have q237 := (Tropic.Step.of_zero q8 a true (Classical.byContradiction q236) :); have q238 := (fun (q221 : Tropic.Promo q8 true q2 a) =>
     Tropic.Step.promo_sign _ _ _ _ q221 q237 :); have q239 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 a 23 rfl rfl) q238 :); have q244 := (fun (q220 : ¬Tropic.Promo q8 false q2 q10) =>
     have q240 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q220 :); have q241 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q239 (Tropic.Pack.spot
     (Nat.pow 23 0)) q240 :); have q242 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q2 _ (Tropic.Lin.rzNeg _ _ _ q25)) _ q241 :); (Tropic.Lin.finish q8 q22 true q2 true (Tropic.Pack.spot (Nat.pow 23 15))
     (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.spot (Nat.pow 23 0)))) q242 0 (@Tropic.checked q8 q22 _ 23 rfl rfl) q219 :) :); have q245 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q244) :); have q246 := (Tropic.Step.cmp_link _ q30 _ _ q245 (Tropic.Step.cmp_z _ _ _ _ q182) :); have q247 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) q246 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.strong q8 q22 _ _ q11 _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q182 q39) _ (@Tropic.Mag.weak q8 q22 _ q30 q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q10 _
     (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q245 (Tropic.Step.cmp_z _ _ _ _ q182) (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q247 :) :); have q250 := (fun
     (q218 : Tropic.Good q8 true false q2) => have q249 := (Tropic.Step.sign_zero _ _ q218 (Classical.byContradiction q248) :); (Tropic.Step.cmp_z _ _ _ _ q182 q249 :) :); have q252 := (fun (q96 : ¬Tropic.Promo q8 true q2 q10) =>
     have q216 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q96 :); have q217 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q215 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 0))) q216 :); (Tropic.Lin.finish q8 q22 true q2 false (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
     (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))
     (Tropic.Lin.plus _ _ _ _ _ q188 _ q217) 0 (@Tropic.checked q8 q22 _ 23 rfl rfl) q250 :) :); have q253 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q252) :); have q254 := (Tropic.Step.cmp_link _ q30 _ _ q253
     (Tropic.Step.cmp_z _ _ _ _ q182) :); have q255 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx g a) m)) q254 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.strong q8 q22 _ _ q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q182 q39) _
     (@Tropic.Mag.weak q8 q22 _ q30 q2 _ (Tropic.spot_intro q8 q22 15 q2 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q253 (Tropic.Step.cmp_z _ _ _ _ q182) (Tropic.Mag.twoMark q8 (Scale.v g))))
     (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q255 :) :); have q257 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q256 :); have q260 := (fun
     (q89 : ¬Tropic.Cmp q8 q30 q12 q9) => have q94 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q89 :); have q258 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q94
     (Tropic.Pack.spot (Nat.pow 23 18)) q257 :); (Tropic.Lin.finish q8 q22 false q12 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18))
     (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.spot (Nat.pow 23 18))))
     (Tropic.Lin.plus _ _ _ _ _ q93 _ q258) 0 (@Tropic.checked q8 q22 _ 23 rfl rfl) q41 :) :); have q261 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q260) q41 :); have q264 := (fun (q28 : Tropic.Promo q8 true q9 q17) =>
     have q262 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q28) q261 :); have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) q88 q262 _ (@Tropic.Mag.plus q8 q22 q30 _ (@Tropic.Mag.weak q8 q22 q30 q30 q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q17 _ (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q28) q261 (@Tropic.Mag.rootMark q8 q30)) _ (@Tropic.Mag.weak q8 q22 q30 q30 q12 _ (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl)
     (Classical.byContradiction q260) q41 (@Tropic.Mag.rootMark q8 q30))) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q263 :) :); have q265 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 12 q17 23 rfl rfl) q264 :); have q266 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q265 :); have q344 := (fun
     (q342 : Tropic.Cmp q8 q30 q9 q19) => have q343 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) q256 (Tropic.Step.cmp_link _ _ _ _ q342 q261) _
     (@Tropic.Mag.plus q8 q22 q30 _ (@Tropic.Mag.weak q8 q22 q30 q30 q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q19 _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q342 q261 (@Tropic.Mag.rootMark q8 q30)) _
     (@Tropic.Mag.weak q8 q22 q30 q30 q12 _ (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) (Classical.byContradiction q260) q41 (@Tropic.Mag.rootMark q8 q30)))
     (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q343 :) :); have q345 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q344 :); have q349 := (fun
     (q340 : ¬Tropic.Cmp q8 q30 q9 q16) => have q341 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q22 9 q16 23 rfl rfl) q340 :); have q346 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 9))) q341 (Tropic.Pack.spot (Nat.pow 23 18)) q345 :); (Tropic.Lin.finish q8 q22 false q9 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot
     (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.spot (Nat.pow 23 18))))
     (Tropic.Lin.plus _ _ _ _ _ q347 _ q346) 1 (@Tropic.checked q8 q22 _ 23 rfl rfl) q261 :) :); have q350 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q349) q261 :); have q352 := (fun (q339 : ¬Tropic.Cmp q8 q30 q12 q16) =>
     have q351 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 9 q16 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) q339 q350 _ (@Tropic.Mag.plus q8 q22 q30 _ (@Tropic.Mag.weak q8 q22 q30 q30 q9 _
     (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q16 _ (Tropic.spot_intro q8 q22 9 q16 23 rfl rfl) (Classical.byContradiction q349) q261 (@Tropic.Mag.rootMark q8 q30)) _ (@Tropic.Mag.weak q8 q22 q30 q30 q12 _
     (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) (Classical.byContradiction q260) q41 (@Tropic.Mag.rootMark q8 q30))) (@Tropic.checked q8 q22 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q351 :) :); have q353 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 9 q16 23 rfl rfl) (Classical.byContradiction q352) q41 (Tropic.Mag.twoMark q8
     (Scale.v G)) :); have q360 := (Tropic.Step.of_zero _ q19 true (@Tropic.Op.maxComp q8 q9 _ q350) :); have q361 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q8 q22 18 q19 23 rfl rfl) q360 :); have q366 := (fun
     (q363 : Tropic.Good q8 true true q16) => have q364 := (Tropic.Step.sign_zero _ q16 (@Tropic.Op.maxX q8 q9 _) q363 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q349) q261 q364 :) :); have q368 := (fun
     (q354 : ¬Tropic.Promo q8 false q16 q9) => have q358 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q354 :); have q359 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q358 2 :);
     have q362 := (Tropic.Lin.plus _ _ _ _ _ q359 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q361 :); (Tropic.Lin.finish q8 q22 true q16 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q8 q22 9 q16 23 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 23 8)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))) (Tropic.Lin.plus _ _ _ _ _ q357 _ q362) 0 (@Tropic.checked q8 q22 _ 23 rfl rfl) q366 :) :); have q369 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q368) :); have q370 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 9 q16 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q369 q350 (Tropic.Mag.twoMark q8 (Scale.v G)) :);
     have q382 := (fun (q267 : Tropic.Promo q8 false q9 q18) => have q333 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q267) q261 :); have q338 := (Tropic.Mag.weak _ _ _ q30 _ _
     (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 14 q18 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q267) q261 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q371 := (Tropic.Mag.plus _ _ _ _ q338 _
     (Tropic.Mag.plus _ _ _ _ q353 _ q370) :); have q372 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q22 _ _ q65 _ q67) _ q371 :); have q374 := (fun (q334 : Tropic.Cmp q8 q30 q20 q11) => have q335 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (Classical.byContradiction q33) q39 (@Tropic.Mag.forceMark q8 q22 _ _ _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _
     (@Tropic.Mag.plus q8 q22 _ _ q43 _ (@Tropic.Mag.weak q8 q22 _ q30 q20 _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q334 q53 (Tropic.Mag.twoMark q8 (Scale.v G))))
     (@Tropic.checked q8 q22 _ 23 rfl rfl)) :); have q336 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q22 _ _ (@Tropic.Mag.ofMul q8 q22 _ _ (@Tropic.spot_intro q8 q22 4 _ 23 rfl rfl) q15 _
     (Tropic.spot_intro q8 q22 5 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (@Tropic.Op.divRow q8 _ q14) (@Tropic.Step.cmp_link q8 _ q11 _ (Classical.byContradiction q33) q39))) _ q335 :);
     have q337 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q131) _ q336 :); have q373 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 14 q18 23 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q332 q333 _ (Tropic.Mag.plus _ _ _ _ q337 _ q372) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q373 :) :); have q375 := (Tropic.Mag.weak _ _ _ q30 _ _
     (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ _ q49 (Tropic.Step.cost_ub _ _ q374) q53 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q376 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q375 _ q81) :);
     have q377 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q22 19 q20 23 rfl rfl) _ q376 (@Tropic.checked q8 q22 _ 23 rfl rfl) :); have q378 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) _ _
     (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (Classical.byContradiction q33) q39 q377 :); have q379 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q22 _ _ (@Tropic.Mag.ofMul q8 q22 _ _ (@Tropic.spot_intro q8 q22 4 _ 23 rfl rfl) q15 _
     (Tropic.spot_intro q8 q22 5 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 6 _ 23 rfl rfl) (@Tropic.Op.divRow q8 _ q14) (@Tropic.Step.cmp_link q8 _ q11 _ (Classical.byContradiction q33) q39))) _ q378 :);
     have q380 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q131) _ q379 :); have q381 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 14 q18 23 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q332 q333 _ (Tropic.Mag.plus _ _ _ _ q380 _ q372) (@Tropic.checked q8 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q381 :) :); have q383 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 14 q18 23 rfl rfl) q382 :); have q386 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q368) :); have q388 := (fun (q6 : ¬Tropic.Promo q8 false q9 q10) =>
     have q384 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q6 :); have q385 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 14)) q383 (Tropic.Pack.spot (Nat.pow 23 0)) q384 :);
     (Tropic.Lin.finish q8 q22 true q9 false (Tropic.Pack.spot (Nat.pow 23 8)) (@Tropic.spot_intro q8 _ 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q266 _ q385) 0 (@Tropic.checked q8 q22 _ 23 rfl rfl) q386 :) :);
     have q389 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q388) :); have q390 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.ofUnit q8 q22 _ _ (Tropic.Mag.negUnit _ _ _ q64)) _
     (@Tropic.Mag.weak q8 q22 _ _ _ _ (@Tropic.spot_intro q8 q22 7 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) (@small_dim G g κ C V) q63 (@Tropic.Mag.rootMark q8 _))) _ (@Tropic.Mag.plus q8 q22 _ _
     (@Tropic.Mag.weak q8 q22 _ q30 q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) q389 q261 (Tropic.Mag.twoMark q8 (Scale.v g))) _ (@Tropic.Mag.plus q8 q22 _ _
     (@Tropic.Mag.weak q8 q22 _ q30 q12 _ (Tropic.spot_intro q8 q22 2 q12 23 rfl rfl) q16 _ (Tropic.spot_intro q8 q22 9 q16 23 rfl rfl) (Classical.byContradiction q352) q41 (Tropic.Mag.twoMark q8 (Scale.v g))) _
     (@Tropic.Mag.weak q8 q22 _ q30 q16 _ (Tropic.spot_intro q8 q22 9 q16 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 8 q9 23 rfl rfl) q369 q350 (Tropic.Mag.twoMark q8 (Scale.v g))))) :); have q393 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 23 rfl rfl) q391 (Tropic.Step.cmp_link _ q30 _ _ q389 q261) _ (Tropic.Mag.plus _ _ _ _ q169 _ q390) q392 :); (Tropic.Mag.finish _ _ q393 :)
   exact Classical.byContradiction q394)

theorem legalPoint_const : Legal (@constant G g κ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Chart C g), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → Scale.R g), Plot x_1 → Plot fun i => constant (x i) (x_1 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I v hv a ha => (?_ : Plot fun i => constant (v i) (a i))
  obtain ⟨x,m,rfl⟩ := ha.asLegal.liftRes
  rw [funext fun i => ((v i).show_const (m i) (ma := (v i).up (m i))).symm]
  exact Plot.app
          (Plot.app (Plot.app (legal_showFlag I) hv)
            (Plot.app
              (Plot.app (Plot.app (legal_const I) (Plot.app (legal_carrier I) hv))
                (Plot.app (legal_ieval_const x I) (plot_id I)))
              (plot_proof fun i => up (v i) (m i))))
          (plot_proof fun i => Flag.fits_const (m i))

@[no_expose] instance : SMul g.R V.Point := ⟨fun a p =>
  V.showFlag ((V.rep p).scale a.val (V.up a.mod)) ((V.repFits p).scale a.mod)⟩

private theorem tiny_scale_scale {a : ℝˢ} (m : g.Mod a) {ma : G.Mod a}
    (hx : X.Fits g) (e : V.Tiny (X.d₁ Y)) :
    V.Tiny ((X.scale a ma).d₁ (Y.scale (g.res a).val (V.up (g.res a).mod))) := by
  let b := g.res a
  have mb := V.up b.mod
  obtain ⟨_,_,n,x⟩ := hx.bound
  have k := (X.scale a ma).d₁_triangle (X.scale b.val mb) (Y.scale b.val mb)
  rw [Flag.d₁_scale] at k
  have l := x.d₁_scale_le (ma := ma) (mb := mb) (V.up n)
  unfold b at k l
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := Scale.R.val (Scale.res g a)
   have q3 := @up G _ κ C V _ (@Scale.R.mod g (Scale.res g a))
   let q4 := Flag.d₁ (Flag.scale X a ma) (Flag.scale Y q2 q3)
   let q5 := Scale.res G q2
   let q6 := |Scale.R.val (Scale.res G a - q5)|
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Scale.R.val q5
   let q10 := Scale.R.val (Scale.res G a) - q9
   let q11 := Tropic.Op.sub q8 q6 q10
   let q12 := Scale.R.val (Flag.d₁ X Y)
   let q13 := Scale.R.val q4
   let q14 := |Scale.res G a - q5|
   let q15 := Scale.R.val (dim V.carrier)
   let q16 := @max (NSA.Obj.El (fixed ℝ)) _ q9 (@Scale.R.val G 0)
   let q17 := Tropic.Step.zero q8
   let q18 := Tropic.Op.sub q8 q16 q17
   let q19 := Scale.R.val V.unit
   let q20 := Tropic.Step.one q8
   let q21 := Tropic.Op.inv q8 q19
   let q22 := q13 / q19
   let q23 := a - q2
   let q24 := q2 - q9
   let q25 := Scale.R.val (Flag.d₁ (Flag.scale X a ma) (Flag.scale Y q2 mb))
   let q26 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q25
   let q27 := Scale.R.val (Scale.res G qi1)
   let q28 := Tropic.Op.sub q8 q6 (Tropic.Op.neg q8 q10)
   let q29 := a - Scale.R.val (Scale.res G a)
   let q30 : (Tropic.Basis q8) := { base := 35, env := Tropic.fork q8 17 (Tropic.fork q8 8 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q10) (Tropic.fork q8 2 (fun h => q6) fun h => Scale.R.val (Flag.d₁
                                      (Flag.scale X a ma) (Flag.scale X q2 mb)))) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => Scale.R.val (max q5 0) * q12) fun h => Scale.R.val (Flag.d₁ (Flag.scale X a ma)
                                      (Flag.scale X q2 mb)) + Scale.R.val (max q5 0 * Flag.d₁ X Y)) (Tropic.fork q8 6 (fun h => Tropic.Op.sub q8 q13 (Scale.R.val (Flag.d₁ (Flag.scale X a ma) (Flag.scale X q2 mb)) + Scale.R.val
                                      (max q5 0 * Flag.d₁ X Y))) (Tropic.fork q8 7 (fun h => q13) fun h => Tropic.Op.sub q8 (Scale.R.val (Flag.d₁ (Flag.scale X a ma) (Flag.scale X q2 mb))) (Scale.R.val (q14 * Scale.res G qi1) * q15)))))
                                      (Tropic.fork q8 12 (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => Scale.R.val (q14 * Scale.res G qi1) * q15) fun h => q18) (Tropic.fork q8 11 (fun h => q17) fun h => q16)) (Tropic.fork q8 14
                                      (Tropic.fork q8 13 (fun h => q12 / q19) fun h => q20) (Tropic.fork q8 15 (fun h => q21) (Tropic.fork q8 16 (fun h => q22) fun h => a))))) (Tropic.fork q8 26 (Tropic.fork q8 21 (Tropic.fork q8 19
     (Tropic.fork q8 18 (fun h => q12) fun h => q23) (Tropic.fork q8 20 (fun h => Tropic.Op.sub q8 q16 q9) fun h => q9)) (Tropic.fork q8 23 (Tropic.fork q8 22 (fun h => q2) fun h => q24) (Tropic.fork q8 24 (fun h => q19) (Tropic.fork q8 25
     (fun h => q15) fun h => q15 / q19)))) (Tropic.fork q8 30 (Tropic.fork q8 28 (Tropic.fork q8 27 (fun h => q26) fun h => q27) (Tropic.fork q8 29 (fun h => Scale.R.val q14 * q27) fun h => qi1)) (Tropic.fork q8 32 (Tropic.fork q8 31
     (fun h => qi1 - q27) fun h => Tropic.Op.neg q8 q10) (Tropic.fork q8 33 (fun h => q28) (Tropic.fork q8 34 (fun h => Scale.R.val (Scale.res G a)) fun h => q29))))) }
   have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) (Tropic.Op.subRow q8 q6 q10)
   have q32 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q31)
   let q34 := Tropic.Step.two q8
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) (Tropic.Op.subRow q8 a q2)
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q9 _ (@Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 34 _ 35 rfl rfl)
     (@Tropic.Op.subRow q8 _ q9))) _ q36
   have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) (Tropic.Op.subRow q8 q2 q9)
   have q39 := Tropic.Lin.rzPlus _ _ _ q38 _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 q29 _ (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 34 _ 35 rfl rfl) a _
     (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) (@Tropic.Op.subRow q8 a _)))
   have q40 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39)
   have q42 := Tropic.spot_intro q8 q30 31 (qi1 - q27) 35 rfl rfl
   have q48 := fun (q44 : Tropic.Good q8 false false q19) => have q45 := (Iff.mpr (Tropic.Step.inv_good q8 q19 q21 rfl false false) q44 :); have q46 := (Iff.mp (Tropic.Step.inv_good q8 q19 q21 rfl true true)
     (Tropic.Step.of_zero _ _ true q45) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q19) (¬Tropic.Good q8 true true q19) (Tropic.Op.ltNot q8 q17 q19) (Iff.mp (@RTrop.lt G 0 V.unit) (@pos G κ C g V)) q46 :)
   have q49 := Tropic.Step.cmp_link q8 (Scale.v G) q19 q20 (@Scale.R.mod G V.unit) q48
   let q50 := Tropic.Mag.join q8 (Scale.v G) (Scale.v g)
   have q51 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q50)
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q30 _ _ (@Tropic.spot_intro q8 q30 3 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 4 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 5 _ 35 rfl rfl) rfl) _ (@Tropic.Lin.rzPlus q8 q30 _
     (@Tropic.Lin.radd q8 q30 _ _ (@Tropic.spot_intro q8 q30 6 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 5 _ 35 rfl rfl) q13 _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) (@Tropic.Op.subRow q8 q13 _)) _ (@Tropic.Lin.radd q8 q30 _ _
     (@Tropic.spot_intro q8 q30 8 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 3 _ 35 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
   have q59 := Tropic.spot_intro q8 q30 13 (q12 / q19) 35 rfl rfl
   have q71 := fun (q69 : Tropic.Good q8 false false q21) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q19) (¬Tropic.Good q8 true true q19) (Tropic.Op.ltNot q8 q17 q19) (Iff.mp (@RTrop.lt G 0 V.unit) (@pos G κ C g V))
     (@Iff.mp _ _ (Tropic.Step.inv_good q8 q19 q21 rfl true true) (@Tropic.Step.of_zero q8 q21 _ q69))
   have q73 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl)
   have q74 := Tropic.Mag.ofUnit _ _ q50 _ (Tropic.Mag.negUnit _ _ _ q73)
   have q82 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q50)
   have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q30 _ _ (@Tropic.spot_intro q8 q30 20 _ 35 rfl rfl) q9 _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) q16 _ (Tropic.spot_intro q8 q30 12 q16 35 rfl rfl)
     (@Tropic.Op.subRow q8 q16 q9)) _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 q18 _ (Tropic.spot_intro q8 q30 10 q18 35 rfl rfl) q17 _ (@Tropic.spot_intro q8 q30 11 q17 35 rfl rfl) q16 _
     (Tropic.spot_intro q8 q30 12 q16 35 rfl rfl) (@Tropic.Op.subRow q8 q16 q17)))
   have q94 := Tropic.Lin.rzPlus _ _ _ q93 _ (@Tropic.Lin.rzPlus q8 q30 _ (@Tropic.Lin.rzNeg q8 q30 _ q36) _ (@Tropic.Lin.rzNeg q8 q30 _ q38))
   have q95 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q17)
   have q96 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q8 q30 11 q17 35 rfl rfl) q95
   have q98 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q73)
   have q102 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 q18 _ (Tropic.spot_intro q8 q30 10 q18 35 rfl rfl) q17 _ (Tropic.spot_intro q8 q30 11 q17 35 rfl rfl) q16 _
     (Tropic.spot_intro q8 q30 12 q16 35 rfl rfl) (@Tropic.Op.subRow q8 q16 q17)))
   have q103 := Tropic.Lin.ofGood _ _ false q16 false _ _ (Tropic.spot_intro q8 q30 11 q17 35 rfl rfl) rfl
   have q157 := Tropic.spot_intro q8 q30 6 (Tropic.Op.sub q8 q13 (Scale.R.val (Flag.d₁ (Flag.scale X a ma) (Flag.scale X q2 mb)) + Scale.R.val (max q5 0 * Flag.d₁ X Y))) 35 rfl rfl
   have q158 := @Iff.mp (q25 ≤ Scale.R.val (Flag.d₁ (Flag.scale X a ma) (Flag.scale X q2 mb) + max q5 0 * Flag.d₁ X Y)) (Tropic.Good q8 true true (Tropic.Op.sub q8 q13 (Scale.R.val (Flag.d₁ (Flag.scale X a ma)
     (Flag.scale X q2 mb)) + Scale.R.val (max q5 0 * Flag.d₁ X Y)))) (@Tropic.Op.leSub q8 q13 _) (@Iff.mp _ _ (@RTrop.le G _ _) k)
   have q159 := Tropic.spot_intro q8 q30 8 (Tropic.Op.sub q8 (Scale.R.val (Flag.d₁ (Flag.scale X a ma) (Flag.scale X q2 mb))) (Scale.R.val (q14 * Scale.res G qi1) * q15)) 35 rfl rfl
   have q160 := @Iff.mp (Scale.R.val (Flag.d₁ (Flag.scale X a ma) (Flag.scale X q2 mb)) ≤ Scale.R.val (q14 * Scale.res G qi1 * dim V.carrier)) (Tropic.Good q8 true true (Tropic.Op.sub q8 (Scale.R.val (Flag.d₁ (Flag.scale X a ma)
     (Flag.scale X q2 mb))) (Scale.R.val (q14 * Scale.res G qi1) * q15))) (@Tropic.Op.leSub q8 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) l)
   have q164 := @Flag.d₁_nonneg G κ C V.carrier (Flag.scale X a ma) (Flag.scale Y q2 mb)
   have q165 := @Iff.mp _ (Tropic.Good q8 true false q13) (@RTrop.le G _ _) q164
   have q175 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q30 24 q19 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 15 q21 35 rfl rfl) rfl q48
   have q199 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 24 q19 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod G V.unit) q48 q82
   have q207 := Tropic.Lin.ofZero _ _ false q26 _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 q26 _ (Tropic.spot_intro q8 q30 27 q26 35 rfl rfl) q13 _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) q17 _
     (Tropic.spot_intro q8 q30 11 q17 35 rfl rfl) (@Tropic.Op.subRow q8 q17 q13)))
   have q208 := Tropic.Lin.ofGood _ _ false q26 true _ _ (Tropic.spot_intro q8 q30 11 q17 35 rfl rfl) rfl
   have q224 := Tropic.Lin.ofZero _ _ false q27 _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 _ _ q42 q27 _ (Tropic.spot_intro q8 q30 28 q27 35 rfl rfl) qi1 _ (Tropic.spot_intro q8 q30 30 qi1 35 rfl rfl)
     (@Tropic.Op.subRow q8 qi1 q27)))
   have q234 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q30 _ (@Tropic.Lin.radd q8 q30 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q9 _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 34 _ 35 rfl rfl)
     (@Tropic.Op.subRow q8 _ q9)) _ (@Tropic.Lin.rzNeg q8 q30 _ q36)) _ (@Tropic.Lin.rzPlus q8 q30 _ (@Tropic.Lin.rzNeg q8 q30 _ q38) _ (@Tropic.Lin.radd q8 q30 q29 _ (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) _ _
     (@Tropic.spot_intro q8 q30 34 _ 35 rfl rfl) a _ (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) (@Tropic.Op.subRow q8 a _)))
   have q237 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 _ _ (@Tropic.spot_intro q8 q30 32 _ 35 rfl rfl) q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q17 _
     (Tropic.spot_intro q8 q30 11 q17 35 rfl rfl) (@Tropic.Op.negRow q8 q10))) _ (@Tropic.Lin.rzPlus q8 q30 _ (Tropic.Lin.rzNeg _ _ _ q31) _ (@Tropic.Lin.radd q8 q30 q28 _ (@Tropic.spot_intro q8 q30 33 q28 35 rfl rfl) _ _
     (@Tropic.spot_intro q8 q30 32 _ 35 rfl rfl) q6 _ (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) (@Tropic.Op.subRow q8 q6 _)))
   have q238 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q17)
   have q239 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q30 11 q17 35 rfl rfl) q238
   have q240 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q237) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q239
   have q268 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 24 q19 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod G V.unit) q48 (Tropic.Mag.rootMark q8 (Scale.v G))
   have q321 := Tropic.checked q8 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 21)) (Tropic.Pack.spot (Nat.pow 35 23)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 22)) 1))) 35 rfl rfl
   have q392 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q8 q30 _ (@Tropic.Lin.radd q8 q30 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q9 _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) _ _
     (@Tropic.spot_intro q8 q30 34 _ 35 rfl rfl) (@Tropic.Op.subRow q8 _ q9)) _ (@Tropic.Lin.radd q8 q30 q29 _ (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 34 _ 35 rfl rfl) a _
     (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) (@Tropic.Op.subRow q8 a _)))
   have q489 := fun (q473 : ¬Tropic.Cmp q8 (Scale.v G) q2 q20) => have q480 := (fun (q475 : Tropic.Cmp q8 q34 q2 a) => have q476 := (Tropic.Step.cmp_link _ _ _ _ q475 (Tropic.Step.cmp_z _ _ _ _ q473) :);
     have q477 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) ma q476 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q478 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) q475 (Tropic.Step.cmp_z _ _ _ _ q473) (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q479 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q473 q49 _ (Tropic.Mag.plus _ _ _ _ q477 _ q478) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q479 :) :);
     have q481 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) q480 :); have q486 := (fun (q474 : ¬Tropic.Cmp q8 q34 q2 q23) => have q482 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q474 :); have q483 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) q481 (Tropic.Pack.spot (Nat.pow 35 19)) q482 :); have q484 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q8 q30 _ q2 _ (@Tropic.Lin.rzNeg q8 q30 _ q36)) _ q483 :); (Tropic.Lin.finish q8 q30 false q2 true (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))
     (Tropic.Pack.spot (Nat.pow 35 19)))) q484 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q473) :) :); have q487 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q486) (Tropic.Step.cmp_z _ _ _ _ q473) :);
     have q488 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) q487 _
     (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.strong q8 q30 _ _ q20 _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q2 _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q473 q49) _ (@Tropic.Mag.weak q8 q30 _ q34 q2 _
     (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q23 _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) (Classical.byContradiction q486) (Tropic.Step.cmp_z _ _ _ _ q473) (Tropic.Mag.twoMark q8 (Scale.v g))))
     (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q488 :)
   have q490 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q489)
   have q491 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q20 q24) (@Iff.refl _) q490
   have q507 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 q28 _ (Tropic.spot_intro q8 q30 33 q28 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 32 _ 35 rfl rfl) q6 _
     (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) (@Tropic.Op.subRow q8 q6 _)))
   have q508 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q30 _ _ (@Tropic.spot_intro q8 q30 32 _ 35 rfl rfl) q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q17 _ (Tropic.spot_intro q8 q30 11 q17 35 rfl rfl)
     (@Tropic.Op.negRow q8 q10)) _ q507
   have q509 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q8 q30 11 q17 35 rfl rfl) q95
   have q510 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q508) (Tropic.Pack.spot (Nat.pow 35 11)) q509
   have q521 := Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q8 q30 11 q17 35 rfl rfl) rfl
   have q522 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q30 _ q10 _ q237) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q521
   have q578 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q30 _ _ (@Tropic.spot_intro q8 q30 32 _ 35 rfl rfl) q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q17 _ (Tropic.spot_intro q8 q30 11 q17 35 rfl rfl)
     (@Tropic.Op.negRow q8 q10)) _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 q28 _ (Tropic.spot_intro q8 q30 33 q28 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 32 _ 35 rfl rfl) q6 _ (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl)
     (@Tropic.Op.subRow q8 q6 _)))
   have q579 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q8 q30 11 q17 35 rfl rfl) rfl
   have q580 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q578) (Tropic.Pack.spot (Nat.pow 35 11)) q579
   have q593 := fun (q1 : ¬Tiny V q4) => have q63 := (fun (q62 : ¬Tropic.Cmp q8 (Scale.v g) q20 q22) => q1 (@Iff.mpr _ _ (@Iff.refl _) q62) :); have q66 := (fun (q61 : Tropic.Good q8 false false q13) =>
     have q64 := (Tropic.Step.prod_left q8 q13 q21 q22 (Tropic.Op.divRow q8 q13 q19) q61 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q49 q64 :) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 16 q22 35 rfl rfl) (Classical.byContradiction q63) q49 q51 :); have q76 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q30 q50 _
     (@Tropic.Mag.ofMul q8 q30 q13 _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) q21 _ (@Tropic.spot_intro q8 q30 15 q21 35 rfl rfl) q22 _ (@Tropic.spot_intro q8 q30 16 q22 35 rfl rfl) (Tropic.Op.divRow q8 q13 q19)
     (@Tropic.Step.cmp_link q8 _ q20 q22 (Classical.byContradiction q63) q49))) _ q75 :); have q99 := (Tropic.Mag.plus _ _ _ _ q98 _ (@Tropic.Mag.ofUnit q8 q30 _ _ (@Tropic.Mag.ofMul q8 q30 q13 _
     (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) q21 _ (@Tropic.spot_intro q8 q30 15 q21 35 rfl rfl) q22 _ (Tropic.spot_intro q8 q30 16 q22 35 rfl rfl) (Tropic.Op.divRow q8 q13 q19) (@Tropic.Step.cmp_link q8 _ q20 q22
     (Classical.byContradiction q63) q49))) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 16 q22 35 rfl rfl) (Classical.byContradiction q63) q49
     (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q147 := (Tropic.Mag.plus _ _ _ _ q74 _ (@Tropic.Mag.ofUnit q8 q30 q50 _ (@Tropic.Mag.ofMul q8 q30 q13 _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) q21 _
     (@Tropic.spot_intro q8 q30 15 q21 35 rfl rfl) q22 _ (Tropic.spot_intro q8 q30 16 q22 35 rfl rfl) (Tropic.Op.divRow q8 q13 q19) (@Tropic.Step.cmp_link q8 _ q20 q22 (Classical.byContradiction q63) q49))) :); have q154 := (fun
     (q57 : Tropic.Promo q8 true q13 (Scale.R.val (max q5 0) * q12)) => have q68 := (fun (q60 : Tropic.Good q8 false false q12) => Tropic.Step.cmp_link _ q34 _ _ (@Tropic.Step.promo_cmp q8 q13 _ _ q57) q66
     (@Tropic.Step.prod_right q8 q16 q12 _ rfl q60) :); have q72 := (Tropic.Step.prod_nz q8 q12 q21 (q12 / q19) (Tropic.Op.divRow q8 q12 q19) q68 q71 :); have q77 := (Tropic.Mag.ofUnit _ _ q50 _ (@Tropic.Mag.negUnit q8 q30 _
     (@Tropic.Mag.ofMul q8 q30 q12 _ (@Tropic.spot_intro q8 q30 18 q12 35 rfl rfl) q21 _ (@Tropic.spot_intro q8 q30 15 q21 35 rfl rfl) _ _ q59 (Tropic.Op.divRow q8 q12 q19) q72)) :); have q78 := (Tropic.Mag.ofUnit _ _ q50 _
     (@Tropic.Mag.ofMul q8 q30 q16 _ (@Tropic.spot_intro q8 q30 12 q16 35 rfl rfl) q12 _ (@Tropic.spot_intro q8 q30 18 q12 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 4 _ 35 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q34 q13 _
     (@Tropic.Step.promo_cmp q8 q13 _ _ q57) q66)) :); have q81 := (fun (q79 : Tropic.Good q8 false false q16) => Tropic.Step.cmp_link _ q34 _ _ (@Tropic.Step.promo_cmp q8 q13 _ _ q57) q66 (@Tropic.Step.prod_left q8 q16 q12 _ rfl q79) :);
     have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 12 q16 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod G (max q5 0)) q81 q82 :); have q84 := (Tropic.Mag.plus _ _ _ _ q83 _
     (@Tropic.Mag.weak q8 q30 q50 q34 q13 _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 4 _ 35 rfl rfl) (@Tropic.Step.promo_cmp q8 q13 _ _ q57) q66 (@Tropic.Mag.twoMark q8 q50)) :);
     have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q77 _ q78) _ q84 :); have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q76) _ q85 :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ q59 _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) q72 _ q86 (@Tropic.checked q8 q30 _ 35 rfl rfl) :); have q89 := (fun (q58 : ¬Tropic.Cmp q8 (Scale.v G) q2 q20) => have q88 := (Tropic.Mag.joinOut _ _ _ _
     (@Tropic.Mag.forceOut q8 q30 q50 _ q20 _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q2 _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q58 q49 _ (@Tropic.Mag.weak q8 q30 q50 _ q2 _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q20 _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod g (Scale.res g a)) (@Tropic.Step.cmp_z q8 _ q2 q20 q58) q51) (@Tropic.checked q8 q30 _ 35 rfl rfl)) q87 :); (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Op.impApp _ _
     (@Scale.res_approx G q2) (Classical.byContradiction q89) :); have q91 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q20 q24) (@Iff.refl _) q90 :); have q107 := (fun (q101 : ¬Tropic.Cmp q8 q34 q16 q18) =>
     have q104 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q30 10 q18 35 rfl rfl) q101 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 11)) q103 (Tropic.Pack.spot (Nat.pow 35 10)) q104 :);
     (Tropic.Lin.finish q8 q30 false q16 false (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.spot_intro q8 q30 12 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10))
     (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q105) 0
     (@Tropic.checked q8 q30 _ 35 rfl rfl) q81 :) :); have q108 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q107) q81 :); have q112 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (@Tropic.Mag.negUnit q8 q30 _
     (@Tropic.Mag.ofMul q8 q30 q12 _ (@Tropic.spot_intro q8 q30 18 q12 35 rfl rfl) q21 _ (@Tropic.spot_intro q8 q30 15 q21 35 rfl rfl) _ _ q59 (Tropic.Op.divRow q8 q12 q19) q72)) :); have q113 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _
     (@Tropic.Mag.ofMul q8 q30 q16 _ (Tropic.spot_intro q8 q30 12 q16 35 rfl rfl) q12 _ (@Tropic.spot_intro q8 q30 18 q12 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 4 _ 35 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q34 q13 _
     (@Tropic.Step.promo_cmp q8 q13 _ _ q57) q66)) :); have q114 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 4 _ 35 rfl rfl) (@Tropic.Step.promo_cmp q8 q13 _ _ q57) q66
     (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 12 q16 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 10 q18 35 rfl rfl) (Classical.byContradiction q107) q81 (Tropic.Mag.twoMark q8
     (Scale.v g)) :); have q120 := (fun (q97 : Tropic.Promo q8 true q18 a) => have q109 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q97) q108 :); have q110 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) m q109 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q111 := (Tropic.Mag.plus _ _ _ _ q99 _ (Tropic.Mag.plus _ _ _ _ q100 _ q110) :);
     have q116 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q30 10 q18 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q97) q108 (Tropic.Mag.twoMark q8 (Scale.v g)) :);
     have q117 := (Tropic.Mag.plus _ _ _ _ q114 _ (Tropic.Mag.plus _ _ _ _ q115 _ q116) :); have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q112 _ q113) _ q117 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ q59 _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) q72 _ (Tropic.Mag.plus _ _ _ _ q111 _ q118) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :);
     have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 11)) q96 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 17))) q121 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q94) _ q122 :); have q126 := (fun (q124 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q16 q9)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q107) q81 (Tropic.Op.maxComp q8 q9 q17 q124) :); have q127 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q126) :); have q128 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
     (@Tropic.spot_intro q8 q30 20 _ 35 rfl rfl) q127 :); have q135 := (fun (q129 : Tropic.Promo q8 false q18 q23) => have q130 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q129) q108 :);
     have q131 := (Tropic.Mag.strong _ _ (Scale.v g) _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) q130 :);
     have q132 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q113 _ q131) _ (@Tropic.Mag.plus q8 q30 _ _ q114 _ (@Tropic.Mag.plus q8 q30 _ _ q115 _ (@Tropic.Mag.weak q8 q30 _ q34 q18 _
     (Tropic.spot_intro q8 q30 10 q18 35 rfl rfl) q23 _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q129) q108 (Tropic.Mag.twoMark q8 (Scale.v g))))) :); have q133 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q8 q30 _ _ q99 _ (@Tropic.Mag.plus q8 q30 _ _ q100 _ q112)) _ q132 :); have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _ q59 _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) q72 _ q133
     (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q134 :) :); have q136 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q135 :); have q143 := (fun
     (q140 : Tropic.Good q8 true true q18) => have q141 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q8 q9 q17) q140 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q107) q81 q141 :) :); have q145 := (fun
     (q92 : ¬Tropic.Promo q8 false q18 q24) => have q137 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q92 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 19)) q136
     (Tropic.Pack.spot (Nat.pow 35 23)) q137 :); have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))) q128 _ q138 :); (Tropic.Lin.finish q8 q30 true q18 true (Tropic.Pack.spot (Nat.pow 35 10))
     (Tropic.spot_intro q8 q30 10 q18 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 21)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 23)))))
     (Tropic.Lin.plus _ _ _ _ _ q123 _ q139) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q143 :) :); have q146 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q145) :); have q148 := (Tropic.Mag.plus _ _ _ _ q147 _
     (@Tropic.Mag.plus q8 q30 q50 _ q75 _ q77) :); have q149 := (Tropic.Mag.strong _ _ q50 _ _ _ q59 _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) q72 :); have q150 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q8 q30 q50 q34 q13 _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 4 _ 35 rfl rfl) (@Tropic.Step.promo_cmp q8 q13 _ _ q57) q66 (@Tropic.Mag.twoMark q8 q50)) _
     (@Tropic.Mag.plus q8 q30 q50 _ (@Tropic.Mag.weak q8 q30 q50 q34 q16 _ (Tropic.spot_intro q8 q30 12 q16 35 rfl rfl) q18 _ (Tropic.spot_intro q8 q30 10 q18 35 rfl rfl) (Classical.byContradiction q107) q81 (@Tropic.Mag.twoMark q8 q50)) _
     (@Tropic.Mag.weak q8 q30 q50 q34 q18 _ (Tropic.spot_intro q8 q30 10 q18 35 rfl rfl) q24 _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q146 q108 (@Tropic.Mag.twoMark q8 q50))) :); have q151 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q149 _ q78) _ q150 :); have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q91
     (Tropic.Step.cmp_link _ q34 _ _ q146 q108) _ (Tropic.Mag.plus _ _ _ _ q148 _ q151) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q152 q87) :) :);
     have q155 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q30 4 _ 35 rfl rfl) q154 :); have q156 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q56) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 4))) q155 :); have q168 := (fun (q163 : Tropic.Good q8 true true q13) => have q166 := (Tropic.Step.prod_left q8 q13 q21 q22 (Tropic.Op.divRow q8 q13 q19) (Tropic.Step.sign_zero _ _ q165 q163) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q49 q166 :) :); have q170 := (fun (q55 : ¬Tropic.Promo q8 true q13 (Scale.R.val (q14 * Scale.res G qi1) * q15)) => have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 9))) (@Tropic.Lin.ofNotPromo q8 q30 q13 _ _ _ (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q159 q160) :);
     have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q157 q158) _ q161 :); (Tropic.Lin.finish q8 q30 true q13 true (Tropic.Pack.spot (Nat.pow 35 7))
     (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Lin.plus _ _ _ _ _ q156 _ q162) 0
     (@Tropic.checked q8 q30 _ 35 rfl rfl) q168 :) :); have q171 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q170) :); have q173 := (fun (q54 : Tropic.Good q8 false false q6) => Tropic.Step.cmp_link _ q34 _ _ q171 q66
     (@Tropic.Step.prod_left q8 _ q15 _ rfl (@Tropic.Step.prod_left q8 q6 q27 _ rfl q54)) :); have q178 := (fun (q176 : Tropic.Good q8 false false q15) => Tropic.Step.cmp_link _ q34 _ _ q171 q66
     (@Tropic.Step.prod_right q8 _ q15 _ rfl q176) :); have q179 := (Tropic.Step.prod_nz q8 q15 q21 (q15 / q19) (Tropic.Op.divRow q8 q15 q19) q178 q71 :); have q180 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q8 q30 25 q15 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 15 q21 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 26 _ 35 rfl rfl) (Tropic.Op.divRow q8 q15 q19) q179 :); have q181 := (Tropic.Mag.ofUnit _ _ q50 _
     (Tropic.Mag.negUnit _ _ _ q180) :); have q182 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q50 _ q175) _ q181 :); have q183 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q74 3) _ q182 :); have q188 := (fun (q185 : @Eq
     (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q25) => have q186 := (Tropic.Step.prod_left q8 q13 q21 q22 (Tropic.Op.divRow q8 q13 q19) (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q13) q185) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q63) q49 q186 :) :); have q189 := (Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (Iff.mpr (@Iff.refl _) q188) :); have q191 := (fun (q184 : ¬Tropic.Cmp q8 (Scale.v G) q20 q26) => @Iff.mp _ (¬¬Grow
     (Scale.v G) 1 q26) (@Iff.refl _) q189 (@Iff.mpr _ _ (@Iff.refl _) q184) :); have q192 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 27 q26 35 rfl rfl)
     (Classical.byContradiction q191) q49 q82 :); have q195 := (fun (q193 : Tropic.Good q8 false false (Scale.R.val q14 * q27)) => Tropic.Step.cmp_link _ q34 _ _ q171 q66 (@Tropic.Step.prod_left q8 _ q15 _ rfl q193) :);
     have q196 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 28 q27 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 29 _ 35 rfl rfl) rfl q195 :); have q197 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q50 _ q196) _ (@Tropic.Mag.ofUnit q8 q30 q50 _ (@Tropic.Mag.ofMul q8 q30 _ _ (@Tropic.spot_intro q8 q30 29 _ 35 rfl rfl) q15 _ (Tropic.spot_intro q8 q30 25 q15 35 rfl rfl) _ _
     (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q34 q13 _ q171 q66))) :); have q198 := (Tropic.Mag.plus _ _ _ _ q183 _ (Tropic.Mag.plus _ _ _ _ q192 _ q197) :); have q202 := (fun
     (q200 : Tropic.Good q8 false false q27) => Tropic.Step.cmp_link _ q34 _ _ q171 q66 (@Tropic.Step.prod_left q8 _ q15 _ rfl (@Tropic.Step.prod_right q8 q6 q27 _ rfl q200)) :); have q203 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 28 q27 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod G (Scale.res G qi1)) q202 q82 :); have q204 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 q30 26 _ 35 rfl rfl) _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod G (dim V.carrier / V.unit)) q179 q82 :); have q205 := (Tropic.Mag.plus _ _ _ _ q199 _ (Tropic.Mag.plus _ _ _ _ q204 _ q203) :); have q211 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q191) q49 :); have q213 := (fun (q206 : ¬Tropic.Cmp q8 q34 q26 q13) => have q209 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) q206 :);
     have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q208 (Tropic.Pack.spot (Nat.pow 35 7)) q209 :); (Tropic.Lin.finish q8 q30 false q26 true (Tropic.Pack.spot (Nat.pow 35 27))
     (Tropic.spot_intro q8 q30 27 q26 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Lin.plus _ _ _ _ _ q207 _ q210) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q211 :) :);
     have q214 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 27 q26 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) (Classical.byContradiction q213) q211 (Tropic.Mag.twoMark q8 q50) :);
     have q254 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ (@Tropic.Mag.ofMul q8 q30 q13 _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) q21 _ (Tropic.spot_intro q8 q30 15 q21 35 rfl rfl) q22 _
     (Tropic.spot_intro q8 q30 16 q22 35 rfl rfl) (Tropic.Op.divRow q8 q13 q19) (@Tropic.Step.cmp_link q8 _ q20 q22 (Classical.byContradiction q63) q49))) _ q100 :); have q255 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q98 2) _ q254 :); have q257 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ (@Tropic.Mag.ofMul q8 q30 _ _ (@Tropic.spot_intro q8 q30 29 _ 35 rfl rfl) q15 _
     (Tropic.spot_intro q8 q30 25 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q34 q13 _ q171 q66))) _ (@Tropic.Mag.weak q8 q30 _ q34 q13 _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) _ _
     (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) q171 q66 (Tropic.Mag.twoMark q8 (Scale.v g))) :); have q258 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ q196) _ q257 :); have q269 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 q30 _ _ (@Tropic.Mag.ofMul q8 q30 _ _ (@Tropic.spot_intro q8 q30 29 _ 35 rfl rfl) q15 _ (Tropic.spot_intro q8 q30 25 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) rfl
     (@Tropic.Step.cmp_link q8 q34 q13 _ q171 q66))) _ q268 :); have q270 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ _ q20 _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q26 _
     (Tropic.spot_intro q8 q30 27 q26 35 rfl rfl) (Classical.byContradiction q191) q49 (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.ofUnit q8 q30 _ _ q196)) _ q269 :); have q271 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q30 _ _
     (@Tropic.Mag.times q8 q30 _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ (Tropic.Mag.negUnit _ _ _ q73)) 3) _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ q175) _ (@Tropic.Mag.ofUnit q8 q30 _ _
     (Tropic.Mag.negUnit _ _ _ q180)))) _ q270 :); have q272 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q30 _ _ _ _ (@Tropic.spot_intro q8 q30 26 _ 35 rfl rfl) q20 _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod G
     (dim V.carrier / V.unit)) q179 (Tropic.Mag.rootMark q8 (Scale.v G))) _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ _ q27 _ (Tropic.spot_intro q8 q30 28 q27 35 rfl rfl) q20 _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl)
     (@Scale.R.mod G (Scale.res G qi1)) q202 (Tropic.Mag.rootMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q30 _ q34 q13 _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) q171 q66
     (@Tropic.Mag.twoMark q8 _))) :); have q276 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 27 q26 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) (Classical.byContradiction q213) q211 (Tropic.Mag.twoMark q8
     (Scale.v G)) :); have q493 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 27 q26 35 rfl rfl) (Classical.byContradiction q191) q49 (Tropic.Mag.rootMark q8 (Scale.v G)) :);
     have q494 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.ofMul q8 q30 _ _ (@Tropic.spot_intro q8 q30 29 _ 35 rfl rfl) q15 _ (Tropic.spot_intro q8 q30 25 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) rfl
     (@Tropic.Step.cmp_link q8 q34 q13 _ q171 q66)) :); have q495 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q196 :); have q496 := (Tropic.Mag.plus _ _ _ _ q493 _ (Tropic.Mag.plus _ _ _ _ q495 _ q494) :); have q497 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.times q8 q30 _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ (Tropic.Mag.negUnit _ _ _ q73)) 3) _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ q175) _ (@Tropic.Mag.ofUnit q8 q30 _ _
     (Tropic.Mag.negUnit _ _ _ q180)))) _ q496 :); have q498 := (Tropic.Mag.plus _ _ _ _ q268 _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ _ _ _ (@Tropic.spot_intro q8 q30 26 _ 35 rfl rfl) q20 _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod G (dim V.carrier / V.unit)) q179 (Tropic.Mag.rootMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q30 _ _ q27 _ (Tropic.spot_intro q8 q30 28 q27 35 rfl rfl) q20 _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod G (Scale.res G qi1)) q202 (Tropic.Mag.rootMark q8 (Scale.v G)))) :); have q543 := (fun (q225 : Tropic.Cmp q8 q34 q27 qi1) => have q256 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 q30 _ _ (Tropic.Mag.negUnit _ _ _ q180)) _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ _ _ _ (@Tropic.spot_intro q8 q30 26 _ 35 rfl rfl) q20 _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl)
     (@small_dim G g κ C V) q179 (Tropic.Mag.rootMark q8 (Scale.v g))) _ (@Tropic.Mag.weak q8 q30 _ _ qi1 _ (Tropic.spot_intro q8 q30 30 qi1 35 rfl rfl) q20 _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) n
     (@Tropic.Step.cmp_link q8 q34 q27 qi1 q225 q202) (Tropic.Mag.rootMark q8 (Scale.v g)))) :); have q459 := (fun (q230 : Tropic.Cmp q8 q34 q6 q11) => have q243 := (Tropic.Step.of_zero _ q28 true (@Tropic.Op.maxComp q8 q10 _
     (@Tropic.Step.cmp_link q8 q34 q6 q11 q230 q173)) :); have q244 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q30 33 q28 35 rfl rfl) q243 :); have q248 := (fun (q246 : Tropic.Good q8 true true q11) =>
     have q247 := (Tropic.Step.sign_zero _ q11 (@Tropic.Op.maxX q8 q10 _) q246 :); (Tropic.Step.cmp_link _ _ _ _ q230 q173 q247 :) :); have q250 := (fun (q236 : ¬Tropic.Promo q8 false q11 q10) =>
     have q241 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q236 :); have q242 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 1)) q241 2 :); have q245 := (Tropic.Lin.plus _ _ _ _ _ q242
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))) q244 :); (Tropic.Lin.finish q8 q30 true q11 true (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 32)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot
     (Nat.pow 35 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 1)) 2) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 33))))) (Tropic.Lin.plus _ _ _ _ _ q240 _ q245) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q248 :) :); have q251 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q250) :);
     have q252 := (Tropic.Step.cmp_link _ q34 _ _ q251 (Tropic.Step.cmp_link _ _ _ _ q230 q173) :); have q262 := (fun (q235 : Tropic.Promo q8 false q10 q23) => have q253 := (Tropic.Step.cmp_link _ q34 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q235) q252 :); have q259 := (Tropic.Mag.plus _ _ _ _ q258 _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q27 _
     (Tropic.spot_intro q8 q30 28 q27 35 rfl rfl) qi1 _ (Tropic.spot_intro q8 q30 30 qi1 35 rfl rfl) q225 q202 (Tropic.Mag.twoMark q8 (Scale.v g))) _ (@Tropic.Mag.weak q8 q30 _ q34 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q23 _
     (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q235) q252 (Tropic.Mag.twoMark q8 (Scale.v g)))) _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q6 _
     (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) q11 _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q230 q173 (Tropic.Mag.twoMark q8 (Scale.v g))) _ (@Tropic.Mag.weak q8 q30 _ q34 q11 _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q10 _
     (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q251 (Tropic.Step.cmp_link _ _ _ _ q230 q173) (Tropic.Mag.twoMark q8 (Scale.v g))))) :); have q260 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q255 _ q256) _ q259 :);
     have q261 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) q253 _ q260
     (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q261 :) :); have q263 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q262 :); have q264 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q10 _ q234) (Tropic.Pack.spot (Nat.pow 35 19)) q263 :); have q274 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q230 q173
     (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q275 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q251 (Tropic.Step.cmp_link _ _ _ _ q230 q173)
     (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q280 := (fun (q266 : Tropic.Promo q8 true q10 q29) => have q267 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q266) q252 :); have q273 := (Tropic.Mag.weak _ _ _ q34 _ _
     (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q266) q252 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q277 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q273 _ q274) _ (Tropic.Mag.plus _ _ _ _ q275 _ q276) :); have q278 := (Tropic.Mag.plus _ _ _ _ q271 _ (Tropic.Mag.plus _ _ _ _ q272 _ q277) :); have q279 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G a) ma)) q267 _ q278 (@Tropic.checked q8 q30 _ 35 rfl rfl) :);
     (Tropic.Mag.finish _ _ q279 :) :); have q281 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) q280 :); have q283 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q250) :);
     have q285 := (fun (q233 : ¬Tropic.Promo q8 false q10 q24) => have q265 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q233 :); have q282 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 35 23)) q265 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 35))) q281 :); (Tropic.Lin.finish q8 q30 true q10 false (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 34)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 35)) (Tropic.Pack.spot (Nat.pow 35 34)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))))) (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 35)))))
     (Tropic.Lin.plus _ _ _ _ _ q264 _ q282) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q283 :) :); have q286 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q285) :); have q378 := (fun (q287 : ¬Tropic.Good q8 false false a) =>
     have q300 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) ma q287 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q369 := (fun
     (q289 : Tropic.Promo q8 false q10 q24) => have q294 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q289) q252 :); have q295 := (Tropic.Mag.plus _ _ _ _ q272 _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.plus q8 q30 _ _
     (@Tropic.Mag.weak q8 q30 _ q34 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q24 _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q289) q252 (Tropic.Mag.twoMark q8 (Scale.v G))) _ q274) _
     (Tropic.Mag.plus _ _ _ _ q275 _ q276)) :); have q297 := (fun (q293 : ¬Tropic.Cmp q8 (Scale.v G) q20 q24) => have q296 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q293 q294 _ (Tropic.Mag.plus _ _ _ _ q271 _ q295) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q296 :) :); have q299 := (fun (q292 : Tropic.Cmp q8 (Scale.v G) q2 q20) =>
     @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q20 q24) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q292) (Classical.byContradiction q297) :); have q307 := (fun (q302 : Tropic.Cmp q8 q34 q2 q9) =>
     have q303 := (Tropic.Step.cmp_link _ _ _ _ q302 (Tropic.Step.cmp_z _ _ _ _ q299) :); have q304 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl)
     (@Scale.R.mod G q5) q303 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q305 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) q302
     (Tropic.Step.cmp_z _ _ _ _ q299) (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q306 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q299 q49 _
     (Tropic.Mag.plus _ _ _ _ q304 _ q305) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q306 :) :); have q308 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) q307 :);
     have q317 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) q307 :); have q344 := (fun (q313 : ¬Tropic.Good q8 true false q2) => have q323 := (fun (q316 : ¬Tropic.Cmp q8 q34 q2 q24) =>
     have q318 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q316 :); have q319 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 21)) q317 (Tropic.Pack.spot (Nat.pow 35 23)) q318 :);
     have q320 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q30 _ q2 _ (@Tropic.Lin.rzNeg q8 q30 _ q38)) _ q319 :); (Tropic.Lin.finish q8 q30 true q2 false (Tropic.Pack.spot (Nat.pow 35 22))
     (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 21)) (Tropic.Pack.spot (Nat.pow 35 23)))) q320 0 q321 q313 :) :); have q324 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) _ _
     (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) (Classical.byContradiction q323) (Tropic.Step.cmp_z _ _ _ _ q299) (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q328 := (fun (q315 : Tropic.Cmp q8 q34 q24 a) =>
     have q325 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) q315 q294 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q326 := (Tropic.Mag.plus _ _ _ _ q300 _
     (Tropic.Mag.plus _ _ _ _ q324 _ q325) :); have q327 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q299 q49 _ q326
     (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q327 :) :); have q329 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) q328 :); have q330 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q8 q30 _ q24 _ (@Tropic.Lin.rzPlus q8 q30 _ q36 _ q38)) (Tropic.Pack.spot (Nat.pow 35 17)) q329 :); have q336 := (fun (q331 : Tropic.Promo q8 true q24 q9) => have q332 := (Tropic.Step.cmp_link _ q34 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q331) q294 :); have q333 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod G q5) q332 (Tropic.Mag.rootMark q8
     (Scale.v G)) :); have q334 := (Tropic.Mag.plus _ _ _ _ q333 _ (@Tropic.Mag.plus q8 q30 _ _ q324 _ (@Tropic.Mag.weak q8 q30 _ q34 q24 _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q9 _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q331) q294 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q335 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _
     (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q299 q49 _ q334 (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q335 :) :); have q337 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) q336 :); have q341 := (fun (q314 : ¬Tropic.Promo q8 true q24 q23) => have q338 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q314 :);
     have q339 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))) q337 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q338 :); (Tropic.Lin.finish q8 q30 true q24 false (Tropic.Pack.spot (Nat.pow 35 23))
     (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))))) (Tropic.Pack.spot (Nat.pow 35 17)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) (Tropic.Lin.plus _ _ _ _ _ q330 _ q339) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q289) :) :); have q342 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q341) :); have q343 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) (Tropic.Step.cmp_link _ q34 _ _ q342 q294) _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.strong q8 q30 _ _ q20 _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q2 _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q299 q49) _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q24 _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q23 _
     (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q342 q294 (Tropic.Mag.twoMark q8 (Scale.v g))) _ (@Tropic.Mag.weak q8 q30 _ q34 q2 _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q24 _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl)
     (Classical.byContradiction q323) (Tropic.Step.cmp_z _ _ _ _ q299) (Tropic.Mag.twoMark q8 (Scale.v g))))) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q343 :) :); have q346 := (fun
     (q312 : Tropic.Good q8 true true q2) => have q345 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q344) q312 :); (Tropic.Step.cmp_z _ _ _ _ q299 q345 :) :); have q348 := (fun (q301 : ¬Tropic.Cmp q8 q34 q2 q24) =>
     have q309 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q301 :); have q310 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))) q308 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 23))) q309 :); have q311 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q30 _ q2 _ q38) _ q310 :); (Tropic.Lin.finish q8 q30 true q2 true (Tropic.Pack.spot (Nat.pow 35 22))
     (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))))) q311 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q346 :) :); have q349 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) (Classical.byContradiction q348) (Tropic.Step.cmp_z _ _ _ _ q299) (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q353 := (fun
     (q291 : Tropic.Cmp q8 q34 q24 a) => have q350 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) q291 q294 (Tropic.Mag.twoMark q8 (Scale.v G)) :);
     have q351 := (Tropic.Mag.plus _ _ _ _ q300 _ (Tropic.Mag.plus _ _ _ _ q349 _ q350) :); have q352 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _
     (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q299 q49 _ q351 (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q352 :) :); have q354 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) q353 :); have q355 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q30 _ q24 _ (@Tropic.Lin.rzPlus q8 q30 _ q36 _ q38)) (Tropic.Pack.spot (Nat.pow 35 17)) q354 :); have q361 := (fun
     (q356 : Tropic.Promo q8 true q24 q9) => have q357 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q356) q294 :); have q358 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod G q5) q357 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q359 := (Tropic.Mag.plus _ _ _ _ q358 _ (@Tropic.Mag.plus q8 q30 _ _ q349 _ (@Tropic.Mag.weak q8 q30 _ q34 q24 _
     (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q9 _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q356) q294 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q360 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q299 q49 _ q359 (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q360 :) :); have q362 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) q361 :); have q366 := (fun (q290 : ¬Tropic.Promo q8 true q24 q23) => have q363 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q290 :);
     have q364 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))) q362 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q363 :); (Tropic.Lin.finish q8 q30 true q24 false (Tropic.Pack.spot (Nat.pow 35 23))
     (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))))) (Tropic.Pack.spot (Nat.pow 35 17)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) (Tropic.Lin.plus _ _ _ _ _ q355 _ q364) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q289) :) :); have q367 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q366) :); have q368 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) (Tropic.Step.cmp_link _ q34 _ _ q367 q294) _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.strong q8 q30 _ _ q20 _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q2 _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q299 q49) _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q24 _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q23 _
     (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q367 q294 (Tropic.Mag.twoMark q8 (Scale.v g))) _ (@Tropic.Mag.weak q8 q30 _ q34 q2 _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q24 _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl)
     (Classical.byContradiction q348) (Tropic.Step.cmp_z _ _ _ _ q299) (Tropic.Mag.twoMark q8 (Scale.v g))))) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q368 :) :); have q370 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q369 :); have q374 := (fun (q288 : ¬Tropic.Promo q8 true q10 q29) => have q371 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) q288 :);
     have q372 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 23)) q370 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 35))) q371 :); (Tropic.Lin.finish q8 q30 true q10 false (Tropic.Pack.spot (Nat.pow 35 1))
     (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 21)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 34)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 35)) (Tropic.Pack.spot (Nat.pow 35 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))))) (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 35))))) (Tropic.Lin.plus _ _ _ _ _ q264 _ q372) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q283 :) :); have q375 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q374) :); have q376 := (Tropic.Mag.plus _ _ _ _ q272 _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q29 _
     (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) q375 q252 (Tropic.Mag.twoMark q8 (Scale.v G))) _ q274) _ (Tropic.Mag.plus _ _ _ _ q275 _ q276)) :); have q377 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G a) ma)) (Tropic.Step.cmp_link _ q34 _ _ q375 q252) _
     (Tropic.Mag.plus _ _ _ _ q271 _ q376) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q377 :) :); have q380 := (fun (q232 : Tropic.Cmp q8 q34 q24 a) => Tropic.Step.cmp_link _ _ _ _ q232
     (Tropic.Step.cmp_link _ q34 _ _ q286 q252) (Classical.byContradiction q378) :); have q381 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) q380 :); have q382 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q8 q30 _ q24 _ (@Tropic.Lin.rzPlus q8 q30 _ q36 _ q38)) (Tropic.Pack.spot (Nat.pow 35 17)) q381 :); have q386 := (Tropic.Mag.plus _ _ _ _ q272 _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.plus q8 q30 _ _
     (@Tropic.Mag.weak q8 q30 _ q34 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q24 _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q286 q252 (Tropic.Mag.twoMark q8 (Scale.v G))) _ q274) _ (Tropic.Mag.plus _ _ _ _ q275 _ q276)) :);
     have q388 := (fun (q385 : ¬Tropic.Cmp q8 (Scale.v G) q20 q24) => have q387 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q385
     (Tropic.Step.cmp_link _ q34 _ _ q286 q252) _ (Tropic.Mag.plus _ _ _ _ q271 _ q386) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q387 :) :); have q390 := (fun (q384 : Tropic.Cmp q8 (Scale.v G) q2 q20) => @Iff.mp _
     (¬Tropic.Cmp q8 (Scale.v G) q20 q24) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q384) (Classical.byContradiction q388) :); have q393 := (Tropic.Step.of_zero q8 a false (Classical.byContradiction q378) :);
     have q394 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q30 17 a 35 rfl rfl) q393 :); have q395 := (Tropic.Lin.plus _ _ _ _ _ q392 (Tropic.Pack.spot (Nat.pow 35 17)) q394 :); have q399 := (fun
     (q391 : ¬Tropic.Promo q8 true q10 q9) => have q396 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) q391 :); have q397 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 21))) q396 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 35))) q281 :); (Tropic.Lin.finish q8 q30 true q10 false (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 34)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 35)) (Tropic.Pack.spot (Nat.pow 35 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 35))))) (Tropic.Lin.plus _ _ _ _ _ q395 _ q397) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q283 :) :); have q400 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q399) :);
     have q401 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod G q5) (Tropic.Step.cmp_link _ q34 _ _ q400 q252) (Tropic.Mag.rootMark q8
     (Scale.v G)) :); have q408 := (fun (q403 : Tropic.Cmp q8 q34 q2 q9) => have q404 := (Tropic.Step.cmp_link _ _ _ _ q403 (Tropic.Step.cmp_z _ _ _ _ q390) :); have q405 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod G q5) q404 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q406 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) q403 (Tropic.Step.cmp_z _ _ _ _ q390) (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q407 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q390 q49 _ (Tropic.Mag.plus _ _ _ _ q405 _ q406) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q407 :) :);
     have q409 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) q408 :); have q420 := (fun (q418 : Tropic.Cmp q8 q34 q2 q9) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q8 q30 _ _ q20 _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q2 _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q390 q49 _ (@Tropic.Mag.plus q8 q30 _ _ q401 _ (@Tropic.Mag.weak q8 q30 _ q34 q2 _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q9 _
     (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) q418 (Tropic.Step.cmp_z _ _ _ _ q390) (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q30 _ 35 rfl rfl)) :); have q421 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) q420 :); have q435 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q285) :); have q441 := (fun (q414 : ¬Tropic.Good q8 true true q2) => have q426 := (fun
     (q417 : ¬Tropic.Cmp q8 q34 q2 q24) => have q422 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q417 :); have q423 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 21))) q421 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q422 :); have q424 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q30 _ q2 _ q38) _ q423 :); (Tropic.Lin.finish q8 q30 true q2 true (Tropic.Pack.spot
     (Nat.pow 35 22)) (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))))) q424 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q414 :) :);
     have q427 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) (Classical.byContradiction q426) (Tropic.Step.cmp_z _ _ _ _ q390) (Tropic.Mag.twoMark q8
     (Scale.v G)) :); have q431 := (fun (q416 : Tropic.Promo q8 true q24 q9) => have q428 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q416) (Tropic.Step.cmp_link _ q34 _ _ q286 q252) (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q429 := (Tropic.Mag.plus _ _ _ _ q401 _ (Tropic.Mag.plus _ _ _ _ q427 _ q428) :);
     have q430 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q390 q49 _ q429 (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q430 :) :);
     have q432 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) q431 :); have q437 := (fun (q415 : ¬Tropic.Promo q8 true q24 q23) => have q433 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q415 :); have q434 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))) q432 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q433 :);
     (Tropic.Lin.finish q8 q30 true q24 false (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 22))))) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))))
     (Tropic.Lin.plus _ _ _ _ _ q382 _ q434) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q435 :) :); have q438 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q437) :); have q439 := (Tropic.Step.cmp_link _ q34 _ _ q438
     (Tropic.Step.cmp_link _ q34 _ _ q286 q252) :); have q440 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) q439 _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.strong q8 q30 _ _ q20 _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q2 _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q390 q49) _
     (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q24 _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q23 _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q438 (Tropic.Step.cmp_link _ q34 _ _ q286 q252) (Tropic.Mag.twoMark q8
     (Scale.v g))) _ (@Tropic.Mag.weak q8 q30 _ q34 q2 _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q24 _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) (Classical.byContradiction q426) (Tropic.Step.cmp_z _ _ _ _ q390) (Tropic.Mag.twoMark q8
     (Scale.v g))))) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q440 :) :); have q443 := (fun (q413 : Tropic.Good q8 true false q2) => have q442 := (Tropic.Step.sign_zero _ _ q413 (Classical.byContradiction q441) :);
     (Tropic.Step.cmp_z _ _ _ _ q390 q442 :) :); have q445 := (fun (q402 : ¬Tropic.Cmp q8 q34 q2 q24) => have q410 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q402 :);
     have q411 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 21)) q409 (Tropic.Pack.spot (Nat.pow 35 23)) q410 :); have q412 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q30 _ q2 _
     (@Tropic.Lin.rzNeg q8 q30 _ q38)) _ q411 :); (Tropic.Lin.finish q8 q30 true q2 false (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 21)) (Tropic.Pack.spot
     (Nat.pow 35 23)))) q412 0 q321 q443 :) :); have q446 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) (Classical.byContradiction q445)
     (Tropic.Step.cmp_z _ _ _ _ q390) (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q450 := (fun (q383 : Tropic.Promo q8 true q24 q9) => have q447 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) _ _
     (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q383) (Tropic.Step.cmp_link _ q34 _ _ q286 q252) (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q448 := (Tropic.Mag.plus _ _ _ _ q401 _
     (Tropic.Mag.plus _ _ _ _ q446 _ q447) :); have q449 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q390 q49 _ q448
     (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q449 :) :); have q451 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 21 q9 35 rfl rfl) q450 :); have q455 := (fun
     (q231 : ¬Tropic.Promo q8 true q24 q23) => have q452 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q231 :); have q453 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 21))) q451 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q452 :); (Tropic.Lin.finish q8 q30 true q24 false (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))))) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) (Tropic.Lin.plus _ _ _ _ _ q382 _ q453) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q435 :) :); have q456 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q455) :);
     have q457 := (Tropic.Step.cmp_link _ q34 _ _ q456 (Tropic.Step.cmp_link _ q34 _ _ q286 q252) :); have q458 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) q457 _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.strong q8 q30 _ _ q20 _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q2 _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q390 q49) _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q24 _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q23 _
     (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q456 (Tropic.Step.cmp_link _ q34 _ _ q286 q252) (Tropic.Mag.twoMark q8 (Scale.v g))) _ (@Tropic.Mag.weak q8 q30 _ q34 q2 _ (Tropic.spot_intro q8 q30 22 q2 35 rfl rfl) q24 _
     (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) (Classical.byContradiction q445) (Tropic.Step.cmp_z _ _ _ _ q390) (Tropic.Mag.twoMark q8 (Scale.v g))))) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q458 :) :);
     have q460 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q459 :); have q463 := (fun (q228 : ¬Tropic.Cmp q8 q34 q6 q10) => have q229 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q228 :); have q461 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 1)) q229 (Tropic.Pack.spot (Nat.pow 35 0)) q460 :); (Tropic.Lin.finish q8 q30 false q6 false (Tropic.Pack.spot
     (Nat.pow 35 2)) (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q461) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q173 :) :);
     have q464 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q463) q173 :); have q469 := (fun (q227 : Tropic.Promo q8 true q10 q23) => have q465 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q227) q464 :);
     have q466 := (Tropic.Mag.plus _ _ _ _ q258 _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q27 _ (Tropic.spot_intro q8 q30 28 q27 35 rfl rfl) qi1 _ (Tropic.spot_intro q8 q30 30 qi1 35 rfl rfl) q225 q202
     (Tropic.Mag.twoMark q8 (Scale.v g))) _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q23 _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q227) q464 (Tropic.Mag.twoMark q8 (Scale.v g))) _ (@Tropic.Mag.weak q8 q30 _ q34 q6 _ (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl)
     (Classical.byContradiction q463) q173 (Tropic.Mag.twoMark q8 (Scale.v g))))) :); have q467 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q255 _ q256) _ q466 :); have q468 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) q465 _ q467 (@Tropic.checked q8 q30 _ 35 rfl rfl) :);
     (Tropic.Mag.finish _ _ q468 :) :); have q470 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q469 :); have q471 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q30 _ q10 _
     (Tropic.Lin.rzPlus _ _ _ q37 _ q39)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q470 :); have q502 := (fun (q472 : Tropic.Promo q8 true q10 q24) => have q492 := (Tropic.Step.cmp_link _ q34 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q472) q464 :); have q499 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q13 _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) _ _
     (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) q171 q66 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q30 _ q34 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q24 _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q472) q464 (Tropic.Mag.twoMark q8 (Scale.v G)))) _ (@Tropic.Mag.plus q8 q30 _ _ q276 _ (@Tropic.Mag.weak q8 q30 _ q34 q6 _ (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) q10 _
     (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) (Classical.byContradiction q463) q173 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q500 := (Tropic.Mag.plus _ _ _ _ q497 _ (Tropic.Mag.plus _ _ _ _ q498 _ q499) :);
     have q501 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q491 q492 _ q500 (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q501 :) :);
     have q503 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q502 :); have q517 := (fun (q515 : Tropic.Cmp q8 q34 q10 q11) => have q516 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) q459 (Tropic.Step.cmp_link _ _ _ _ q515 q464) _ (@Tropic.Mag.plus q8 q30 q34 _ (@Tropic.Mag.weak q8 q30 q34 q34 q6 _
     (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) (Classical.byContradiction q463) q173 (@Tropic.Mag.rootMark q8 q34)) _ (@Tropic.Mag.weak q8 q30 q34 q34 q10 _
     (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q11 _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q515 q464 (@Tropic.Mag.rootMark q8 q34))) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q516 :) :);
     have q518 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q517 :); have q524 := (fun (q514 : ¬Tropic.Cmp q8 q34 q10 q28) => have q519 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q8 q30 33 q28 35 rfl rfl) q514 :); have q520 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 0)) q518 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))) q519 :); (Tropic.Lin.finish q8 q30 false q10 true
     (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 32))
     (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))))) (Tropic.Lin.plus _ _ _ _ _ q522 _ q520) 1
     (@Tropic.checked q8 q30 _ 35 rfl rfl) q464 :) :); have q526 := (fun (q513 : ¬Tropic.Good q8 false false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q524) q464 (@Tropic.Op.maxComp q8 q10 _ q513) :);
     have q527 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q526) :); have q528 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q527 :); have q533 := (fun
     (q530 : Tropic.Good q8 true true q28) => have q531 := (Tropic.Step.sign_zero _ q28 (@Tropic.Op.maxY q8 q10 _) q530 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q524) q464 q531 :) :); have q535 := (fun
     (q506 : ¬Tropic.Promo q8 true q28 q10) => have q511 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q506 :); have q512 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 1))) q511 2 :); have q529 := (Tropic.Lin.plus _ _ _ _ _ q512 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q528 :); (Tropic.Lin.finish q8 q30 true q28 true (Tropic.Pack.spot (Nat.pow 35 33))
     (Tropic.spot_intro q8 q30 33 q28 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 32)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Lin.plus _ _ _ _ _ q510 _ q529) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q533 :) :);
     have q536 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q535) :); have q538 := (fun (q226 : ¬Tropic.Promo q8 false q10 q29) => have q504 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) q226 :); have q505 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q503 (Tropic.Pack.spot (Nat.pow 35 35)) q504 :); (Tropic.Lin.finish q8 q30 true q10 true
     (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 34))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 35)) (Tropic.Pack.spot (Nat.pow 35 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.spot (Nat.pow 35 35)))) (Tropic.Lin.plus _ _ _ _ _ q471 _ q505) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q536 :) :);
     have q539 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q538) :); have q540 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q13 _ (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) _ _
     (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) q171 q66 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q30 _ q34 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q29 _ (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) q539 q464
     (Tropic.Mag.twoMark q8 (Scale.v G)))) _ (@Tropic.Mag.plus q8 q30 _ _ q276 _ (@Tropic.Mag.weak q8 q30 _ q34 q6 _ (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl)
     (Classical.byContradiction q463) q173 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q541 := (Tropic.Mag.plus _ _ _ _ q497 _ (Tropic.Mag.plus _ _ _ _ q498 _ q540) :); have q542 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G a) ma)) (Tropic.Step.cmp_link _ q34 _ _ q539 q464) _ q541
     (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q542 :) :); have q544 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q30 30 qi1 35 rfl rfl) q543 :); have q548 := (fun (q223 : ¬Tropic.Cmp q8 q34 q27
     (qi1 - q27)) => have q545 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q42 q223 :); have q546 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))) q544 (Tropic.Pack.spot (Nat.pow 35 31)) q545 :);
     (Tropic.Lin.finish q8 q30 false q27 true (Tropic.Pack.spot (Nat.pow 35 28)) (Tropic.spot_intro q8 q30 28 q27 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 31))
     (Tropic.Pack.spot (Nat.pow 35 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))) (Tropic.Pack.spot (Nat.pow 35 31))))
     (Tropic.Lin.plus _ _ _ _ _ q224 _ q546) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q202 :) :); have q549 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q548) q202 :); have q573 := (fun (q33 : Tropic.Cmp q8 q34 q6 q10) =>
     have q215 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q33 q173 (Tropic.Mag.twoMark q8 q50) :); have q555 := (fun (q41 : Tropic.Cmp q8 q34 q10 q23) =>
     have q174 := (Tropic.Step.cmp_link _ _ _ _ q41 (Tropic.Step.cmp_link _ _ _ _ q33 q173) :); have q216 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q30 q50 _ (@Tropic.Mag.weak q8 q30 q50 q34 q13 _
     (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) q171 q66 (@Tropic.Mag.twoMark q8 q50)) _ (@Tropic.Mag.weak q8 q30 q50 q34 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q23 _
     (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q41 (Tropic.Step.cmp_link _ _ _ _ q33 q173) (@Tropic.Mag.twoMark q8 q50))) _ (Tropic.Mag.plus _ _ _ _ q214 _ q215) :); have q217 := (Tropic.Mag.plus _ _ _ _ q198 _
     (Tropic.Mag.plus _ _ _ _ q205 _ q216) :); have q218 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx g a) m)) q174 _ q217 (@Tropic.checked q8 q30 _ 35 rfl rfl) :); have q220 := (fun (q43 : ¬Tropic.Cmp q8 (Scale.v G) qi1 q20) => have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 30 qi1 35 rfl rfl) _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) n (Tropic.Step.cmp_z _ _ _ _ q43) q51 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) _ _
     (Tropic.spot_intro q8 q30 30 qi1 35 rfl rfl) q43 q49 _ q52 (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q218) :) :); have q221 := (Tropic.Op.impApp _ _ (@Scale.res_approx G qi1)
     (Classical.byContradiction q220) :); have q222 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q20 (qi1 - q27)) (@Iff.refl _) q221 :); have q550 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) _ _
     (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g a) m)) q174 :); have q551 := (Tropic.Mag.plus _ _ _ _ q550 _ (@Tropic.Mag.weak q8 q30 _ q34 q13 _
     (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) q171 q66 (Tropic.Mag.twoMark q8 (Scale.v G))) :); have q552 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q30 _ _ _ _
     (@Tropic.spot_intro q8 q30 26 _ 35 rfl rfl) q20 _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Scale.R.mod G (dim V.carrier / V.unit)) q179 (Tropic.Mag.rootMark q8 (Scale.v G))) _ q551 :); have q553 := (Tropic.Mag.plus _ _ _ _ q552 _
     (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q27 _ (Tropic.spot_intro q8 q30 28 q27 35 rfl rfl) _ _ q42 (Classical.byContradiction q548) q202 (Tropic.Mag.twoMark q8 (Scale.v G))) _
     (@Tropic.Mag.weak q8 q30 _ q34 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q23 _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q41 (Tropic.Step.cmp_link _ _ _ _ q33 q173) (Tropic.Mag.twoMark q8 (Scale.v G)))) _
     (@Tropic.Mag.plus q8 q30 _ _ q276 _ (@Tropic.Mag.weak q8 q30 _ q34 q6 _ (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q33 q173 (Tropic.Mag.twoMark q8 (Scale.v G))))) :);
     have q554 := (Tropic.Mag.forceOut _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q222 q549 _ (Tropic.Mag.plus _ _ _ _ q271 _ q553) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q554 :) :);
     have q556 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q30 19 q23 35 rfl rfl) q555 :); have q557 := (Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q556 :); have q563 := (fun
     (q558 : Tropic.Cmp q8 q34 q10 q24) => have q559 := (Tropic.Step.cmp_link _ _ _ _ q558 (Tropic.Step.cmp_link _ _ _ _ q33 q173) :); have q560 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q13 _
     (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) q171 q66 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q30 _ q34 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q24 _
     (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q558 (Tropic.Step.cmp_link _ _ _ _ q33 q173) (Tropic.Mag.twoMark q8 (Scale.v G)))) _ (@Tropic.Mag.plus q8 q30 _ _ q276 _ (@Tropic.Mag.weak q8 q30 _ q34 q6 _
     (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q33 q173 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q561 := (Tropic.Mag.plus _ _ _ _ q497 _ (Tropic.Mag.plus _ _ _ _ q498 _ q560) :);
     have q562 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) q491 q559 _ q561 (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q562 :) :);
     have q564 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q30 23 q24 35 rfl rfl) q563 :); have q568 := (fun (q35 : ¬Tropic.Cmp q8 q34 q10 q29) => have q565 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) q35 :); have q566 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q564 (Tropic.Pack.spot (Nat.pow 35 35)) q565 :); (Tropic.Lin.finish q8 q30 false q10 true
     (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 34))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 35)) (Tropic.Pack.spot (Nat.pow 35 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.spot (Nat.pow 35 35)))) (Tropic.Lin.plus _ _ _ _ _ q557 _ q566) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q33 q173) :) :);
     have q569 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q568) (Tropic.Step.cmp_link _ _ _ _ q33 q173) :); have q570 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q34 q13 _
     (Tropic.spot_intro q8 q30 7 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) q171 q66 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q30 _ q34 q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q29 _
     (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) (Classical.byContradiction q568) (Tropic.Step.cmp_link _ _ _ _ q33 q173) (Tropic.Mag.twoMark q8 (Scale.v G)))) _ (@Tropic.Mag.plus q8 q30 _ _ q276 _ (@Tropic.Mag.weak q8 q30 _ q34 q6 _
     (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) q10 _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q33 q173 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q571 := (Tropic.Mag.plus _ _ _ _ q497 _ (Tropic.Mag.plus _ _ _ _ q498 _ q570) :);
     have q572 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 35 q29 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 14 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G a) ma)) q569 _ q571
     (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q572 :) :); have q574 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q573 :);
     have q581 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q30 1 q10 35 rfl rfl) q573 :); have q585 := (fun (q577 : ¬Tropic.Cmp q8 q34 q6 q28) => have q582 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q8 q30 33 q28 35 rfl rfl) q577 :); have q583 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) q581 (Tropic.Pack.spot (Nat.pow 35 33)) q582 :); (Tropic.Lin.finish q8 q30 false q6 false
     (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q8 q30 2 q6 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 32)) (Tropic.Pack.spot
     (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 32))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 2)))))) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.spot (Nat.pow 35 33)))) (Tropic.Lin.plus _ _ _ _ _ q580 _ q583) 0
     (@Tropic.checked q8 q30 _ 35 rfl rfl) q173 :) :); have q587 := (fun (q576 : ¬Tropic.Good q8 false false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q585) q173 (@Tropic.Op.maxComp q8 q10 _ q576) :); have q589 := (fun
     (q575 : Tropic.Cmp q8 q34 q6 q11) => Tropic.Step.cmp_link _ _ _ _ q575 q173 (Classical.byContradiction q587) :); have q590 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q589 :);
     have q591 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 1)) q574 (Tropic.Pack.spot (Nat.pow 35 0)) q590 :);
     (Tropic.Lin.finish q8 q30 false q6 false (Tropic.Pack.spot (Nat.pow 35 2)) (@Tropic.spot_intro _ _ 2 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
        (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q591) 0
        (@Tropic.checked q8 q30 _ 35 rfl rfl) q173 :)
   exact Classical.byContradiction q593)

theorem show_scale (hx : X.Fits g) {a : ℝˢ} (m : g.Mod a) {ma : G.Mod a} :
    V.showFlag (X.scale a ma) (hx.scale m) = g.res a • V.showFlag X hx :=
  V.show_eq.mpr (V.tiny_scale_scale m hx (V.tiny_rep X hx))

theorem legalPoint_smul : Legal (fun (v : C.Chart g) (a : g.R) (p : v.Point) => a • p) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Chart C g), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → Scale.R g), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Point (x i)), Plot x_2 → Plot fun i => x_1 i • x_2 i from fun I => plot_fun fun J r x a =>
    plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I v hv a ha p hp => (?_ : Plot fun i => a i • p i)
  obtain ⟨f,m,rfl⟩ := ha.asLegal.liftRes
  obtain ⟨x,l,n,rfl⟩ := exists_showFlag hp.asLegal
  rw [funext fun i => ((v i).show_scale (n i) (m i) (ma := (v i).up (m i))).symm]
  exact Plot.app
          (Plot.app (Plot.app (legal_showFlag I) hv)
            (Plot.app
              (Plot.app
                (Plot.app (Plot.app (Flag.legal_scale I) (Plot.app (legal_carrier I) hv))
                  (Plot.app (l I) (plot_id I)))
                (Plot.app (legal_ieval_const f I) (plot_id I)))
              (plot_proof fun i => up (v i) (m i))))
          (plot_proof fun i => Flag.Fits.scale (n i) (m i))

end OAI.NumberTheory.RankCircuits.HX.Chart
