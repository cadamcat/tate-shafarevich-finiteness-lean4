-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaFiniteness.Op.Script
public import OAI.NumberTheory.ShaFiniteness.Op.Space
public import OAI.NumberTheory.ShaFiniteness.Jets.Arena

/-!
# Activation parameters

We keep the arithmetic data and the machine parameters fixed throughout the
construction for all switches.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC NSA Growth

structure ActData (E : Geo) (u : Param) extends Spectator where
  K : Amb
  [nf : NumberField K]
  [gal : IsGalois ℚ K]
  arena : Arena E u K

attribute [instance] ActData.nf ActData.gal

abbrev ActData.script {E : Geo} {u : Param} (a : ActData E u) : Script where
  K := a.K
  S := a.S
  n := a.n

@[irreducible] def upDySpec : (x : ℝ) →
    { k : ℕ // (∃ l : ℕ, k = 2^l) ∧ x ≤ k ∧ k ≤ 2 * max 1 x } := by
  apply Classical.choice
  refine ⟨fun x => ?_⟩
  apply Classical.choice
  obtain ⟨l,h₁,h₂⟩ := exists_nat_pow_near (le_max_left 1 x) (show (1:ℝ) < 2 by norm_num)
  refine ⟨2^(l+1), ⟨_, rfl⟩, ?_, ?_⟩
  · push_cast
    exact (le_max_right ..).trans h₂.le
  · push_cast
    rw [pow_succ']
    gcongr

def upDy (x : ℝ) : ℕ := upDySpec x

def dyLen (n : ℕˢ) (x : ℝ) : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => upDy (Nat.cast (delta% ρ.2) * x)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (fixed ℕ) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => upDy (Nat.cast ρ.2 * x)) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                                          (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
                                        exact Transfer.doneClose _ _ q8))

structure Sized (n k : ℕˢ) (x : ℝ) : Prop where
  precision : 1 ≺ (n : ℝˢ)
  pos : 0 < x
  dyadic : PowTwo k
  lower : (n : ℝˢ) * std x ≤ k
  upper : (k : ℝˢ) ≤ 2 * ((n : ℝˢ) * std x)

section
variable {n k : ℕˢ} {x : ℝ}

lemma Sized.large (h : Sized n k x) : 1 ≺ (k : ℝˢ) := by
  have hp : (0 : ℝˢ) < std x := std_strictMono h.pos
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   have q7 := fun (q3 : Tropic.Good q5 false false (std x)) => @Iff.mp (0 < std x) (¬Tropic.Good q5 true true (std x)) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (std x)) hp (Tropic.Step.of_zero q5 (std x) true q3)
   let q8 := Tropic.Step.two q5
   let q9 := Tropic.Step.one q5
   have q10 := Tropic.Step.cmp_link q5 q8 (std x) q9 (@And.left _ _ (@trop_std x)) q7
   let q14 := hnatCast n * std x
   have q15 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => hnatCast k)) (Tropic.fork q5 3 (fun h => std x) (Tropic.fork q5 4 (fun h => q14)
     fun h => Tropic.Op.sub q5 q14 (hnatCast k))) }) 2 (hnatCast k) 13 rfl rfl
   have q16 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => hnatCast k)) (Tropic.fork q5 3 (fun h => std x) (Tropic.fork q5 4 (fun h => q14)
     fun h => Tropic.Op.sub q5 q14 (hnatCast k))) }) 5 (Tropic.Op.sub q5 q14 (hnatCast k)) 13 rfl rfl
   have q17 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q14 (hnatCast k))) (Tropic.Op.leSub q5 q14 (hnatCast k)) (lower h)
   have q21 := Iff.refl (@Not (@Grow (Hy ℝ) _ _ 2 (hnatCast n) 1))
   have q22 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (hnatCast n) q9) q21 (precision h)
   have q25 := fun (q23 : ¬Tropic.Good q5 true false (std x)) => @Iff.mp (0 < std x) (¬Tropic.Good q5 true true (std x)) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (std x)) hp (Tropic.Step.sign_cover _ _ q23)
   have q26 := Tropic.Step.prod_sign q5 (hnatCast n) (std x) q14 rfl false false (trop_hnatCast n) (Classical.byContradiction q25)
   have q28 := fun (q20 : Tropic.Good q5 true true q14) => Tropic.Step.prod_nz q5 (hnatCast n) (std x) q14 rfl (Tropic.Step.cmp_z _ _ _ _ q22) q7 (Tropic.Step.sign_zero _ _ q26 q20)
   have q30 := fun (q13 : ¬Tropic.Cmp q5 q8 q14 (hnatCast k)) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q13) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q16 q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q14 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 13 rfl rfl) _ _
     (@Tropic.spot_intro q5 _ 2 _ 13 rfl rfl) q14 _ (@Tropic.spot_intro q5 _ 4 q14 13 rfl rfl) (@Tropic.Op.subRow q5 q14 _))) _ q18 :);
     (Tropic.Lin.finish q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => hnatCast k)) (Tropic.fork q5 3 (fun h => std x) (Tropic.fork q5 4 (fun h => q14) fun h =>
        Tropic.Op.sub q5 q14 (hnatCast k))) }) true q14 true (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro q5 _ 4 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
        (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q19 0
        (@Tropic.checked q5 _ _ 13 rfl rfl) q28 :)
   have q31 := Tropic.Step.prod_nz q5 (hnatCast n) (std x) q14 rfl (Tropic.Step.cmp_z _ _ _ _ q22) q7
   have q32 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q31
   have q33 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => hnatCast k)) (Tropic.fork q5 3 (fun h => std x) (Tropic.fork q5 4 (fun h => q14)
     fun h => Tropic.Op.sub q5 q14 (hnatCast k))) }) 0 q9 13 rfl rfl
   have q36 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => hnatCast k)) (Tropic.fork q5 3 (fun h => std x) (Tropic.fork q5 4 (fun h => q14)
     fun h => Tropic.Op.sub q5 q14 (hnatCast k))) }) 1 (hnatCast n) 13 rfl rfl
   have q37 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => hnatCast k)) (Tropic.fork q5 3 (fun h => std x) (Tropic.fork q5 4 (fun h => q14)
     fun h => Tropic.Op.sub q5 q14 (hnatCast k))) }) 3 (std x) 13 rfl rfl
   have q38 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => hnatCast k)) (Tropic.fork q5 3 (fun h => std x) (Tropic.fork q5 4 (fun h => q14)
     fun h => Tropic.Op.sub q5 q14 (hnatCast k))) }) 4 q14 13 rfl rfl
   have q39 := Tropic.Mag.ofMul _ _ _ _ q36 _ _ q37 _ _ q38 (@Eq.refl (Hy ℝ) q14) q31
   have q40 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q39)
   have q41 := Tropic.Op.orElim _ _ (@And.right _ _ (@trop_std x)) q7
   have q42 := Tropic.Mag.weak _ _ _ q8 _ _ q33 _ _ q37 q41 q10 (Tropic.Mag.rootMark q5 q8)
   have q43 := Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.weak q5 _ q8 q8 q14 _ q38 _ _ q15 (Classical.byContradiction q30) q31 (Tropic.Mag.rootMark q5 q8))
   have q45 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => hnatCast k)) (Tropic.fork q5 3 (fun h => std x) (Tropic.fork q5 4 (fun h => q14)
     fun h => Tropic.Op.sub q5 q14 (hnatCast k))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
     (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))))) 13 rfl rfl
   have q47 := fun (q1 : @Not (@Much (Hy ℝ) _ _ 2 1 (hnatCast k))) => have q12 := (fun (q11 : ¬Tropic.Cmp q5 q8 (hnatCast k) q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q33
     (Classical.byContradiction q12) q32 (Tropic.Mag.rootMark q5 q8) :); have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q8 _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q9 13 rfl rfl))) _ q34 :);
     have q44 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q40 _ q43) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q36 q22 q10 _ q44 q45 :); (Tropic.Mag.finish _ _ q46 :)
   exact Classical.byContradiction q47)

lemma Sized.bdd (h : Sized n k x) : (k : ℝˢ) ≼ (n : ℝˢ) := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast k
   have q4 := Iff.refl (@Not (@Grow (Hy ℝ) _ _ 2 (hnatCast n) 1))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (hnatCast n) (Tropic.Step.one q6)) q4 (precision h)
   have q9 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => hnatCast n) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.one q6)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => std x) fun h =>
     hnatCast n * std x) (Tropic.fork q6 5 (fun h => 2 * (hnatCast n * std x)) fun h => Tropic.Op.sub q6 q3 (2 * (hnatCast n * std x)))) }) 2 (Tropic.Step.one q6) 11 rfl rfl
   have q10 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q9)
   have q12 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => hnatCast n) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.one q6)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => std x) fun h =>
     hnatCast n * std x) (Tropic.fork q6 5 (fun h => 2 * (hnatCast n * std x)) fun h => Tropic.Op.sub q6 q3 (2 * (hnatCast n * std x)))) }) 5 (2 * (hnatCast n * std x)) 11 rfl rfl
   have q13 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => hnatCast n) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.one q6)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => std x) fun h =>
     hnatCast n * std x) (Tropic.fork q6 5 (fun h => 2 * (hnatCast n * std x)) fun h => Tropic.Op.sub q6 q3 (2 * (hnatCast n * std x)))) }) 4 (hnatCast n * std x) 11 rfl rfl
   have q14 := Tropic.Op.scaleMul q6 2 (hnatCast n * std x) (2 * (hnatCast n * std x)) 1 2 rfl (Tropic.Op.castRow q6 2)
   have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q14)
   have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 6 _ 11 rfl rfl) _ _ q12 q3 _ (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) (@Tropic.Op.subRow q6 q3 _))
   have q18 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => hnatCast n) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.one q6)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => std x) fun h =>
     hnatCast n * std x) (Tropic.fork q6 5 (fun h => 2 * (hnatCast n * std x)) fun h => Tropic.Op.sub q6 q3 (2 * (hnatCast n * std x)))) }) 6 (Tropic.Op.sub q6 q3 (2 * (hnatCast n * std x))) 11 rfl rfl
   have q19 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (2 * (hnatCast n * std x)))) (@Tropic.Op.leSub q6 q3 _) (upper h)
   have q29 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => hnatCast n) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.one q6)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => std x) fun h =>
     hnatCast n * std x) (Tropic.fork q6 5 (fun h => 2 * (hnatCast n * std x)) fun h => Tropic.Op.sub q6 q3 (2 * (hnatCast n * std x)))) }) 0 (hnatCast n) 11 rfl rfl
   have q30 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => hnatCast n) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.one q6)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => std x) fun h =>
     hnatCast n * std x) (Tropic.fork q6 5 (fun h => 2 * (hnatCast n * std x)) fun h => Tropic.Op.sub q6 q3 (2 * (hnatCast n * std x)))) }) 3 (std x) 11 rfl rfl
   have q39 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => hnatCast n) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.one q6)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => std x) fun h =>
     hnatCast n * std x) (Tropic.fork q6 5 (fun h => 2 * (hnatCast n * std x)) fun h => Tropic.Op.sub q6 q3 (2 * (hnatCast n * std x)))) }) 1 q3 11 rfl rfl
   have q40 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => hnatCast n) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.one q6)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => std x) fun h =>
     hnatCast n * std x) (Tropic.fork q6 5 (fun h => 2 * (hnatCast n * std x)) fun h => Tropic.Op.sub q6 q3 (2 * (hnatCast n * std x)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
   have q42 := fun (q1 : ¬Grow 2 q3 (hnatCast n)) => have q24 := (fun (q22 : Tropic.Good q6 true true q3) => have q23 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast k) q22 :); (Tropic.Step.cmp_z q6 q7 q3 (hnatCast n) q1 q23 :) :);
     have q26 := (fun (q11 : ¬Tropic.Promo q6 true q3 (hnatCast n * std x)) => have q17 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (@Tropic.Lin.ofNotPromo q6 _ q3 _ _ _ q13 q11) 2 :);
     have q20 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q18 q19) :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q16) _ q20 :);
     (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => hnatCast n) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.one q6)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => std x) fun h =>
     hnatCast n * std x) (Tropic.fork q6 5 (fun h => 2 * (hnatCast n * std x)) fun h => Tropic.Op.sub q6 q3 (2 * (hnatCast n * std x)))) }) true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 2)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) q21 0 (@Tropic.checked q6 _ _ 11 rfl rfl) q24 :) :); have q27 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26) :); have q28 := (Tropic.Step.cmp_link _ q7 _ _ q27
     (Tropic.Step.cmp_z q6 q7 q3 (hnatCast n) q1) :); have q31 := (Tropic.Mag.ofMul _ _ _ _ q29 _ _ q30 _ _ q13 (@Eq.refl (Hy ℝ) (hnatCast n * std x)) q28 :); have q32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q10) _
     (Tropic.Mag.ofUnit _ _ q7 _ q31) :); have q36 := (fun (q33 : Tropic.Good q6 false false (std x)) => have q34 := (Tropic.Step.prod_right q6 (hnatCast n) (std x) (hnatCast n * std x) rfl q33 :); (Tropic.Step.cmp_link _ q7 _ _ q27
     (Tropic.Step.cmp_z q6 q7 q3 (hnatCast n) q1) q34 :) :); have q37 := (Tropic.Mag.weak _ _ _ q7 _ _ q30 _ _ q9 (@And.left _ _ (@trop_std x)) q36 (Tropic.Mag.rootMark q6 q7) :); have q38 := (Tropic.Mag.plus _ _ _ _ q37 _
     (@Tropic.Mag.weak q6 _ q7 q7 q3 _ (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) _ _ q13 q27 (Tropic.Step.cmp_z q6 q7 q3 (hnatCast n) q1) (Tropic.Mag.rootMark q6 q7)) :); have q41 := (Tropic.Mag.forceOut _ _ _ q7 _ _ q29 _ _ q39 q1
     (Tropic.Step.cmp_z _ _ _ _ q8) _ (Tropic.Mag.plus _ _ _ _ q32 _ q38) q40 :); (Tropic.Mag.finish _ _ q41 :)
   exact Classical.byContradiction q42)

lemma Sized.le_sq (h : Sized n k x) : k ≤ n ^ 2 := by
  exact_mod_cast show (k : ℝˢ) ≤ (n : ℝˢ)^2 by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 : (Hy ℝ) := hnatCast n ^ 2
                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                have q9 := Iff.refl (@Not (@Grow (Hy ℝ) _ _ 2 (hnatCast n) 1))
                                                let q10 := Tropic.Step.two q5
                                                have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (hnatCast n) (Tropic.Step.one q5)) q9 (precision h)
                                                have q12 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                                  (fun h => hnatCast k) fun h => Tropic.Op.sub q5 (hnatCast k) q2)) }) 1 (hnatCast n) 11 rfl rfl
                                                have q13 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                                  (fun h => hnatCast k) fun h => Tropic.Op.sub q5 (hnatCast k) q2)) }) 2 q2 11 rfl rfl
                                                have q14 := Tropic.Mag.ofPow _ _ _ _ q12 _ _ q13 _ (@Eq.refl (Hy ℝ) q2) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                have q15 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q14)
                                                have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl))) _ q15
                                                have q18 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q2 _ q13 _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl)
                                                  (@Tropic.Op.subRow q5 _ q2)))
                                                have q22 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                                  (fun h => hnatCast k) fun h => Tropic.Op.sub q5 (hnatCast k) q2)) }) 4 (Tropic.Op.sub q5 (hnatCast k) q2) 11 rfl rfl
                                                have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                                  (fun h => hnatCast k) fun h => Tropic.Op.sub q5 (hnatCast k) q2)) }) 3 (hnatCast k) 11 rfl rfl
                                                have q28 := fun (q26 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z _ _ _ _ q11 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q2 1 (@Eq.refl (Hy ℝ) q2)) (@Tropic.Step.sign_zero q5 q2
                                                  (@Tropic.Step.pow_even q5 _ q2 1 (@Eq.refl (Hy ℝ) q2)) q26))
                                                have q33 := fun (q31 : Tropic.Good q5 false false q2) => Tropic.Step.cmp_z _ _ _ _ q11 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q2 1 (@Eq.refl (Hy ℝ) q2)) q31)
                                                have q37 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                                  (fun h => hnatCast k) fun h => Tropic.Op.sub q5 (hnatCast k) q2)) }) 0 (Tropic.Step.one q5) 11 rfl rfl
                                                have q38 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                                  (fun h => hnatCast k) fun h => Tropic.Op.sub q5 (hnatCast k) q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                                                have q40 := fun (q1 : ¬hnatCast k ≤ q2) => have q21 := (fun (q19 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (hnatCast k) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2)
                                                  (@Tropic.Step.sign_cover q5 _ q19)) :); have q23 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q22 (Classical.byContradiction q21) :); have q30 := (fun (q17 : ¬Tropic.Cmp q5 q10 q2 (hnatCast k)) =>
                                                  have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q24 q17) (Tropic.Pack.spot (Nat.pow 11 4)) q23 :);
                                                  (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h =>
                                                  hnatCast k) fun h => Tropic.Op.sub q5 (hnatCast k) q2)) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 2)) q13 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11 3))) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q25) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q28 :) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
                                                  (Classical.byContradiction q30) q33 :); have q35 := (Tropic.Mag.weak _ _ _ q10 _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) _ _ q12 (bdd h) q34 (Tropic.Mag.rootMark q5 q10) :);
                                                  have q36 := (Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.weak q5 _ q10 q10 q2 _ q13 _ _ q24 (Classical.byContradiction q30) q33 (Tropic.Mag.rootMark q5 q10)) :);
                                                  have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q12 q11 q7 _ (Tropic.Mag.plus _ _ _ _ q16 _ q36) q38 :); (Tropic.Mag.finish _ _ q39 :)
                                                exact Classical.byContradiction q40)

lemma Sized.small (h : Sized n k x) : SmallPort (HFin k) n := by
  constructor <;> rw [hcard_hFin]
  · exact h.dyadic
  · exact ⟨_, h.le_sq⟩

lemma dyLen_powTwo (n : ℕˢ) (x : ℝ) : PowTwo (dyLen n x) := by
  (suffices q0 : ∀ (n : ℕ), ∃ (k : ℕ), upDy (Nat.cast n * x) = Nat.cast (nat_lit 2) ^ k from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := fun (q8 : ShelfModel.Stage) => have q13 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q8 n q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q9 (@Transfer.Prog.models_empty q8) q10 :);
        have q12 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => upDy (Nat.cast ρ.2 * x)) _ (fixed ℕ) _ q11 (@Transfer.tr_std q8 Type ℕ) :); (Transfer.doneBase q8 _ q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℕ) q13 :)
      have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q19 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q15) _ q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ (dyLen n x) _ _ _ q17 q18 :) :); have q20 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) ((fun k => dyLen n x = 2 ^ k : (Obj.El
        (fixed ℕ) → Prop)) :) (fun i k => upDy (Nat.cast (q2 i) * x) = Nat.cast 2 ^ k :) (@Transfer.tr_std q1 Type ℕ) q19 :); have q22 := (Transfer.finish (PowTwo (dyLen n x)) _ q20 (fun (q21 : ShelfModel.Sample) => q0 (q2 q21)) :);
        (Transfer.doneBase q1 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
      exact Transfer.doneClose _ _ q25); clear n; intro n)
  exact (upDySpec _).2.1

lemma dyLen_spec (hn : 1 ≺ (n : ℝˢ)) (hx : 0 < x) : Sized n (dyLen n x) x := by
  have h : 1 ≤ (n : ℝˢ) * std x := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := hnatCast n * std x
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       have q7 := fun (q3 : Tropic.Good q5 false false (std x)) => @Iff.mp (0 < std x) (¬Tropic.Good q5 true true (std x)) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (std x)) (@std_strictMono _ _ _ _ hx)
                                         (Tropic.Step.of_zero q5 (std x) true q3)
                                       let q8 := Tropic.Step.two q5
                                       let q9 := Tropic.Step.one q5
                                       have q10 := Tropic.Step.cmp_link q5 q8 (std x) q9 (@And.left _ _ (@trop_std x)) q7
                                       have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       have q12 := Iff.refl (@Not (@Grow (Hy ℝ) _ _ 2 (hnatCast n) 1))
                                       have q13 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (hnatCast n) q9) q12 hn
                                       have q14 := Tropic.Step.prod_nz q5 (hnatCast n) (std x) q2 rfl (Tropic.Step.cmp_z _ _ _ _ q13) q7
                                       have q15 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std x) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                         Tropic.Op.sub q5 q9 q2)) }) 1 (hnatCast n) 11 rfl rfl
                                       have q16 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std x) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                         Tropic.Op.sub q5 q9 q2)) }) 2 (std x) 11 rfl rfl
                                       have q17 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std x) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                         Tropic.Op.sub q5 q9 q2)) }) 3 q2 11 rfl rfl
                                       have q18 := Tropic.Mag.ofMul _ _ _ _ q15 _ _ q16 _ _ q17 (@Eq.refl (Hy ℝ) q2) q14
                                       have q19 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q18)
                                       have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q8 _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q9 11 rfl rfl))) _ q19
                                       have q21 := Tropic.Op.orElim _ _ (@And.right _ _ (@trop_std x)) q7
                                       have q22 := Tropic.Mag.weak _ _ _ q8 _ _ (@Tropic.spot_intro q5 _ 0 q9 11 rfl rfl) _ _ q16 q21 q10 (Tropic.Mag.rootMark q5 q8)
                                       have q24 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q2 _ q17 q9 _ (@Tropic.spot_intro q5 _ 0 q9 11 rfl rfl)
                                         (@Tropic.Op.subRow q5 q9 q2)))
                                       have q28 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std x) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                         Tropic.Op.sub q5 q9 q2)) }) 4 (Tropic.Op.sub q5 q9 q2) 11 rfl rfl
                                       have q30 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std x) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                         Tropic.Op.sub q5 q9 q2)) }) 0 q9 11 rfl rfl
                                       have q35 := fun (q33 : ¬Tropic.Good q5 true false (std x)) => @Iff.mp (0 < std x) (¬Tropic.Good q5 true true (std x)) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (std x)) (@std_strictMono _ _ _ _ hx)
                                         (Tropic.Step.sign_cover _ _ q33)
                                       have q36 := Tropic.Step.prod_sign q5 (hnatCast n) (std x) q2 rfl false false (trop_hnatCast n) (Classical.byContradiction q35)
                                       have q38 := fun (q32 : Tropic.Good q5 true true q2) => Tropic.Step.prod_nz q5 (hnatCast n) (std x) q2 rfl (Tropic.Step.cmp_z _ _ _ _ q13) q7 (Tropic.Step.sign_zero _ _ q36 q32)
                                       have q43 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std x) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                         Tropic.Op.sub q5 q9 q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 11 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                       have q45 := fun (q1 : ¬1 ≤ q2) => have q27 := (fun (q25 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q9 q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q9 q2) (@Tropic.Step.sign_cover q5 _ q25)) :);
                                         have q29 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q28 (Classical.byContradiction q27) :); have q40 := (fun (q23 : ¬Tropic.Cmp q5 q8 q2 q9) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q30 q23) (Tropic.Pack.spot (Nat.pow 11 4)) q29 :); (Tropic.Lin.finish q5
                                         ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std x) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                         Tropic.Op.sub q5 q9 q2)) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 3)) q17 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                                         (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 4))))
                                         (Tropic.Lin.plus _ _ _ _ _ q24 _ q31) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q38 :) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (@Tropic.spot_intro q5 _ 0 q9 11 rfl rfl)
                                         (Classical.byContradiction q40) q14 (Tropic.Mag.rootMark q5 q8) :); have q42 := (Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q22 _ q41) :);
                                         have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q15 q13 q10 _ q42 q43 :); (Tropic.Mag.finish _ _ q44 :)
                                       exact Classical.byContradiction q45)
  refine ⟨hn,hx,dyLen_powTwo ..,?_,?_⟩
  · (suffices q0 : ∀ {n : ℕ}, Nat.cast n * x ≤ Nat.cast (upDy (Nat.cast n * x)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q4 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast n) (std x)
        have q10 := @hnatCast._proof_1 ℝ Real.instNatCast (dyLen n x)
        have q18 := fun (q11 : ShelfModel.Stage) => have q16 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q11 n q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q12 (@Transfer.Prog.models_empty q11) q13 :);
          have q15 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => upDy (Nat.cast ρ.2 * x)) _ (fixed ℕ) _ q14 (@Transfer.tr_std q11 Type ℕ) :); (Transfer.doneBase q11 _ q15 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q16 :)
        have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i))
          (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std x) _ (fun i => x) q7 (@Transfer.tr_std q1 ℝ x) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (hnatCast n * std x) _ (fun i => Nat.cast (q2 i) * x) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q8) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q5 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (dyLen n x) _ (fun i => upDy (Nat.cast (q2 i) * x)) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (hnatCast (dyLen n x)) _ (fun i => Nat.cast (upDy (Nat.cast (q2 i) * x))) q9 (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q20) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :);
          have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => @q0 (q2 q23)) :); (Transfer.doneBase q1 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :)
        exact Transfer.doneClose _ _ q27); clear n dyLen_spec hn h; intro n); exact (upDySpec _).2.2.1
  · (suffices q0 : ∀ {n : ℕ}, OfNat.ofNat (nat_lit 1) ≤ Nat.cast n * x → Nat.cast (upDy (Nat.cast n * x)) ≤ Nat.cast (nat_lit 2) * (Nat.cast n * x) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        have q6 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast n) (std x)
        let q11 := hnatCast n * std x
        have q16 := @hnatCast._proof_1 ℝ Real.instNatCast (dyLen n x)
        have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q17 n q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q18 (@Transfer.Prog.models_empty q17) q19 :);
          have q21 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => upDy (Nat.cast ρ.2 * x)) _ (fixed ℕ) _ q20 (@Transfer.tr_std q17 Type ℕ) :); (Transfer.doneBase q17 _ q21 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℕ) q22 :)
        have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q41 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q39 := (fun (q2 : ShelfModel.Sample → ℕ)
          (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q7 :);
          have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (std x) _ (fun i => x) q9
          (@Transfer.tr_std q1 ℝ x) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q11 _ (fun i => Nat.cast (q2 i) * x) q5 (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q10) :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q12 :); have q38 := (fun (q14 : Reidx q1) (q15 : ∀ (i : ShelfModel.Sample), 1 ≤ Nat.cast (q2 (q14.run i)) * x) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q14.run i))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (dyLen n x) _
          (fun i => upDy (Nat.cast (q2 (q14.run i)) * x)) (@Transfer.Prog.models_empty q14.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast (dyLen n x)) _ (fun i => Nat.cast (upDy (Nat.cast (q2
          (q14.run i)) * x))) (@Transfer.Prog.models_empty q14.stage) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q27) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2)
          (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage ℝ (Nat.cast 2)) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q4 (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q25)) (@Transfer.tr_std _ ℝ x)) :); have q32 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ q11 _ (fun i => Nat.cast (q2 (q14.run i)) * x) q30 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q11) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ (2 * q11) _ (fun i => Nat.cast 2 * (Nat.cast (q2 (q14.run i)) * x)) q28 q33 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q34 :); have q37 := (Transfer.finish _ _ q35 (fun
          (q36 : ShelfModel.Sample) => q0 (q15 q36)) :); (Transfer.doneBase q14.stage _ q37 :) :); (Transfer.dischargeProof _ _ _ h _ q13 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q39 :)
        exact Transfer.doneClose _ _ q41); clear n dyLen_spec hn h; intro n h)
    simpa [upDy, max_eq_right h] using (upDySpec (n*x)).2.2.2

end

namespace Param
variable {n : ℕˢ}

def k (u : Param) (n : ℕˢ) (s : ℝ) := dyLen n (s * u.L ^ 2)

def jScale (u : Param) (s : ℝ) : u.Index → ℝ
  | none => s * u.L ^ 5
  | some _ => s * u.P ^ C / (u.D : ℝ) ^ 2

def j (u : Param) (n : ℕˢ) (s : ℝ) (i : u.Index) := dyLen n (u.jScale s i)

variable (u : Param) {s : ℝ}

lemma k_sized (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) : Sized n (u.k n s) (s * u.L ^ 2) :=
  dyLen_spec hn (mul_pos hs (pow_pos u.L_pos _))

lemma j_sized (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) (i : u.Index) :
    Sized n (u.j n s i) (u.jScale s i) := by
  apply dyLen_spec hn
  have hL := u.L_pos
  have hP := u.P_pos
  have hD := u.D_pos
  cases i <;> unfold jScale <;> positivity

instance : Nonempty (HFin (u.k n s)) := (dyLen_powTwo ..).hfin_ne

instance (i : u.Index) : Nonempty (HFin (u.j n s i)) := (dyLen_powTwo ..).hfin_ne

end Param
end OAI.NumberTheory.ShaFiniteness
