-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Trap.API
public import OAI.NumberTheory.ShaAV.Seed.Trap.Different
public import OAI.NumberTheory.ShaAV.Seed.Trap.Sharp

/-!
# Reducing local trapping to analytic conditions on the target sections

We ask for transversality and quantitative separation with robustness under
small perturbation, and that pointwise norms of target sections be comparable
to probes as in `diff_bound`. We show this suffices for the arithmetic conclusion
on the local different. Indeed, apply `diff_bound` to the difference from the center
of any root of the perturbed tuple. By separation, no other root is too near,
in particular no other local conjugate. Also on a suitable annulus the perturbed
section tuple takes moderately large values. Thus, when the sup norm perturbation
is sufficiently small, the unperturbed tuple and corresponding probes separate
our root from that annulus.
-/

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable (X : AV) {F : Amb} {d : X.Defined F} (T : Twist (X.auto d)) (n : ℕ)
  (V : Amb) {p : Nat.Primes} (e : Pad p)

@[expose] public section

/-- Measure chord using the differences to a center. -/
def centered (w : World) (c x y : X) : ℝ :=
  X.chord w (c-x) (c-y)

/-- Section norm comparable to a multilinear probe on points computed from the
difference to a center. -/
def Comparable (w : World) (c : X) (K : Amb) (s : ℝ) (g : X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (m : I → ℕ) (b : I → X)
    (a : (I → X.ι) → ℂ),
    (∀ j, X.Rat K (b j)) ∧ (∀ i, a i ∈ K) ∧ (∀ i, w.v (a i) ≤ 1) ∧
    ∀ x, s * probe X w m b a (c-x) ≤ X.fee n 1 w g x ∧
      X.fee n 1 w g x ≤ probe X w m b a (c-x)

/-- Separation estimate in our notation. -/
abbrev Sep (w : World) (c : X) (s : ℝ) (f : Fin X.g → X → ℂ) : Prop :=
  Separates w.v (X.meter n 1 w) (centered X w c) s f

/-- Analytic conditions on the target tuple. -/
structure Prepared (s : ℝ) (h : Fin X.g → X → ℂ) : Prop where
  sections : ∀ j, h j ∈ X.sec n 1 ∧ Covariant T.actAll (V ⊔ padQ e) (h j) ∧
    ∀ x, X.fee n 1 (.fin e) (h j) x ≤ 1
  probe : ∀ j, Comparable X n (.fin e) (T.ctr e) (V ⊔ ur e) s (h j)
  stable : ∀ f : Fin X.g → X → ℂ, (∀ j, f j ∈ X.sec n 1) →
    (∀ j x, X.fee n 1 (.fin e) (f j - h j) x ≤ s) →
      X.Transverse (n ^ 2 * 1) (fun j => X.geo n 1 (f j)) ∧
      Sep X n (.fin e) (T.ctr e) s f

/-- Supply of prepared tuples, with uniform constants. -/
def PreparedExists : Prop :=
  ∀ (X : AV) [X.Standard] [X.Algebraic] {F : Amb} [NumberField F] (d : X.Defined F),
    ∃ (C : ℕ) (s : ℝ), 0 < s ∧ s < 1 ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ T : Twist (X.auto d), T.Killed n →
      ∀ V : Amb, F ≤ V →
      ∀ p, ResidueWide V p (n ^ C) →
      ∀ e : Pad p, ∃ h, Prepared X T n V e s h

end

variable {X T n V e} {w : World} {c u v : X} {s : ℝ} {f h : Fin X.g → X → ℂ}

private theorem sep_at (sep : Sep X n w c s f) (hu : u ∈ zeros f) (hs : 0 < s)
    (hpos : 0 < centered X w c u v) (hnear : centered X w c u v ≤ s) :
    ∃ j, s * centered X w c u v ≤ X.fee n 1 w (f j) v := by
  obtain ⟨j, hj⟩ := sep u v hpos hnear
  rw [hu j, map_zero, zero_mul] at hj
  exact ⟨j, (le_max_iff.mp hj).resolve_left (mul_pos hs hpos).not_ge⟩

private theorem unique (sep : Sep X n w c s f) (hu : u ∈ zeros f) (hs : 0 < s)
    (hv : v ∈ zeros f) (hnear : centered X w c u v ≤ s) : v = u := by
  by_contra hne
  have pos : 0 < centered X w c u v :=
    (X.chord_pos _).mpr (by simpa using Ne.symm hne)
  obtain ⟨j, hj⟩ := sep_at sep hu hs pos hnear
  rw [AV.fee, hv j, map_zero, zero_mul] at hj
  exact (mul_pos hs pos).not_ge hj

private theorem fix [NumberField F] (sep : Sep X n (.fin e) (T.ctr e) s f)
    (hu : u ∈ zeros f) (hs : 0 < s) (sm : T.Smooth u) (hV : F ≤ V)
    (cov : ∀ j, Covariant T.actAll V (f j))
    (g) (hi : g ∈ inertia e) (hg : Fixes g V)
    (hnear : X.chord (.fin e) (T.ctr e - u) (X.act g (T.ctr e - u)) ≤ s) :
    Fixes g (T.field V u) := by
  let i : fixer F := ⟨g, hg.mono hV⟩
  refine (sm.fixes_field_iff i).mpr ⟨hg, unique sep hu hs ?_ ?_⟩
  · intro j
    rw [← T.actAll_val, cov j i.val hg, hu j, map_zero]
  · have eq := T.sub_act i (T.ctr e) u
    rw [T.defined_ctr e i (Fixes.mono hi le_sup_left)] at eq
    rw [centered, eq]
    exact hnear

private theorem distinguish [MetricKit] [X.Standard] [X.Algebraic] [Mist.Ultra w.v]
    (sep : Sep X n w c s f) (hu : u ∈ zeros f) (hs : 0 < s) (hs' : s < 1)
    (probe : ∀ j, Comparable X n w c V s (h j))
    (near : ∀ j x, X.fee n 1 w (f j - h j) x ≤ s^4)
    (y : X) (h₁ : s^2 < X.chord w (c-u) y) (h₂ : X.chord w (c-u) y ≤ s) :
    Distinguish X w V (s^3) (c-u) y := by
  obtain ⟨v, rfl⟩ : ∃ v, y = c-v := ⟨c-y, by simp⟩
  change s^2 < centered X w c u v at h₁
  obtain ⟨j, hj⟩ := sep_at sep hu hs ((sq_nonneg s).trans_lt h₁) h₂
  obtain ⟨I, _, _, m, b, a, hb, ha, ha', cmp⟩ := probe j
  have near' x : w.v (f j x - h j x) * X.meter n 1 w x ≤ s^4 := near j x
  refine ⟨I, inferInstance, inferInstance, m, b, a, hb, ha, ha', ?_, ?_⟩
  · have small := near' u
    rw [hu j] at small
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3
     let q2 := Trap.probe X w m b a (c - u)
     let q3 := Real.log q2
     let q4 : ℝ := Tropic.Op.pow Mist.kit s 3
     let q5 : ℝ := Tropic.Op.sub Mist.kit q3 (Real.log q4)
     let q6 := DFunLike.coe (World.v w) (0 - h j u)
     let q7 := Real.log q6
     let q8 := AV.meter X n 1 w u
     let q9 := Real.log q8
     let q10 : ℝ := Tropic.Op.add Mist.kit q7 q9
     let q11 : ℝ := Tropic.Op.mul Mist.kit q6 q8
     let q12 := Real.log q11
     let q13 : ℝ := Tropic.Op.sub Mist.kit q10 q12
     let q14 : ℝ := Tropic.Op.pow Mist.kit s 4
     let q15 : ℝ := Tropic.Op.mul Mist.kit s q2
     let q16 := Real.log q15
     let q17 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log s) q3) q16
     let q18 := DFunLike.coe (World.v w) (h j u)
     let q19 := Real.log q18
     let q20 : ℝ := Tropic.Op.add Mist.kit q19 q9
     let q21 : ℝ := Tropic.Op.mul Mist.kit q18 q8
     let q22 := Real.log q21
     let q23 : ℝ := Tropic.Op.sub Mist.kit q20 q22
     let q24 : (Tropic.Basis Mist.kit) := { base := 47, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log s) (Tropic.fork Mist.kit 2 (fun h => q5)
                                              (Tropic.fork Mist.kit 3 (fun h => q3) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q9) fun h => q10) (Tropic.fork Mist.kit 7 (fun h => q13) (Tropic.fork Mist.kit 8
                                              (fun h => q12) fun h => Real.log q14)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit q12 (Real.log q14)) fun h =>
       Tropic.Op.add Mist.kit (Real.log s) q3) (Tropic.fork Mist.kit 12 (fun h => q17) (Tropic.fork Mist.kit 13 (fun h => q16) fun h => q19))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => q20) fun h => q23)
       (Tropic.fork Mist.kit 17 (fun h => q22) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit q16 q22) fun h => Tropic.Op.sub Mist.kit q19 q7)))) }
     have q25 := Tropic.spot_intro Mist.kit q24 0 (Real.log q4) 47 rfl rfl
     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 2 q5 47 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro Mist.kit q24 3 q3 47 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 4 q7 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 6 q10 47 rfl rfl) (@Eq.refl ℝ q10)
     have q28 := Tropic.Lin.rzNeg Mist.kit q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6)))) q27
     have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ q28
     have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 47 rfl rfl) 1 3 (@Mist.Rule.log_pow s 3)) _ q29
     have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 7 q13 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 8 q12 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 6 q10 47 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q12)
     have q32 := Tropic.spot_intro Mist.kit q24 9 (Real.log q14) 47 rfl rfl
     have q33 := Tropic.spot_intro Mist.kit q24 1 (Real.log s) 47 rfl rfl
     have q34 := Tropic.Lin.rscale Mist.kit q24 (Real.log q14) (Tropic.Pack.spot (Nat.pow 47 9)) q32 (Real.log s) (Tropic.Pack.spot (Nat.pow 47 1)) q33 1 4 (Mist.Rule.log_pow s 4)
     have q35 := Tropic.Lin.rzNeg Mist.kit q24 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 1)) 4))) q34
     have q36 := Tropic.spot_intro Mist.kit q24 10 (Tropic.Op.sub Mist.kit q12 (Real.log q14)) 47 rfl rfl
     have q37 := Tropic.Lin.radd _ _ _ _ q36 _ _ q32 _ _ (Tropic.spot_intro Mist.kit q24 8 q12 47 rfl rfl) (Tropic.Op.subRow Mist.kit q12 (Real.log q14))
     have q38 := Tropic.Lin.rzPlus _ _ _ q31 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q37)
     have q39 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q24 _ _ q33 q3 _ (Tropic.spot_intro Mist.kit q24 3 q3 47 rfl rfl) _ _ (@Tropic.spot_intro _ q24 11 _ 47 rfl rfl) rfl)
     have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 14 q19 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 15 q20 47 rfl rfl) rfl
     have q41 := Tropic.spot_intro Mist.kit q24 11 (Tropic.Op.add Mist.kit (Real.log s) q3) 47 rfl rfl
     have q42 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log s) q3) q16
     have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 12 q17 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 13 q16 47 rfl rfl) _ _ q41 q42
     have q44 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q40)
     have q45 := Tropic.Lin.radd Mist.kit q24 q23 (Tropic.Pack.spot (Nat.pow 47 16)) (Tropic.spot_intro Mist.kit q24 16 q23 47 rfl rfl) q22 (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.spot_intro Mist.kit q24 17 q22 47 rfl rfl) q20
       (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.spot_intro Mist.kit q24 15 q20 47 rfl rfl) (Tropic.Op.subRow Mist.kit q20 q22)
     have q46 := Tropic.Lin.rzNeg Mist.kit q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 16)) (Tropic.Pack.spot (Nat.pow 47 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15)))) q45
     have q47 := Tropic.spot_intro Mist.kit q24 18 (Tropic.Op.sub Mist.kit q16 q22) 47 rfl rfl
     have q48 := Tropic.Lin.radd _ _ _ _ q47 _ _ (Tropic.spot_intro Mist.kit q24 17 q22 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 13 q16 47 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q22)
     have q49 := Tropic.spot_intro Mist.kit q24 19 (Tropic.Op.sub Mist.kit q19 q7) 47 rfl rfl
     have q50 := Tropic.Lin.radd _ _ _ _ q49 _ _ (Tropic.spot_intro Mist.kit q24 4 q7 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 14 q19 47 rfl rfl) (Tropic.Op.subRow Mist.kit q19 q7)
     have q51 := Tropic.Lin.rzPlus _ _ _ q46 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q50)
     have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q38) _ (Tropic.Lin.rzPlus _ _ _ q44 _ q51)
     have q55 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) s
     have q59 := fun (q54 : Tropic.Good Mist.kit false false s) => have q56 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false s) (Tropic.Step.pow_zero_link Mist.kit s q4 2 rfl) q54 :); have q57 := (Iff.mp
       (Tropic.Step.pow_odd Mist.kit s q4 1 rfl true) (Tropic.Step.of_zero Mist.kit q4 true q56) :); (@Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q55 hs q57 :)
     let q62 : ℝ := Tropic.Op.sub Mist.kit q2 q4
     have q68 := fun (q65 : ¬Tropic.Good Mist.kit true false q4) => have q66 := (Iff.mp (Tropic.Step.pow_odd Mist.kit s q4 1 rfl true) (Tropic.Step.sign_cover _ _ q65) :); (@Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q55 hs q66 :)
     have q75 := @Iff.mp (s * Trap.probe X w m b a (c - u) ≤ AV.fee X n 1 w (h j) u) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q21)) (Tropic.Op.leSub Mist.kit q15 q21) (And.left (cmp u))
     let q77 := DFunLike.coe (World.v w) 0
     have q90 := Mist.Rule.eq_sign _ (Tropic.Step.zero Mist.kit) true (@Mist.Abs.zero ℂ Complex.instField (World.v w))
     have q91 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q92 := @Iff.mpr (Tropic.Good Mist.kit true true q77) (Tropic.Good Mist.kit true true (Tropic.Step.zero Mist.kit)) q90 q91
     have q113 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q14)) (Tropic.Op.leSub Mist.kit q11 q14) small
     have q138 := fun (q136 : Tropic.Good Mist.kit true true q4) => @Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q55 hs (@Iff.mp _ _ (Tropic.Step.pow_odd Mist.kit s q4 1 rfl true) q136)
     have q140 := fun (q1 : (¬q2 ≤ s ^ 3 :)) => have q64 := (fun (q61 : Tropic.Good Mist.kit true true q62) => have q63 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q62) (Tropic.Op.leSub Mist.kit q2 q4) q61 :); (q1 q63 :) :);
       have q70 := (fun (q60 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 q4 false q64 (Classical.byContradiction q68) (Tropic.Step.of_zero Mist.kit q2 true q60) :); have q73 := (fun
       (q71 : ¬Tropic.Good Mist.kit true false q2) => Mist.Rule.bridge_pn q2 q4 false q64 (Classical.byContradiction q68) (Tropic.Step.sign_cover _ _ q71) :); have q74 := (Tropic.Step.prod_sign _ _ _ q15 rfl _ _ (@Iff.mp _ _
       (@Tropic.Step.pow_odd _ s q4 1 rfl _) (Classical.byContradiction q68)) (Classical.byContradiction q73) :); have q85 := (fun (q81 : ¬Tropic.Good Mist.kit true false q8) =>
       have q82 := (Tropic.Step.prod_sign Mist.kit q18 q8 q21 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q81) :); have q83 := (Tropic.Step.sign_zero _ _ q74
       (Mist.Rule.bridge_nn q15 q21 true q75 q82) :); (Tropic.Step.prod_nz Mist.kit s q2 q15 rfl q59 q70 q83 :) :); have q89 := (fun (q80 : Tropic.Good Mist.kit true true q18) => have q86 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ q80
       (Classical.byContradiction q85) :); have q87 := (Tropic.Step.sign_zero _ _ q74 (Mist.Rule.bridge_nn q15 q21 true q75 q86) :); (Tropic.Step.prod_nz Mist.kit s q2 q15 rfl q59 q70 q87 :) :); have q94 := (fun (q76 : ¬DFunLike.coe
       (World.v w) (h j u) ≤ DFunLike.coe (World.v w) (0 - h j u)) => have q78 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1))) q76 :); have q79 := (@Iff.mp _ (Tropic.Good Mist.kit false false
       (Tropic.Op.sub Mist.kit q77 q18)) (Tropic.Op.eqSub Mist.kit q77 q18) q78 :); (Mist.Rule.bridge_np q77 q18 false (Tropic.Step.of_zero _ _ false q79) q89 q92 :) :); have q95 := (@Iff.mp _ (Tropic.Good Mist.kit true true
       (Tropic.Op.sub Mist.kit q18 q6)) (Tropic.Op.leSub Mist.kit q18 q6) (Classical.byContradiction q94) :); have q100 := (fun (q53 : Tropic.Good Mist.kit false false q6) => have q96 := (Mist.Rule.bridge_nn q18 q6 true q95
       (Tropic.Step.of_zero Mist.kit q6 true q53) :); have q97 := (Tropic.Step.prod_sign Mist.kit q18 q8 q21 (@Eq.refl ℝ q21) true false q96 (Classical.byContradiction q85) :); have q98 := (Tropic.Step.sign_zero _ _ q74
       (Mist.Rule.bridge_nn q15 q21 true q75 q97) :); (Tropic.Step.prod_nz Mist.kit s q2 q15 rfl q59 q70 q98 :) :); have q105 := (fun (q101 : Tropic.Good Mist.kit false false q8) =>
       have q102 := (Tropic.Step.prod_sign _ q18 _ q21 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q8 true q101) :); have q103 := (Tropic.Step.sign_zero _ _ q74
       (Mist.Rule.bridge_nn q15 q21 true q75 q102) :); (Tropic.Step.prod_nz Mist.kit s q2 q15 rfl q59 q70 q103 :) :); have q106 := (Tropic.Step.prod_nz Mist.kit q6 q8 q11 rfl q100 q105 :); have q107 := (Tropic.Step.of_zero Mist.kit q13 true
       (Mist.Rule.log_mul _ _ _ rfl q106) :); have q108 := (Tropic.Lin.ofGood Mist.kit q24 true q5 true q13 (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.spot_intro Mist.kit q24 7 q13 47 rfl rfl) q107 :);
       have q110 := (Tropic.Step.prod_sign _ q6 _ q11 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q85) :); have q112 := (fun (q109 : Tropic.Good Mist.kit true true q11) =>
       Tropic.Step.prod_nz Mist.kit q6 q8 q11 rfl q100 q105 (Tropic.Step.sign_zero _ _ q110 q109) :); have q114 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q36 (Mist.Rule.bridge_lr q11 q14 false q113 q112) :);
       have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7))) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10))) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q5 _ q52) _ q115 :); have q117 := (Tropic.Step.prod_nz Mist.kit s q2 q15 rfl q59 q70 :); have q118 := (Tropic.Step.of_zero Mist.kit q17 true (Mist.Rule.log_mul _ _ _ rfl q117) :);
       have q119 := (Tropic.Lin.ofGood Mist.kit q24 true q5 true q17 (Tropic.Pack.spot (Nat.pow 47 12)) (Tropic.spot_intro Mist.kit q24 12 q17 47 rfl rfl) q118 :); have q124 := (fun (q120 : Tropic.Good Mist.kit false false q18) =>
       have q121 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (Tropic.Step.of_zero Mist.kit q18 true q120) (Classical.byContradiction q85) :); have q122 := (Tropic.Step.sign_zero _ _ q74 (Mist.Rule.bridge_nn q15 q21 true q75 q121) :);
       (Tropic.Step.prod_nz Mist.kit s q2 q15 rfl q59 q70 q122 :) :); have q125 := (Tropic.Step.prod_nz Mist.kit q18 q8 q21 rfl q124 q105 :); have q126 := (Tropic.Step.of_zero Mist.kit q23 false (Mist.Rule.log_mul _ _ _ rfl q125) :);
       have q127 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro Mist.kit q24 16 q23 47 rfl rfl) q126 :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) q119 (Tropic.Pack.spot
       (Nat.pow 47 16)) q127 :); have q131 := (fun (q129 : Tropic.Good Mist.kit true true q15) => Tropic.Step.prod_nz Mist.kit s q2 q15 rfl q59 q70 (Tropic.Step.sign_zero _ _ q74 q129) :);
       have q132 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q47 (Mist.Rule.bridge_lr q15 q21 false q75 q131) :); have q133 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q49 (Mist.Rule.bridge_lr q18 q6 false q95 q89) :);
       have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18))) q132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19))) q133 :); have q135 := (Tropic.Lin.plus _ _ _ _ _ q116 _
       (Tropic.Lin.plus _ _ _ _ _ q128 _ q134) :); (Tropic.Lin.finish Mist.kit q24 true q5 true (Tropic.Pack.spot (Nat.pow 47 2)) (@Tropic.spot_intro _ _ 2 _ 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 1)) 3)))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 2)) (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 47 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 47 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 47 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                      (Nat.pow 47 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.spot (Nat.pow 47 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8)))))))
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 47 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 12)) (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 47 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 14)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 47 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 16)) (Tropic.Pack.spot (Nat.pow 47 17))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 47 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 17))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 47 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 19)) (Tropic.Pack.spot (Nat.pow 47 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 47 14)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 47 19)))))) q135 0 (@Tropic.checked _ q24 _ 47 rfl rfl) (Mist.Rule.bridge_s q2 q4 false q64 q138) :)
     exact Classical.byContradiction q140)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5 qi6
     let q2 := Trap.probe X w m b a (c - v)
     let q3 : ℝ := Tropic.Step.one Mist.kit
     let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log q3) (Real.log s)
     let q5 : ℝ := Tropic.Op.pow Mist.kit s 2
     let q6 := centered X w c u v
     let q7 := Real.log q6
     let q8 : ℝ := Tropic.Op.sub Mist.kit q7 (Real.log q5)
     let q9 : ℝ := Tropic.Op.mul Mist.kit s q6
     let q10 := Real.log q9
     let q11 := DFunLike.coe (World.v w) (f j v)
     let q12 := Real.log q11
     let q13 := AV.meter X n 1 w v
     let q14 := Real.log q13
     let q15 : ℝ := Tropic.Op.mul Mist.kit q11 q13
     let q16 := Real.log q15
     let q17 := DFunLike.coe (World.v w) (f j v - h j v)
     let q18 := Real.log q17
     let q19 : ℝ := Tropic.Op.mul Mist.kit q17 q13
     let q20 := Real.log q19
     let q21 : ℝ := Tropic.Op.pow Mist.kit s 4
     let q22 : ℝ := Tropic.Op.sub Mist.kit q18 q12
     let q23 : ℝ := Tropic.Op.pow Mist.kit s 3
     let q24 := Real.log q2
     let q25 := DFunLike.coe (World.v w) (h j v)
     let q26 := Real.log q25
     let q27 : ℝ := Tropic.Op.mul Mist.kit q25 q13
     let q28 := Real.log q27
     let q29 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q26 q14) q28
     let q30 : (Tropic.Basis Mist.kit) := { base := 51, env := Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => Real.log s) fun h =>
                                              Real.log q3)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q5) fun h => q8) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Tropic.Op.add Mist.kit (Real.log s) q7)))
                                              (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log s) q7) q10) fun h => q10) (Tropic.fork Mist.kit 9
                                              (fun h => q12) fun h => q14)) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit q12 q14) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q12 q14) q16)
                                              (Tropic.fork Mist.kit 13 (fun h => q16) fun h => Tropic.Op.sub Mist.kit q10 q16)))) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
       q18) fun h => Tropic.Op.add Mist.kit q18 q14) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q18 q14) q20) fun h => q20)) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 19 (fun h => Real.log q21)
       fun h => Tropic.Op.sub Mist.kit q20 (Real.log q21)) (Tropic.fork Mist.kit 21 (fun h => q22) fun h => Real.log q23))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit q24
       (Real.log q23)) fun h => q24) (Tropic.fork Mist.kit 25 (fun h => q26) fun h => Tropic.Op.add Mist.kit q26 q14)) (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => q29) fun h => q28) (Tropic.fork Mist.kit 29 (fun h =>
       Tropic.Op.sub Mist.kit q28 q24) fun h => Tropic.Op.sub Mist.kit q12 q26)))) }
     have q31 := Tropic.spot_intro Mist.kit q30 3 (Real.log q5) 51 rfl rfl
     have q32 := Tropic.spot_intro Mist.kit q30 1 (Real.log s) 51 rfl rfl
     have q33 := Tropic.Lin.rscale _ _ _ _ q31 _ _ q32 _ _ (Mist.Rule.log_pow s 2)
     have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q30 4 q8 51 rfl rfl) _ _ q31 _ _ (Tropic.spot_intro Mist.kit q30 5 q7 51 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q5))
     have q35 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.rzNeg _ _ _ q34)
     have q36 := Tropic.spot_intro Mist.kit q30 2 (Real.log q3) 51 rfl rfl
     have q37 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log s)
     have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q30 0 q4 51 rfl rfl) _ _ q32 _ _ q36 q37
     have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q38) _ q35
     have q40 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q30 _ _ q32 q7 _ (Tropic.spot_intro Mist.kit q30 5 q7 51 rfl rfl) _ _ (@Tropic.spot_intro _ q30 6 _ 51 rfl rfl) rfl)
     have q41 := Tropic.spot_intro Mist.kit q30 7 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log s) q7) q10) 51 rfl rfl
     have q42 := Tropic.spot_intro Mist.kit q30 6 (Tropic.Op.add Mist.kit (Real.log s) q7) 51 rfl rfl
     have q43 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log s) q7) q10
     have q44 := Tropic.Lin.radd _ _ _ _ q41 _ _ (Tropic.spot_intro Mist.kit q30 8 q10 51 rfl rfl) _ _ q42 q43
     have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q30 9 q12 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q30 10 q14 51 rfl rfl) _ _ (@Tropic.spot_intro _ q30 11 _ 51 rfl rfl) rfl
     have q46 := Tropic.Lin.rzPlus _ _ _ q40 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q45)
     have q47 := Tropic.spot_intro Mist.kit q30 14 (Tropic.Op.sub Mist.kit q10 q16) 51 rfl rfl
     have q48 := Tropic.Lin.radd _ _ _ _ q47 _ _ (Tropic.spot_intro Mist.kit q30 13 q16 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q30 8 q10 51 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q16)
     have q49 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q30 q18 _ (@Tropic.spot_intro _ q30 15 q18 51 rfl rfl) q14 _ (Tropic.spot_intro Mist.kit q30 10 q14 51 rfl rfl) _ _ (@Tropic.spot_intro _ q30 16 _ 51 rfl rfl) rfl)
     have q50 := Tropic.spot_intro Mist.kit q30 12 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q12 q14) q16) 51 rfl rfl
     have q51 := Tropic.spot_intro Mist.kit q30 11 (Tropic.Op.add Mist.kit q12 q14) 51 rfl rfl
     have q52 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q12 q14) q16
     have q53 := Tropic.Lin.radd _ _ _ _ q50 _ _ (Tropic.spot_intro Mist.kit q30 13 q16 51 rfl rfl) _ _ q51 q52
     have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q53) _ (Tropic.Lin.rzPlus _ _ _ q48 _ q49)
     have q55 := Tropic.spot_intro Mist.kit q30 17 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q18 q14) q20) 51 rfl rfl
     have q56 := Tropic.spot_intro Mist.kit q30 16 (Tropic.Op.add Mist.kit q18 q14) 51 rfl rfl
     have q57 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q18 q14) q20
     have q58 := Tropic.Lin.radd _ _ _ _ q55 _ _ (Tropic.spot_intro Mist.kit q30 18 q20 51 rfl rfl) _ _ q56 q57
     have q59 := Tropic.spot_intro Mist.kit q30 19 (Real.log q21) 51 rfl rfl
     have q60 := Tropic.Lin.rscale _ _ _ _ q59 _ _ q32 _ _ (Mist.Rule.log_pow s 4)
     have q61 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzNeg _ _ _ q60)
     have q62 := Tropic.spot_intro Mist.kit q30 20 (Tropic.Op.sub Mist.kit q20 (Real.log q21)) 51 rfl rfl
     have q63 := Tropic.Lin.radd _ _ _ _ q62 _ _ q59 _ _ (Tropic.spot_intro Mist.kit q30 18 q20 51 rfl rfl) (Tropic.Op.subRow Mist.kit q20 (Real.log q21))
     have q64 := Tropic.Lin.radd Mist.kit q30 q22 (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.spot_intro Mist.kit q30 21 q22 51 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.spot_intro Mist.kit q30 9 q12 51 rfl rfl) q18
       (Tropic.Pack.spot (Nat.pow 51 15)) (Tropic.spot_intro Mist.kit q30 15 q18 51 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q12)
     have q65 := Tropic.Lin.rzNeg Mist.kit q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15)))) q64
     have q66 := Tropic.Lin.rzPlus _ _ _ q61 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q65)
     have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q39 _ q46) _ (Tropic.Lin.rzPlus _ _ _ q54 _ q66)
     have q68 := Tropic.Step.of_zero Mist.kit (Real.log q3) true Real.log_one
     have q69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q67) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q36 q68)
     let q71 : ℝ := Tropic.Op.sub Mist.kit q6 q5
     have q73 := fun (q70 : ¬Tropic.Good Mist.kit true false q71) => have q72 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q71) (Tropic.Op.leSub Mist.kit q6 q5) (Tropic.Step.sign_cover _ _ q70) :);
       (Iff.mp (Tropic.Op.ltNot Mist.kit q5 q6) h₁ q72 :)
     have q75 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) s
     have q81 := fun (q74 : Tropic.Good Mist.kit true true q5) => have q76 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit s q5 1 rfl) q74 :); have q77 := (@Iff.mp (Tropic.Good Mist.kit false false q5)
       (Tropic.Good Mist.kit false false s) (Tropic.Step.pow_zero_link Mist.kit s q5 1 rfl) q76 :); have q78 := (@Iff.mpr (Tropic.Good Mist.kit false false q23) (Tropic.Good Mist.kit false false s)
       (Tropic.Step.pow_zero_link Mist.kit s q23 2 rfl) q77 :); have q79 := (Iff.mp (Tropic.Step.pow_odd Mist.kit s q23 1 rfl true) (Tropic.Step.of_zero Mist.kit q23 true q78) :);
       (@Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q75 hs q79 :)
     have q82 := Mist.Rule.bridge_l q6 q5 false (Classical.byContradiction q73) q81
     have q83 := Tropic.Lin.ofGood _ _ true q4 false _ _ (Tropic.spot_intro Mist.kit q30 4 q8 51 rfl rfl) q82
     have q88 := fun (q84 : Tropic.Good Mist.kit false false s) => have q85 := (@Iff.mpr (Tropic.Good Mist.kit false false q23) (Tropic.Good Mist.kit false false s) (Tropic.Step.pow_zero_link Mist.kit s q23 2 rfl) q84 :);
       have q86 := (Iff.mp (Tropic.Step.pow_odd Mist.kit s q23 1 rfl true) (Tropic.Step.of_zero Mist.kit q23 true q85) :); (@Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q75 hs q86 :)
     have q92 := fun (q90 : Tropic.Good Mist.kit true true q71) => Iff.mp (Tropic.Op.ltNot Mist.kit q5 q6) h₁ (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q6 q5) q90)
     have q94 := fun (q89 : Tropic.Good Mist.kit false false q6) => Mist.Rule.bridge_pn q6 q5 false q92 (Tropic.Step.pow_even Mist.kit s q5 1 rfl) (Tropic.Step.of_zero Mist.kit q6 true q89)
     have q95 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit s q6 q9 rfl q88 q94)
     have q96 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log s) q7) q10) true q95
     have q97 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 4)) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q41 q96)
     have q102 := fun (q99 : ¬Tropic.Good Mist.kit true false q23) => have q100 := (Iff.mp (Tropic.Step.pow_odd Mist.kit s q23 1 rfl true) (Tropic.Step.sign_cover _ _ q99) :);
       (@Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q75 hs q100 :)
     have q103 := Iff.mp (Tropic.Step.pow_odd Mist.kit s q23 1 rfl false) (Classical.byContradiction q102)
     have q104 := Mist.Rule.bridge_nn q6 q5 false (Classical.byContradiction q73) (Tropic.Step.pow_even Mist.kit s q5 1 rfl)
     have q105 := Tropic.Step.prod_sign Mist.kit s q6 q9 (@Eq.refl ℝ q9) false false q103 q104
     have q107 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q13
     have q109 := fun (q106 : ¬Tropic.Good Mist.kit true false q13) => @Iff.mp (0 < q13) (¬Tropic.Good Mist.kit true true q13) q107 (@AV.meter_pos _ qi2 qi1 qi3 n 1 w v) (Tropic.Step.sign_cover _ _ q106)
     have q111 := @Iff.mp (s * q6 ≤ AV.fee X n 1 w (f j) v) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q15)) (Tropic.Op.leSub Mist.kit q9 q15) hj
     have q114 := fun (q98 : Tropic.Good Mist.kit false false q11) => have q110 := (Tropic.Step.prod_sign _ _ _ q15 rfl _ _ (Tropic.Step.of_zero Mist.kit q11 true q98) (Classical.byContradiction q109) :);
       have q112 := (Tropic.Step.sign_zero _ _ q105 (Mist.Rule.bridge_nn q9 q15 true q111 q110) :); (Tropic.Step.prod_nz Mist.kit s q6 q9 rfl q88 q94 q112 :)
     have q117 := fun (q115 : Tropic.Good Mist.kit false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good Mist.kit true true q13) q107 (@AV.meter_pos _ qi2 qi1 qi3 n 1 w v) (Tropic.Step.of_zero Mist.kit q13 true q115)
     have q118 := Tropic.Step.prod_nz Mist.kit q11 q13 q15 rfl q114 q117
     have q119 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q12 q14) q16) false (Mist.Rule.log_mul _ _ _ rfl q118)
     have q122 := fun (q120 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit s q6 q9 rfl q88 q94 (Tropic.Step.sign_zero _ _ q105 q120)
     have q123 := Tropic.Lin.ofGood _ _ true q4 true _ _ q47 (Mist.Rule.bridge_lr q9 q15 false q111 q122)
     have q124 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q50 q119) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))) q123
     have q127 := Tropic.spot_intro Mist.kit q30 22 (Real.log q23) 51 rfl rfl
     have q128 := Tropic.Lin.rscale _ _ _ _ q127 _ _ q32 _ _ (Mist.Rule.log_pow s 3)
     have q129 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q30 23 _ 51 rfl rfl) _ _ q127 _ _ (Tropic.spot_intro Mist.kit q30 24 q24 51 rfl rfl) (Tropic.Op.subRow Mist.kit q24 (Real.log q23))
     have q130 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q128) _ (Tropic.Lin.rzPlus _ _ _ q129 _ q33)
     have q131 := Tropic.Lin.rzPlus _ _ _ q130 _ (@Tropic.Lin.rzPlus _ q30 _ (Tropic.Lin.rzNeg _ _ _ q34) _ (@Tropic.Lin.rzPlus _ q30 _ q40 _ q44))
     have q132 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q30 q26 _ (@Tropic.spot_intro _ q30 25 q26 51 rfl rfl) q14 _ (Tropic.spot_intro Mist.kit q30 10 q14 51 rfl rfl) _ _ (@Tropic.spot_intro _ q30 26 _ 51 rfl rfl) rfl)
     have q133 := Tropic.spot_intro Mist.kit q30 26 (Tropic.Op.add Mist.kit q26 q14) 51 rfl rfl
     have q134 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q26 q14) q28
     have q135 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q30 27 q29 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q30 28 q28 51 rfl rfl) _ _ q133 q134
     have q136 := Tropic.spot_intro Mist.kit q30 29 (Tropic.Op.sub Mist.kit q28 q24) 51 rfl rfl
     have q137 := Tropic.Lin.radd _ _ _ _ q136 _ _ (Tropic.spot_intro Mist.kit q30 24 q24 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q30 28 q28 51 rfl rfl) (Tropic.Op.subRow Mist.kit q28 q24)
     have q138 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q30 30 _ 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q30 25 q26 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q30 9 q12 51 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q26)
     have q139 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q132 _ q135) _ (Tropic.Lin.rzPlus _ _ _ q137 _ q138)
     have q140 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q30 _ q45 _ (@Tropic.Lin.rzPlus _ q30 _ (Tropic.Lin.rzNeg _ _ _ q53) _ q48)) _ q139
     have q141 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q131 _ q140)
     have q154 := Tropic.Step.prod_sign _ q25 _ q27 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q109)
     have q155 := @Iff.mp (AV.fee X n 1 w (h j) v ≤ Trap.probe X w m b a (c - v)) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q27 q2)) (Tropic.Op.leSub Mist.kit q27 q2) (And.right (cmp v))
     have q161 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))) (@Tropic.Lin.ofGood _ q30 _ q8 _ _ _ q41 q96) (Tropic.Pack.spot (Nat.pow 51 12)) (@Tropic.Lin.ofGood _ q30 _ q8 _ _ _ q50 q119)
     have q165 := Tropic.Lin.ofGood _ _ true q8 true _ _ q47 (Mist.Rule.bridge_lr q9 q15 false q111 q122)
     have q175 := fun (q171 : Tropic.Good Mist.kit true true q11) => have q172 := (Tropic.Step.prod_sign _ _ _ q15 rfl _ _ q171 (Classical.byContradiction q109) :); have q173 := (Tropic.Step.sign_zero _ _ q105
       (Mist.Rule.bridge_nn q9 q15 true q111 q172) :); (Tropic.Step.prod_nz Mist.kit s q6 q9 rfl q88 q94 q173 :)
     have q187 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q19 q21)) (Tropic.Op.leSub Mist.kit q19 q21) (near' v)
     have q189 := Tropic.Step.prod_sign _ q17 _ q19 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q109)
     have q201 := fun (q198 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 s)) => have q199 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 s)) (Tropic.Op.leSub Mist.kit q3 s) q198 :);
       (@Iff.mp (s < 1) _ (Tropic.Op.ltNot Mist.kit s q3) hs' q199 :)
     have q202 := @Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q75 hs
     have q204 := fun (q1 : (¬s ^ 3 < q2 :)) => have q144 := (fun (q142 : ¬Tropic.Op.le Mist.kit q2 q23) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q23 q2) q142) :); have q145 := (@Iff.mp _ (Tropic.Good Mist.kit true true
       (Tropic.Op.sub Mist.kit q2 q23)) (Tropic.Op.leSub Mist.kit q2 q23) (Classical.byContradiction q144) :); have q180 := (fun (q126 : DFunLike.coe (World.v w) (f j v) ≤ DFunLike.coe (World.v w) (h j v)) => have q148 := (@Iff.mp _
       (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q25)) (Tropic.Op.leSub Mist.kit q11 q25) q126 :); have q153 := (fun (q147 : Tropic.Good Mist.kit false false q25) => have q149 := (Mist.Rule.bridge_nn q11 q25 true q148
       (Tropic.Step.of_zero Mist.kit q25 true q147) :); have q150 := (Tropic.Step.prod_sign Mist.kit q11 q13 q15 (@Eq.refl ℝ q15) true false q149 (Classical.byContradiction q109) :); have q151 := (Tropic.Step.sign_zero _ _ q105
       (Mist.Rule.bridge_nn q9 q15 true q111 q150) :); (Tropic.Step.prod_nz Mist.kit s q6 q9 rfl q88 q94 q151 :) :); have q158 := (fun (q146 : Tropic.Good Mist.kit true true q2) => have q156 := (Tropic.Step.sign_zero _ _ q154
       (Mist.Rule.bridge_nn q27 q2 true q155 q146) :); (Tropic.Step.prod_nz Mist.kit q25 q13 q27 rfl q153 q117 q156 :) :); have q159 := (Tropic.Lin.ofGood _ _ true q8 true _ _ (@Tropic.spot_intro _ q30 23 _ 51 rfl rfl)
       (Mist.Rule.bridge_lr q2 q23 false q145 q158) :); have q160 := (Tropic.Lin.plus _ _ _ _ _ q141 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))) q159 :); have q162 := (Tropic.Step.prod_nz Mist.kit q25 q13 q27 rfl q153 q117 :);
       have q163 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q162) :); have q164 := (Tropic.Lin.ofGood Mist.kit q30 true q8 true q29 (Tropic.Pack.spot (Nat.pow 51 27))
       (Tropic.spot_intro Mist.kit q30 27 q29 51 rfl rfl) q163 :); have q166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))) q165 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 27))) q164 :);
       have q169 := (fun (q167 : Tropic.Good Mist.kit true true q27) => Tropic.Step.prod_nz Mist.kit q25 q13 q27 rfl q153 q117 (Tropic.Step.sign_zero _ _ q154 q167) :); have q170 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q136
       (Mist.Rule.bridge_lr q27 q2 false q155 q169) :); have q176 := (Tropic.Lin.ofGood _ _ true q8 true _ _ (@Tropic.spot_intro _ q30 30 _ 51 rfl rfl) (Mist.Rule.bridge_lr q11 q25 false q148 q175) :); have q177 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 29))) q170 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 30))) q176 :); have q178 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q160 _ q161) _
       (Tropic.Lin.plus _ _ _ _ _ q166 _ q177) :); (Tropic.Lin.finish Mist.kit q30 true q8 true (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.spot_intro Mist.kit q30 4 q8 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 3))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24)))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 51 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4))
       (Tropic.Pack.spot (Nat.pow 51 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.spot (Nat.pow 51 5)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14))
       (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 25))
       (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 27)) (Tropic.Pack.spot (Nat.pow 51 28))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 29)) (Tropic.Pack.spot (Nat.pow 51 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 28))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 30)) (Tropic.Pack.spot (Nat.pow 51 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))) (Tropic.Pack.spot (Nat.pow 51 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 30)))))) q178 0 (@Tropic.checked _ q30 _ 51 rfl rfl)
       (Mist.Rule.bridge_s q6 q5 false q92 q81) :) :); have q181 := (Tropic.Op.orElim _ _ (@And.right _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ _ _ qi4))) q180 :); have q182 := (@Iff.mp _ (Tropic.Good Mist.kit false false
       (Tropic.Op.sub Mist.kit q17 q11)) (Tropic.Op.eqSub Mist.kit q17 q11) q181 :); have q184 := (fun (q125 : Tropic.Good Mist.kit false false q17) => Mist.Rule.bridge_np q17 q11 false (Tropic.Step.of_zero _ _ false q182) q175
       (Tropic.Step.of_zero Mist.kit q17 true q125) :); have q185 := (Tropic.Step.prod_nz Mist.kit q17 q13 q19 rfl q184 q117 :); have q186 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q18 q14) q20) true
       (Mist.Rule.log_mul _ _ _ rfl q185) :); have q191 := (fun (q188 : Tropic.Good Mist.kit true true q19) => Tropic.Step.prod_nz Mist.kit q17 q13 q19 rfl q184 q117 (Tropic.Step.sign_zero _ _ q189 q188) :);
       have q192 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q62 (Mist.Rule.bridge_lr q19 q21 false q187 q191) :); have q193 := (Tropic.Step.of_zero Mist.kit q22 false (Mist.Rule.bridge_eq _ _ q182) :);
       have q194 := (Tropic.Lin.ofGood Mist.kit q30 true q4 false q22 (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.spot_intro Mist.kit q30 21 q22 51 rfl rfl) q193 :); have q195 := (Tropic.Lin.plus Mist.kit q30 true q4 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 20))) q192 (Tropic.Pack.spot (Nat.pow 51 21)) q194 :); have q196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q55 q186) _ q195 :);
       have q197 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q69 _ q97) _ (Tropic.Lin.plus _ _ _ _ _ q124 _ q196) :);
       (Tropic.Lin.finish Mist.kit q30 true q4 true (Tropic.Pack.spot (Nat.pow 51 0)) (@Tropic.spot_intro _ _ 0 _ 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4))
          (Tropic.Pack.spot (Nat.pow 51 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.spot
          (Nat.pow 51 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 51 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 51 15)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17))
          (Tropic.Pack.spot (Nat.pow 51 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 51 1)) 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 20)) (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18))))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))))))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 51 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 51 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 20))) (Tropic.Pack.spot (Nat.pow 51 21)))))) q197 0
          (@Tropic.checked _ q30 _ 51 rfl rfl) (Mist.Rule.bridge_s q3 s false q201 q202) :)
     exact Classical.byContradiction q204)

public theorem of_prepared [MetricKit] (input : PreparedExists) : Theory where
  trap X _ F _ d := by
    have := d.algebraic
    obtain ⟨B, s, hs, hs', prepare⟩ := input X d
    obtain ⟨D, bound⟩ := diff_bound X d (pow_pos hs 3)
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 : ℝ := Tropic.Op.pow Mist.kit s 3
           let q3 : ℝ := Tropic.Op.pow Mist.kit s 2
           let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
           let q5 : ℝ := Tropic.Step.one Mist.kit
           let q6 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log s) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h =>
             q4) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log s)) fun h => Real.log q5)) }
           have q7 := Tropic.spot_intro Mist.kit q6 0 (Real.log q2) 17 rfl rfl
           have q8 := Tropic.spot_intro Mist.kit q6 1 (Real.log s) 17 rfl rfl
           have q9 := Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ (Mist.Rule.log_pow s 3)
           have q10 := Tropic.spot_intro Mist.kit q6 2 (Real.log q3) 17 rfl rfl
           have q11 := Tropic.Lin.rscale _ _ _ _ q10 _ _ q8 _ _ (Mist.Rule.log_pow s 2)
           have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q11
           have q13 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
           have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q6 3 q4 17 rfl rfl) _ _ q10 _ _ q7 q13
           have q15 := Tropic.Lin.rzNeg Mist.kit q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) q14
           have q16 := Tropic.spot_intro Mist.kit q6 4 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log s)) 17 rfl rfl
           have q17 := Tropic.spot_intro Mist.kit q6 5 (Real.log q5) 17 rfl rfl
           have q18 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log s)
           have q19 := Tropic.Lin.rzNeg Mist.kit q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))
             (Tropic.Lin.radd _ _ _ _ q16 _ _ q8 _ _ q17 q18)
           have q20 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q19)
           have q21 := Tropic.Step.of_zero Mist.kit (Real.log q5) true Real.log_one
           have q22 := Tropic.Lin.ofGood Mist.kit q6 true q4 true (Real.log q5) (Tropic.Pack.spot (Nat.pow 17 5)) q17 q21
           have q26 := fun (q23 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q5 s)) => have q24 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 s)) (Tropic.Op.leSub Mist.kit q5 s)
             (Tropic.Step.sign_cover _ _ q23) :); (@Iff.mp (s < 1) _ (Tropic.Op.ltNot Mist.kit s q5) hs' q24 :)
           have q27 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) s
           have q28 := @Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q27 hs
           have q29 := Mist.Rule.bridge_l q5 s false (Classical.byContradiction q26) q28
           have q30 := Tropic.Lin.ofGood Mist.kit q6 true q4 false (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log s)) (Tropic.Pack.spot (Nat.pow 17 4)) q16 q29
           have q31 := Tropic.Lin.plus Mist.kit q6 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q22 (Tropic.Pack.spot (Nat.pow 17 4)) q30
           have q32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q20) _ q31
           have q42 := fun (q36 : Tropic.Good Mist.kit true true q3) => have q37 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit s q3 1 rfl) q36 :); have q38 := (@Iff.mp (Tropic.Good Mist.kit false false q3)
             (Tropic.Good Mist.kit false false s) (Tropic.Step.pow_zero_link Mist.kit s q3 1 rfl) q37 :); have q39 := (@Iff.mpr (Tropic.Good Mist.kit false false q2) (Tropic.Good Mist.kit false false s)
             (Tropic.Step.pow_zero_link Mist.kit s q2 2 rfl) q38 :); have q40 := (Iff.mp (Tropic.Step.pow_odd Mist.kit s q2 1 rfl true) (Tropic.Step.of_zero Mist.kit q2 true q39) :);
             (@Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q27 hs q40 :)
           have q44 := fun (q1 : (¬s ^ 3 ≤ s ^ 2 :)) => have q35 := (fun (q33 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q34 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3))
             (Tropic.Op.leSub Mist.kit q2 q3) q33 :); (q1 q34 :) :); (Tropic.Lin.finish Mist.kit q6 true q4 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 3))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2)))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 17 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.spot (Nat.pow 17 4)))) q32 0
                                                                        (@Tropic.checked _ q6 _ 17 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q35 q42) :)
           exact Classical.byContradiction q44)) (show s^2 < s by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 : ℝ := Tropic.Op.pow Mist.kit s 2
                                                                   have q3 := Tropic.Op.subRow Mist.kit (Real.log s) (Real.log q2)
                                                                   let q4 : ℝ := Tropic.Step.one Mist.kit
                                                                   let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log s)
                                                                   let q6 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log s) (Tropic.fork Mist.kit 2
                                                                     (fun h => Tropic.Op.sub Mist.kit (Real.log s) (Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => q5) fun h => Real.log q4)) }
                                                                   have q7 := Tropic.spot_intro Mist.kit q6 2 (Tropic.Op.sub Mist.kit (Real.log s) (Real.log q2)) 13 rfl rfl
                                                                   have q8 := Tropic.spot_intro Mist.kit q6 0 (Real.log q2) 13 rfl rfl
                                                                   have q9 := Tropic.spot_intro Mist.kit q6 1 (Real.log s) 13 rfl rfl
                                                                   have q10 := Tropic.spot_intro Mist.kit q6 4 (Real.log q4) 13 rfl rfl
                                                                   have q11 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log s)
                                                                   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q6 3 q5 13 rfl rfl) _ _ q9 _ _ q10 q11
                                                                   have q13 := Tropic.Lin.rzNeg Mist.kit q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 13 4)))) q12
                                                                   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q3) _ q13
                                                                   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _
                                                                     (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) 1 2 (@Mist.Rule.log_pow s 2))) _ q14
                                                                   have q19 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) s
                                                                   have q20 := @Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q19 hs
                                                                   have q22 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                                                                   have q23 := Tropic.Lin.ofGood Mist.kit q6 true q5 true (Real.log q4) (Tropic.Pack.spot (Nat.pow 13 4)) q10 q22
                                                                   have q29 := fun (q26 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 s)) => have q27 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                                                     (Tropic.Op.sub Mist.kit q4 s)) (Tropic.Op.leSub Mist.kit q4 s) q26 :); (@Iff.mp (s < 1) _ (Tropic.Op.ltNot Mist.kit s q4) hs' q27 :)
                                                                   have q31 := fun (q1 : (¬s ^ 2 < s :)) => have q17 := (fun (q16 : ¬Tropic.Op.le Mist.kit s q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 s) q16) :); have q18 := (@Iff.mp _
                                                                     (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit s q2)) (Tropic.Op.leSub Mist.kit s q2) (Classical.byContradiction q17) :);
                                                                     have q21 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q7 (Mist.Rule.bridge_lr s q2 false q18 q20) :); have q24 := (Tropic.Lin.plus Mist.kit q6 true q5 (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 13 2))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _
                                                                     (Tropic.Lin.ofZero _ _ true q5 _ q15) _ q24 :); (Tropic.Lin.finish Mist.kit q6 true q5 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl)
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                        (Nat.pow 13 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2)))) (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0)))
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                        (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
                                                                                                                        (Tropic.Pack.spot (Nat.pow 13 4))))) q25 0 (@Tropic.checked _ q6 _ 13 rfl rfl)
                                                                                                                        (Mist.Rule.bridge_s q4 s false q29 q20) :)
                                                                   exact Classical.byContradiction q31)) hs'.le
    let C := max B ⌈D⌉₊
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (pow_pos hs 4)
      (show (2:ℝ)⁻¹ < 1 by norm_num)
    refine ⟨C, r, fun n hn T ht V _ hV p hp e => ?_⟩
    have le : n^B ≤ n^C := Nat.pow_le_pow_right (by omega) (le_max_left ..)
    obtain ⟨h, prep⟩ := prepare n hn T ht V hV p (hp.mono le_rfl le) e
    refine ⟨h, prep.sections, fun f mem cov near => ?_⟩
    have near' j x : X.fee n 1 (.fin e) (f j - h j) x ≤ s^4 := by
      refine (near j x).trans (le_trans ?_ hr.le)
      have : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
      gcongr
    obtain ⟨trans, sep⟩ := prep.stable f mem (fun j x => (near' j x).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                                let q2 : ℝ := Tropic.Step.one Mist.kit
                                                                                have q3 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log s)
                                                                                let q4 : ℝ := Tropic.Op.pow Mist.kit s 4
                                                                                let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log s)
                                                                                let q6 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log s)
                                                                                                                        (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2)
                                                                                  (Real.log s)) fun h => Real.log q2)) }
                                                                                have q7 := Tropic.spot_intro Mist.kit q6 3 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log s)) 25 rfl rfl
                                                                                have q8 := Tropic.spot_intro Mist.kit q6 1 (Real.log s) 25 rfl rfl
                                                                                have q9 := Tropic.spot_intro Mist.kit q6 4 (Real.log q2) 25 rfl rfl
                                                                                have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q3)
                                                                                have q11 := Tropic.spot_intro Mist.kit q6 0 (Real.log q4) 25 rfl rfl
                                                                                have q12 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log s)
                                                                                have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q6 2 q5 25 rfl rfl) _ _ q8 _ _ q11 q12
                                                                                have q14 := Tropic.Lin.rzNeg Mist.kit q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 1)))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) q13
                                                                                have q15 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzTimes _ _ _ q10 3)
                                                                                have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _
                                                                                  (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) 1 4 (@Mist.Rule.log_pow s 4))) _ q15
                                                                                have q17 := Tropic.Step.of_zero Mist.kit (Real.log q2) true Real.log_one
                                                                                have q18 := Tropic.Lin.times Mist.kit q6 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q9 q17) 3
                                                                                have q22 := fun (q19 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q2 s)) => have q20 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                                                                  (Tropic.Op.sub Mist.kit q2 s)) (Tropic.Op.leSub Mist.kit q2 s) (Tropic.Step.sign_cover _ _ q19) :);
                                                                                  (@Iff.mp (s < 1) _ (Tropic.Op.ltNot Mist.kit s q2) hs' q20 :)
                                                                                have q23 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) s
                                                                                have q24 := @Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q23 hs
                                                                                have q25 := Mist.Rule.bridge_l q2 s false (Classical.byContradiction q22) q24
                                                                                have q26 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Lin.ofGood _ _ true q5 false _ _ q7 q25) 3
                                                                                have q27 := Tropic.Lin.plus Mist.kit q6 true q5 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) 3) q18 (Tropic.Pack.times
                                                                                  (Tropic.Pack.spot (Nat.pow 25 3)) 3) q26
                                                                                have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q16) _ q27
                                                                                have q33 := fun (q1 : (¬s ^ 4 ≤ s :)) => have q31 := (fun (q29 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 s)) => have q30 := (@Iff.mpr _
                                                                                  (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 s)) (Tropic.Op.leSub Mist.kit q4 s) q29 :); (q1 q30 :) :);
                                                                                  (Tropic.Lin.finish Mist.kit q6 true q5 true (Tropic.Pack.spot (Nat.pow 25 2)) (@Tropic.spot_intro _ _ 2 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                     (Nat.pow 25 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot
                                                                                     (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) 3))) (Tropic.Pack.plus
                                                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) 3) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 3))) q28 0
                                                                                     (@Tropic.checked _ q6 _ 25 rfl rfl) (Mist.Rule.bridge_s q4 s false q31 q24) :)
                                                                                exact Classical.byContradiction q33)))
    refine ⟨trans, fun u hu sm _ => ?_⟩
    have dc : D ≤ C := (Nat.le_ceil D).trans (Nat.cast_le.mpr (le_max_right ..))
    refine (bound V (T.field V u) hV (T.le_field ..) p e (T.ctr e - u) ?_
      (fix sep hu hs sm hV cov)
      (distinguish sep hu hs hs' prep.probe near')).trans (by gcongr)
    exact (X.auto_defined_of_le d ((T.base_le_field ..).trans le_sup_left)).mp
      (((T.defined_ctr e).mono
        ((show padQ e ≤ ur e from le_sup_left).trans le_sup_right)).sub_twist
          ((sm.defined_field V).mono le_sup_left))

end SAV.Trap
