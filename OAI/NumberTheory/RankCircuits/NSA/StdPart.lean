-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.Residue

/- For related functions on finite elements, see `Mathlib.Algebra.Order.Ring.StandardPart`. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Growth

class EmbedStd (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  up : ℝ → K
  mono : StrictMono up
  add (a b : ℝ) : up (a+b) = up a + up b
  mul (a b : ℝ) : up (a*b) = up a * up b
  zero : up 0 = 0
  one : up 1 = 1

instance : EmbedStd ℝˢ where
  up := std
  mono := std_strictMono
  add := std_add
  mul := std_mul
  zero := rfl
  one := rfl

instance (g : Scale) : EmbedStd g.R where
  up := g.ofReal
  mono _ _ h := Scale.R.val_lt.mp (std_strictMono h)
  add a b := Scale.R.val_eq.mp (std_add a b)
  mul a b := Scale.R.val_eq.mp (std_mul a b)
  zero := rfl
  one := rfl

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]

namespace EmbedStd

variable (K) in
abbrev hom : ℝ →+* K where
  toFun := up
  map_zero' := zero
  map_one' := one
  map_add' := add
  map_mul' := mul

lemma ofNat (n : ℕ) [n.AtLeastTwo] : (up (ofNat(n)) : K) = ofNat(n) :=
  map_ofNat (hom K) n
lemma natCast (n : ℕ) : (up (↑n) : K) = ↑n :=
  map_natCast (hom K) n
lemma intCast (n : ℤ) : (up (↑n) : K) = ↑n :=
  map_intCast (hom K) n
lemma ratCast (n : ℚ) : (up (↑n) : K) = ↑n :=
  map_ratCast (hom K) n
lemma neg (a : ℝ) : (up (-a) : K) = -(up a) :=
  map_neg (hom K) a
lemma inv (a : ℝ) : (up (a⁻¹) : K) = (up a)⁻¹ :=
  map_inv₀ (hom K) a
lemma abs (a : ℝ) : (up (|a|) : K) = |(up a)| :=
  by rw [abs_eq_max_neg, abs_eq_max_neg, mono.monotone.map_max, neg]
lemma sub (a b : ℝ) : (up (a-b) : K) = (up a)-(up b) :=
  map_sub (hom K) a b
lemma div (a b : ℝ) : (up (a/b) : K) = (up a)/(up b) :=
  map_div₀ (hom K) a b
lemma pow (a : ℝ) (n : ℕ) : (up (a^n) : K) = (up a)^n :=
  map_pow (hom K) a n
lemma min (a b : ℝ) : (up (min a b) : K) = min (up a) (up b) :=
  mono.monotone.map_min
lemma max (a b : ℝ) : (up (max a b) : K) = max (up a) (up b) :=
  mono.monotone.map_max

lemma eq (a b : ℝ) : (up a : K) = up b ↔ a = b := mono.injective.eq_iff
lemma lt (a b : ℝ) : (up a : K) < up b ↔ a < b := mono.lt_iff_lt
lemma le (a b : ℝ) : (up a : K) ≤ up b ↔ a ≤ b := mono.le_iff_le

lemma bounded (a : ℝ) : (up a : K) ≼ 1 := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt |a| (by norm_num : (1:ℝ)<2)
  refine ⟨n, ?_⟩
  have l := (le (K := K) ..).mpr h.le
  rw [abs, pow, ofNat] at l
  simpa using l

theorem estimates (a : ℝ) :
    ((up a : K) ≼ 1) ∧ ((up a : K) = 0 ∨ 1 ≼ (up a : K)) := by
  have h := bounded (K := K) (a⁻¹)
  rw [inv] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : K := up a
   let q5 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   let q6 := Tropic.Step.two q5
   have q12 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q3) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q3⁻¹) }) 1 (Tropic.Step.one q5) 9 rfl rfl
   have q13 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q12)
   have q14 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q6 _ q13) 2
   have q20 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q3) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q3⁻¹) }) 0 q3 9 rfl rfl
   have q21 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q3) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q3⁻¹) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 2)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
   have q23 := fun (q1 : ¬(Grow 2 q3 1 ∧ (q3 = 0 ∨ Grow 2 1 q3))) => have q8 := (fun (q4 : Tropic.Cmp q5 q6 (Tropic.Step.one q5) q3) => q1 (@And.intro _ _ (@bounded K _ _ qi3 _ a) (@Or.inr _ _ q4)) :); have q11 := (fun
     (q9 : Tropic.Good q5 false false q3) => q1 (@And.intro _ _ (@bounded K _ _ qi3 _ a) (@Or.inl _ _ q9)) :); have q17 := (fun (q15 : Tropic.Good q5 false false q3⁻¹) => have q16 := (@Or.inl (q3 = 0) (Grow 2 1 q3) (@Iff.mp _ _
     (@Tropic.Step.inv_good q5 q3 _ rfl _ _) q15) :); (q1 (And.intro (@bounded _ _ _ qi3 _ a) q16) :) :); have q18 := (Tropic.Mag.weak _ _ _ q6 _ _ (@Tropic.spot_intro q5 _ 2 _ 9 rfl rfl) _ _ q12 h q17 (Tropic.Mag.rootMark q5 q6) :);
     have q19 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q6 _ (@Tropic.Mag.ofInv q5 _ q3 _ (@Tropic.spot_intro q5 _ 0 q3 9 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 9 rfl rfl) rfl q11)) _ q18 :);
     have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q12 q8 q11 _ (Tropic.Mag.plus _ _ _ _ q14 _ q19) q21 :); (Tropic.Mag.finish _ _ q22 :)
   exact Classical.byContradiction q23)

lemma hyper (a : ℝ) : up a = std a := rfl
lemma residue (g : Scale) (a : ℝ) : up a = g.ofReal a := rfl

lemma gap (a b : ℝ) :
    (up a : K) =ₐ[2] up b ↔ (up a : K) = up b := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : K := up a - up b
   let q6 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   let q7 := Tropic.Step.two q6
   let q8 : K := up (a - b)
   have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 q4) fun h => q4) (Tropic.fork q6 2 (fun h => q8) fun h => Tropic.Step.one q6) }) 0 (Tropic.Op.sub q6 q8 q4) 7 rfl rfl
   have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 q4) fun h => q4) (Tropic.fork q6 2 (fun h => q8) fun h => Tropic.Step.one q6) }) 1 q4 7 rfl rfl
   have q15 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 q4) fun h => q4) (Tropic.fork q6 2 (fun h => q8) fun h => Tropic.Step.one q6) }) 2 q8 7 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Op.subRow q6 q8 q4)
   have q17 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q4)) (Tropic.Op.eqSub q6 q8 q4) (@sub _ _ _ qi3 _ a b)
   have q26 := fun (q24 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q24)
   have q27 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 q4) fun h => q4) (Tropic.fork q6 2 (fun h => q8) fun h => Tropic.Step.one q6) }) 3 (Tropic.Step.one q6) 7 rfl rfl
   have q31 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 q4) fun h => q4) (Tropic.fork q6 2 (fun h => q8) fun h => Tropic.Step.one q6) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q46 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 q4) fun h => q4) (Tropic.fork q6 2 (fun h => q8) fun h => Tropic.Step.one q6) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) 1))) 7 rfl rfl
   have q62 := fun (q1 : ¬(AlmostEq (OfNat.ofNat (nat_lit 2)) (@up _ qi1 qi2 qi3 _ a) (@up _ qi1 qi2 qi3 _ b) ↔ Eq.{u_1 + 1} (α := K) (@up _ qi1 qi2 qi3 _ a) (@up _ qi1 qi2 qi3 _ b))) => have q37 := (fun (q3 : ¬Grow 2 1 q4) =>
     have q11 := (fun (q9 : Tropic.Good q6 false false q4) => q1 (@Tropic.Op.iffPos _ _ q3 (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 _ _) q9)) :); have q21 := (fun (q12 : ¬Tropic.Cmp q6 q7 q4 q8) => have q19 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q15 q12) (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 q18) :); (Tropic.Lin.finish _ _ _ _ true _
     (@Tropic.spot_intro q6 _ 1 q4 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q17 _ q19) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q11 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q11 :);
     have q23 := (Tropic.Op.orElim _ _ (@And.right _ _ (@estimates K _ _ qi3 _ _)) q22 :); have q28 := (Tropic.Mag.weak _ _ _ q7 _ _ q27 _ _ q15 q23 q26 (Tropic.Mag.rootMark q6 q7) :); have q30 := (@Iff.mp _ (¬Tropic.Cmp q6 q7
     (Tropic.Step.one q6) q4) (@Iff.refl _) q3 :); have q33 := (fun (q5 : Tropic.Cmp q6 q7 q8 q4) => have q29 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q6 _ q7 q7 q8 _ q15 q4 _ q14 q5 q22 (Tropic.Mag.rootMark q6 q7)) :);
     have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q27 q30 q11 _ q29 q31 :); (Tropic.Mag.finish _ _ q32 :) :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ false q8 true _ _ q13 q18) :); have q35 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q8 _ q16) _ q34 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q35 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q22 :) :); have q58 := (fun (q39 : ¬Tropic.Cmp q6 q7
     (Tropic.Step.one q6) q4) => have q43 := (fun (q41 : Tropic.Good q6 false false q4) => q1 (@Tropic.Op.iffPos _ _ (@Iff.mpr _ _ (@Iff.refl _) q39) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 _ _) q41)) :); have q48 := (fun
     (q44 : ¬Tropic.Cmp q6 q7 q4 q8) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q15 q44) (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 q18) :); (Tropic.Lin.finish _ _ _ _ true _ q14 _ (Tropic.Lin.plus _ _ _ _ _ q17 _ q45) 0 q46 q43 :) :); have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q43 :);
     have q50 := (Tropic.Op.orElim _ _ (@And.right _ _ (@estimates K _ _ qi3 _ _)) q49 :); have q51 := (Tropic.Mag.weak _ _ _ q7 _ _ q27 _ _ q15 q50 q26 (Tropic.Mag.rootMark q6 q7) :); have q54 := (fun (q40 : Tropic.Cmp q6 q7 q8 q4) =>
     have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.weak q6 _ q7 q7 q8 _ q15 q4 _ q14 q40 q49 (Tropic.Mag.rootMark q6 q7)) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q27 (@Iff.mp _ _ (@Iff.refl _) (@Iff.mpr _ _
     (@Iff.refl _) q39)) q43 _ q52 q31 :); (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q54) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ false q8 true _ _ q13 q18) :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q16) _ q55 :); (Tropic.Lin.finish _ _ _ _ true _ q15 _ q56 0
     (@Tropic.checked q6 _ _ 7 rfl rfl) q49 :) :); have q60 := (fun (q38 : Eq.{u_1 + 1} (α := K) (@up _ qi1 qi2 qi3 _ a) (@up _ qi1 qi2 qi3 _ b)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q26 (@Iff.mp _ _
     (@Tropic.Op.eqSub q6 _ _) q38) :); have q61 := (Tropic.Op.iffNeg (AlmostEq (OfNat.ofNat (nat_lit 2)) (@up _ qi1 qi2 qi3 _ a) (@up _ qi1 qi2 qi3 _ b)) _ q37 q60 :); (q1 q61 :)
   exact Classical.byContradiction q62)

end EmbedStd

namespace St
variable (g : Scale)

lemma cast_zero : g.ofReal (0) = 0 :=
  EmbedStd.zero (K:=g.R)
lemma cast_one : g.ofReal (1) = 1 :=
  EmbedStd.one (K:=g.R)
lemma cast_ofNat (n : ℕ) [n.AtLeastTwo] : g.ofReal (ofNat(n)) = ofNat(n) :=
  EmbedStd.ofNat (K:=g.R) n
lemma cast_natCast (n : ℕ) : g.ofReal (↑n) = ↑n :=
  EmbedStd.natCast (K:=g.R) n
lemma cast_intCast (n : ℤ) : g.ofReal (↑n) = ↑n :=
  EmbedStd.intCast (K:=g.R) n
lemma cast_ratCast (n : ℚ) : g.ofReal (↑n) = ↑n :=
  EmbedStd.ratCast (K:=g.R) n
lemma cast_neg (a : ℝ) : g.ofReal (-a) = -(g.ofReal a) :=
  EmbedStd.neg (K:=g.R) a
lemma cast_inv (a : ℝ) : g.ofReal (a⁻¹) = (g.ofReal a)⁻¹ :=
  EmbedStd.inv (K:=g.R) a
lemma cast_abs (a : ℝ) : g.ofReal (|a|) = |(g.ofReal a)| :=
  EmbedStd.abs (K:=g.R) a
lemma cast_add (a b : ℝ) : g.ofReal (a+b) = (g.ofReal a)+(g.ofReal b) :=
  EmbedStd.add (K:=g.R) a b
lemma cast_mul (a b : ℝ) : g.ofReal (a*b) = (g.ofReal a)*(g.ofReal b) :=
  EmbedStd.mul (K:=g.R) a b
lemma cast_sub (a b : ℝ) : g.ofReal (a-b) = (g.ofReal a)-(g.ofReal b) :=
  EmbedStd.sub (K:=g.R) a b
lemma cast_div (a b : ℝ) : g.ofReal (a/b) = (g.ofReal a)/(g.ofReal b) :=
  EmbedStd.div (K:=g.R) a b
lemma cast_pow (a : ℝ) (n : ℕ) : g.ofReal (a^n) = (g.ofReal a)^n :=
  EmbedStd.pow (K:=g.R) a n
lemma cast_min (a b : ℝ) : g.ofReal (min a b) = min (g.ofReal a) (g.ofReal b) :=
  EmbedStd.min (K:=g.R) a b
lemma cast_max (a b : ℝ) : g.ofReal (max a b) = max (g.ofReal a) (g.ofReal b) :=
  EmbedStd.max (K:=g.R) a b

lemma cast_mono : StrictMono g.ofReal := EmbedStd.mono (K:=g.R)
lemma cast_inj (a b) : g.ofReal a = g.ofReal b ↔ a = b := EmbedStd.eq (K:=g.R) ..
lemma cast_le (a b) : g.ofReal a ≤ g.ofReal b ↔ a ≤ b := EmbedStd.le (K:=g.R) ..
lemma cast_lt (a b) : g.ofReal a < g.ofReal b ↔ a < b := EmbedStd.lt (K:=g.R) ..

theorem estimates (a : ℝ) :
    (g.ofReal a ≼ 1) ∧ (g.ofReal a = 0 ∨ 1 ≼ g.ofReal a) :=
  EmbedStd.estimates (K:=g.R) a

end St

open EmbedStd (up)
variable {x y : K} {a b : ℝ}

/-- Finite with specified standard part. -/
def HasSt (x : K) (a : ℝ) : Prop := x =ₐ[2] up a

lemma HasSt.bdd (h : HasSt x a) : x ≼ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 qi2 qi3 qi4
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
                                               let q4 := Tropic.Step.two q3
                                               have q5 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Tropic.Step.one q3) (x - up a)) (@Iff.refl _) h
                                               have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - up a) fun h => up a) }) 2
                                                 (x - up a) 7 rfl rfl
                                               have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - up a) fun h => up a) }) 3
                                                 (up a) 7 rfl rfl
                                               have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - up a) fun h =>
                                                 up a) }) 1 x 7 rfl rfl
                                               have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q3 x (up a))
                                               have q11 := Tropic.Lin.ofZero _ _ false x _ (Tropic.Lin.rzNeg _ _ _ q10)
                                               have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - up a) fun h => up a) }) 0
                                                 (Tropic.Step.one q3) 7 rfl rfl
                                               have q23 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - up a) fun h => up a) })
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                               have q25 := fun (q1 : ¬Grow 2 x 1) => have q15 := (fun (q12 : Tropic.Cmp q3 q4 x (up a)) => have q13 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ q4 q4 _ _ q8 _ _
                                                 (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) (@And.left _ _ (@EmbedStd.estimates K _ _ qi3 _ a)) (@Tropic.Step.cmp_link q3 q4 x _ q12 (@Tropic.Step.cmp_z q3 q4 x _ q1))
                                                 (@Tropic.Mag.rootMark q3 q4)) _ (@Tropic.Mag.weak q3 _ q4 q4 x _ q9 _ _ q8 q12 (@Tropic.Step.cmp_z q3 q4 x _ q1) (@Tropic.Mag.rootMark q3 q4)) :);
                                                 have q14 := (Tropic.Mag.forceOut _ _ _ q4 _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ _ q9 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q13 (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                                                 (Tropic.Mag.finish _ _ q14 :) :); have q17 := (Tropic.Step.cmp_z q3 q4 x (Tropic.Step.one q3) q1 :); have q19 := (fun (q6 : ¬Tropic.Cmp q3 q4 x (x - up a)) =>
                                                 have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q15) (Tropic.Pack.spot (Nat.pow 7 2))
                                                 (Tropic.Lin.ofSmall _ _ false _ false _ _ q7 q6) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q3 _ 1 x 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q16) 0
                                                 (@Tropic.checked q3 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q17 :); have q22 := (Tropic.Mag.plus _ _ _ _
                                                 (Tropic.Mag.strong _ _ q4 _ _ _ q7 _ _ q21 q5 q20) _ (@Tropic.Mag.weak q3 _ q4 q4 x _ q9 _ _ q7 (Classical.byContradiction q19) q17 (@Tropic.Mag.rootMark q3 q4)) :);
                                                 have q24 := (Tropic.Mag.forceOut _ _ _ q4 _ _ q21 _ _ q9 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                               exact Classical.byContradiction q25)

lemma bdd_by_real (h : x ≼ 1) : ∃ a, |x| ≤ up a := by
  obtain ⟨n,h⟩ := h
  exact ⟨2^n, by rw [EmbedStd.pow, EmbedStd.ofNat]; simpa using h⟩

lemma tiny_of_le_real (h : ∀ a : ℝ, 0 < a → |x| ≤ up a) : x ≺ 1 := by
  rintro ⟨n,hn⟩
  have t := h (1/2 / 2^n) (by positivity)
  rw [EmbedStd.div, EmbedStd.div, EmbedStd.one, EmbedStd.pow, EmbedStd.ofNat] at t
  have z := (le_div_iff₀' (by positivity : (0:K)<2^n)).mp t
  have r : (1:K) ≤ 2^n * |x| := by simpa using hn
  exact (by norm_num : ¬(1:K) ≤ 1/2) (r.trans z)

def sts (x : K) : ℝ := sSup {a | up a ≤ x}

lemma has_sts (h : x ≼ 1) : HasSt x (sts x) := by
  let S : Set ℝ := {a | up a ≤ x}
  obtain ⟨a,ha⟩ := bdd_by_real h
  have se : S.Nonempty := by
    refine ⟨-a, ?_⟩
    change up (-a) ≤ _
    rw [EmbedStd.neg]
    exact (abs_le.mp ha).1
  have sb : BddAbove S := ⟨a, fun b hb => (EmbedStd.le ..).mp
    (le_trans (by exact hb) (abs_le.mp ha).2)⟩
  apply tiny_of_le_real
  intro e he
  have bot : up (sts x - e) ≤ x := by
    obtain ⟨b,bm,bw⟩ := exists_lt_of_lt_csSup se (sub_lt_self (sts x) he)

    exact ((EmbedStd.le ..).mpr bw.le).trans bm
  have top : x ≤ up (sts x + e) := by
    by_contra! q
    exact (lt_add_of_pos_right (sts x) he).not_ge (le_csSup sb q.le)
  rw [EmbedStd.add] at top
  rw [EmbedStd.sub] at bot
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 : K := up (sts x)
   let q3 := x - q2
   let q4 := |q3|
   let q5 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   let q6 := Tropic.Op.neg q5 q3
   let q7 := Tropic.Op.sub q5 q4 (up e)
   let q8 := Tropic.Op.sub q5 (q2 - up e) x
   let q9 := Tropic.Op.sub q5 x (q2 + up e)
   let q10 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q3) (Tropic.fork q5 1 (fun h => q2) fun h => x)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h =>
                                      Tropic.Step.zero q5) (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 q4 q6) fun h => q4))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => up e) fun h => q2 - up e))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q8) fun h => Tropic.Op.sub q5 q4 q3) (Tropic.fork q5 12 (fun h => q2 + up e) fun h => q9))) }
   have q11 := Tropic.spot_intro q5 q10 4 (Tropic.Step.zero q5) 23 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 3 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q10 0 q3 23 rfl rfl) _ _ q11 (Tropic.Op.negRow q5 q3)
   have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q10 5 _ 23 rfl rfl) _ _ (Tropic.spot_intro q5 q10 3 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q10 6 q4 23 rfl rfl) (Tropic.Op.subRow q5 q4 q6)
   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 0 q3 23 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 x 23 rfl rfl) (Tropic.Op.subRow q5 x q2)
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 q7 _ (@Tropic.spot_intro q5 q10 7 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 8 _ 23 rfl rfl) q4 _ (Tropic.spot_intro q5 q10 6 q4 23 rfl rfl)
     (@Tropic.Op.subRow q5 q4 _))) _ (@Tropic.Lin.rzPlus q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 8 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q10 1 q2 23 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 q10 q8 _ (@Tropic.spot_intro q5 q10 10 q8 23 rfl rfl) x _ (Tropic.spot_intro q5 q10 2 x 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 9 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ x)))
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q14) _ q16
   have q18 := Tropic.Step.of_zero _ _ true (@Eq.refl K (Tropic.Step.zero q5))
   have q19 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q11 q18)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 q7 _ (Tropic.spot_intro q5 q10 7 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 8 _ 23 rfl rfl) q4 _ (Tropic.spot_intro q5 q10 6 q4 23 rfl rfl)
     (@Tropic.Op.subRow q5 q4 _))) _ (@Tropic.Lin.rzPlus q5 q10 _ (@Tropic.Lin.radd q5 q10 q2 _ (Tropic.spot_intro q5 q10 1 q2 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 12 _ 23 rfl rfl) rfl) _
     (@Tropic.Lin.radd q5 q10 q9 _ (@Tropic.spot_intro q5 q10 13 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 12 _ 23 rfl rfl) x _ (Tropic.spot_intro q5 q10 2 x 23 rfl rfl) (@Tropic.Op.subRow q5 x _)))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q10 _ (@Tropic.Lin.rzNeg q5 q10 _ q15) _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 11 _ 23 rfl rfl) q3 _ (Tropic.spot_intro q5 q10 0 q3 23 rfl rfl) q4 _
     (Tropic.spot_intro q5 q10 6 q4 23 rfl rfl) (@Tropic.Op.subRow q5 q4 q3))) _ q21
   have q23 := @Iff.mp _ (Tropic.Good q5 true true q9) (Tropic.Op.leSub q5 x (q2 + up e)) top
   have q24 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q10 13 q9 23 rfl rfl) q23
   have q38 := @Iff.mp _ (Tropic.Good q5 true true q8) (Tropic.Op.leSub q5 (q2 - up e) x) bot
   have q39 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q10 10 q8 23 rfl rfl) q38
   have q42 := fun (q1 : ¬q4 ≤ up e) => have q29 := (fun (q28 : Tropic.Good q5 true true q7) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q4 _) q28) :); have q31 := (fun (q20 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q7 (Tropic.Op.sub q5 q4 q3)) =>
     have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q10 11 _ 23 rfl rfl) q20 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q25 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 13))) q24 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q22) _ q26 :); (Tropic.Lin.finish q5 q10 true q7 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q5 q10 7 q7 23 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot
     (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) q27 0 (@Tropic.checked q5 q10 _ 23 rfl rfl) q29 :) :); have q34 := (fun
     (q32 : Tropic.Good q5 false false q7) => have q33 := (@Iff.mpr _ (Tropic.Good q5 true true q7) (Tropic.Op.leSub q5 q4 (up e)) (Tropic.Step.of_zero _ _ true q32) :); (q1 q33 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q31) q34 :); have q36 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q4 q6) true (Tropic.Op.maxComp _ _ _ q35) :); have q37 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q5 q10 5 _ 23 rfl rfl) q36 :);
     have q40 := (Tropic.Lin.plus q5 q10 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q39 :);
     (Tropic.Lin.finish q5 q10 true q7 true (Tropic.Pack.spot (Nat.pow 23 7)) (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
        (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q40) 0 (@Tropic.checked q5 q10 _ 23 rfl rfl) q29 :)
   exact Classical.byContradiction q42)

namespace HasSt

lemma eq (h : HasSt x a) (k : HasSt y b) : a = b ↔ x =ₐ[2] y := by
  rw [← EmbedStd.eq (K:=K), ← EmbedStd.gap]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   let q5 := Tropic.Step.two q4
   let q6 : K := up a - up b
   let q7 := y - up b
   let q8 := Tropic.Step.one q4
   let q9 := x - y
   let q10 := x - up a
   let q11 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q8) (Tropic.fork q4 2 (fun h => q6) fun h => up b)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => up a)
     fun h => q9) (Tropic.fork q4 6 (fun h => y) (Tropic.fork q4 7 (fun h => x) fun h => q10))) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 (up b) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 (up a) 17 rfl rfl) (Tropic.Op.subRow q4 (up a) (up b))
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 y 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 7 x 17 rfl rfl) (Tropic.Op.subRow q4 x y)
   have q14 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 8 q10 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 (up a) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 7 x 17 rfl rfl) (Tropic.Op.subRow q4 x (up a))
   have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q7 _ (@Tropic.spot_intro q4 q11 0 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 (up b) 17 rfl rfl) y _
     (Tropic.spot_intro q4 q11 6 y 17 rfl rfl) (@Tropic.Op.subRow q4 y _)))
   have q17 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
   have q26 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q8 q7) (@Iff.refl _) k
   have q31 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) 17 rfl rfl
   have q46 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) 17 rfl rfl
   have q90 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q92 := fun (q1 : ¬(AlmostEq (OfNat.ofNat (nat_lit 2)) (@up _ qi1 qi2 qi3 _ a) (@up _ qi1 qi2 qi3 _ b) ↔ AlmostEq (OfNat.ofNat (nat_lit 2)) x y)) => have q48 := (fun (q20 : ¬Grow 2 1 q6) => have q25 := (fun
     (q23 : ¬Tropic.Cmp q4 q5 q8 q9) => q1 (@Tropic.Op.iffPos _ _ q20 (@Iff.mpr _ _ (@Iff.refl _) q23)) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q26) :); have q28 := (@Iff.mp _
     (¬Tropic.Cmp q4 q5 q8 q6) (@Iff.refl _) q20 :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) (Classical.byContradiction q25)
     (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q4 q5) :); have q33 := (fun (q22 : Tropic.Cmp q4 q5 q9 q6) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) _ _
     (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) q22 q27 (Tropic.Mag.rootMark q4 q5) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) q28
     (Tropic.Step.cmp_link _ _ _ _ q22 q27) _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) q31 :); (Tropic.Mag.finish _ _ q32 :) :); have q34 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) q33 :);
     have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q9 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q34 :); have q38 := (fun (q36 : Tropic.Cmp q4 q5 q9 q10) =>
     Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q11 q5 q5 q10 _ (Tropic.spot_intro q4 q11 8 q10 17 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (@Tropic.Step.cmp_link q4 q5 q9 q10 q36 q27) _
     (@Tropic.Mag.plus q4 q11 q5 _ q29 _ (@Tropic.Mag.weak q4 q11 q5 q5 q9 _ (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) q10 _ (Tropic.spot_intro q4 q11 8 q10 17 rfl rfl) q36 q27 (Tropic.Mag.rootMark q4 q5)))
     (@Tropic.checked q4 q11 _ 17 rfl rfl)) :); have q39 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q11 8 q10 17 rfl rfl) q38 :); have q43 := (fun (q21 : ¬Tropic.Cmp q4 q5 q9 q7) =>
     have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 0 q7 17 rfl rfl) q21 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q39 (Tropic.Pack.spot
     (Nat.pow 17 0)) q40 :); (Tropic.Lin.finish q4 q11 false q9 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
     (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q41) 0 (@Tropic.checked q4 q11 _ 17 rfl rfl) q27 :) :);
     have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q27 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q7 17 rfl rfl)
     (Classical.byContradiction q43) q27 (Tropic.Mag.rootMark q4 q5) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) q26 q44 _
     (Tropic.Mag.plus _ _ _ _ q29 _ q45) q46 :); (Tropic.Mag.finish _ _ q47 :) :); have q50 := (fun (q19 : ¬¬Grow 2 1 q9) => have q49 := (Tropic.Op.iffNeg (AlmostEq (OfNat.ofNat (nat_lit 2)) (@up _ qi1 qi2 qi3 _ a) (@up _ qi1 qi2 qi3 _ b))
     (AlmostEq 2 x y) q48 q19 :); (q1 q49 :) :); have q51 := (@Iff.mp _ (¬Tropic.Cmp q4 q5 q8 q9) (@Iff.refl _) (Classical.byContradiction q50) :); have q73 := (fun (q52 : ¬Tropic.Cmp q4 q5 q8 q6) => have q57 := (fun
     (q55 : ¬Tropic.Cmp q4 q5 q8 q9) => q1 (@Tropic.Op.iffPos _ _ (@Iff.mpr _ _ (@Iff.refl _) q52) (@Iff.mpr _ _ (@Iff.refl _) q55)) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57)
     (Tropic.Step.cmp_z _ _ _ _ q26) :); have q60 := (fun (q54 : Tropic.Cmp q4 q5 q9 q6) => have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@Iff.mpr _ _ (@Iff.refl _) q52)) (Tropic.Step.cmp_link _ _ _ _ q54 q58) _ (@Tropic.Mag.plus q4 q11 q5 _ (@Tropic.Mag.weak q4 q11 q5 q5 q8 _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) q9 _
     (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q11 q5 q5 q9 _ (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) q6 _
     (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) q54 q58 (Tropic.Mag.rootMark q4 q5))) q31 :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) q60 :);
     have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q9 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q61 :); have q65 := (fun (q63 : Tropic.Cmp q4 q5 q9 q10) =>
     Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q11 q5 q5 q10 _ (Tropic.spot_intro q4 q11 8 q10 17 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (@Tropic.Step.cmp_link q4 q5 q9 q10 q63 q58) _
     (@Tropic.Mag.plus q4 q11 q5 _ (@Tropic.Mag.weak q4 q11 q5 q5 q8 _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) q9 _ (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q26)
     (Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q11 q5 q5 q9 _ (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) q10 _ (Tropic.spot_intro q4 q11 8 q10 17 rfl rfl) q63 q58 (Tropic.Mag.rootMark q4 q5)))
     (@Tropic.checked q4 q11 _ 17 rfl rfl)) :); have q66 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q11 8 q10 17 rfl rfl) q65 :); have q70 := (fun (q53 : ¬Tropic.Cmp q4 q5 q9 q7) =>
     have q67 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 0 q7 17 rfl rfl) q53 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q66 (Tropic.Pack.spot
     (Nat.pow 17 0)) q67 :); (Tropic.Lin.finish q4 q11 false q9 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
     (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q68) 0 (@Tropic.checked q4 q11 _ 17 rfl rfl) q58 :) :);
     have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q58 :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) q26 q71 _
     (@Tropic.Mag.plus q4 q11 q5 _ (@Tropic.Mag.weak q4 q11 q5 q5 q8 _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) q9 _ (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q26)
     (Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q11 q5 q5 q9 _ (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) q7 _ (Tropic.spot_intro q4 q11 0 q7 17 rfl rfl) (Classical.byContradiction q70) q58 (Tropic.Mag.rootMark q4 q5))) q46 :);
     (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q26) :); have q76 := (fun (q18 : Tropic.Cmp q4 q5 q6 q9) =>
     have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) q51 (Tropic.Step.cmp_link _ _ _ _ q18 q74) _ (@Tropic.Mag.plus q4 q11 q5 _
     (@Tropic.Mag.weak q4 q11 q5 q5 q8 _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q4 q5)) _
     (@Tropic.Mag.weak q4 q11 q5 q5 q6 _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) q9 _ (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) q18 q74 (Tropic.Mag.rootMark q4 q5))) (@Tropic.checked q4 q11 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 5 q9 17 rfl rfl) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.spot (Nat.pow 17 5)) q77 :);
     have q81 := (fun (q79 : Tropic.Cmp q4 q5 q6 q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q11 q5 q5 q10 _ (Tropic.spot_intro q4 q11 8 q10 17 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) h) (@Tropic.Step.cmp_link q4 q5 q6 q10 q79 q74) _ (@Tropic.Mag.plus q4 q11 q5 _ (@Tropic.Mag.weak q4 q11 q5 q5 q8 _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl)
     (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q11 q5 q5 q6 _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) q10 _ (Tropic.spot_intro q4 q11 8 q10 17 rfl rfl) q79 q74
     (Tropic.Mag.rootMark q4 q5))) (@Tropic.checked q4 q11 _ 17 rfl rfl)) :); have q82 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q11 8 q10 17 rfl rfl) q81 :); have q86 := (fun (q3 : ¬Tropic.Cmp q4 q5 q6 q7) =>
     have q83 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 0 q7 17 rfl rfl) q3 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q82 (Tropic.Pack.spot
     (Nat.pow 17 0)) q83 :); (Tropic.Lin.finish q4 q11 false q6 false (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q4 _ 2 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
     (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.spot
     (Nat.pow 17 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q84) 0 (@Tropic.checked q4 q11 _ 17 rfl rfl) q74 :) :);
     have q87 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q74 :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl)
     (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q4 q5) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q7 17 rfl rfl)
     (Classical.byContradiction q86) q74 (Tropic.Mag.rootMark q4 q5) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 17 rfl rfl) q26 q87 _
     (Tropic.Mag.plus _ _ _ _ q88 _ q89) q90 :); (Tropic.Mag.finish _ _ q91 :)
   exact Classical.byContradiction q92)

lemma le (h : HasSt x a) (k : HasSt y b) : a ≤ b ↔ x ≤ₐ[2] y := by
  rw [← EmbedStd.le (K:=K)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 : K := up a
   let q3 : K := up b
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   let q7 := Tropic.Op.sub q6 q2 q3
   let q8 := y - q3
   let q9 := Tropic.Step.one q6
   let q10 := max (x - y) 0
   let q11 := Tropic.Op.sub q6 q10 (x - y)
   let q12 := x - q2
   let q13 := Tropic.Step.zero q6
   let q14 := Tropic.Op.sub q6 q10 q13
   let q15 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q9) fun h => q7)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4 (fun h => q2) fun h =>
                                      x - y))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => y) (Tropic.fork q6 7 (fun h => x) fun h => q11)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q10) fun h => q12) (Tropic.fork q6 11 (fun h =>
     q14) fun h => q13))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 2 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 q3 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 q2 25 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 5 (x - y) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 6 y 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 7 x 25 rfl rfl) (Tropic.Op.subRow q6 x y)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 q3 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 6 y 25 rfl rfl) (Tropic.Op.subRow q6 y q3)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q12 _ (@Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) q2 _ (Tropic.spot_intro q6 q15 4 q2 25 rfl rfl) x _ (Tropic.spot_intro q6 q15 7 x 25 rfl rfl)
     (@Tropic.Op.subRow q6 x q2))) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q11 _ (@Tropic.spot_intro q6 q15 8 q11 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 5 (x - y) 25 rfl rfl) q10 _
     (@Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) (@Tropic.Op.subRow q6 q10 _))) _ q20
   have q22 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q21)
   have q27 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzPlus q6 q15 _ (@Tropic.Lin.rzNeg q6 q15 _ q17) _ (@Tropic.Lin.radd q6 q15 q11 _ (@Tropic.spot_intro q6 q15 8 q11 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 5
     (x - y) 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) (@Tropic.Op.subRow q6 q10 _)))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q14 _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q13 _ (@Tropic.spot_intro q6 q15 12 q13 25 rfl rfl) q10 _
     (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) (@Tropic.Op.subRow q6 q10 q13))) _ (@Tropic.Lin.rzPlus q6 q15 _ (@Tropic.Lin.radd q6 q15 q12 _ (@Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) q2 _
     (Tropic.spot_intro q6 q15 4 q2 25 rfl rfl) x _ (Tropic.spot_intro q6 q15 7 x 25 rfl rfl) (@Tropic.Op.subRow q6 x q2)) _ (@Tropic.Lin.rzNeg q6 q15 _ q19))
   have q29 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
   have q30 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q15 12 q13 25 rfl rfl) (Tropic.Step.of_zero _ _ false (@Eq.refl K q13))
   let q36 := Tropic.Step.two q6
   have q37 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q14 _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q13 _ (Tropic.spot_intro q6 q15 12 q13 25 rfl rfl) q10 _
     (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) (@Tropic.Op.subRow q6 q10 q13)))
   have q38 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q6 q15 12 q13 25 rfl rfl) rfl
   have q44 := @Iff.mp _ (¬Tropic.Cmp q6 q36 q9 q8) (@Iff.refl _) k
   have q57 := @Iff.mp _ (¬Tropic.Cmp q6 q36 q9 q12) (@Iff.refl _) h
   have q58 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))) 25 rfl rfl
   have q74 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))) 25 rfl rfl
   have q93 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 9)) 1))) 25 rfl rfl
   have q166 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q6 q15 8 q11 25 rfl rfl) (Tropic.Op.maxX q6 (x - y) q13)
   have q217 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) 25 rfl rfl
   have q219 := fun (q1 : ¬(q2 ≤ q3 ↔ AlmostLE (OfNat.ofNat (nat_lit 2)) x y)) => have q76 := (fun (q25 : q2 ≤ q3) => have q31 := (@Iff.mp _ (Tropic.Good q6 true true q7) (Tropic.Op.leSub q6 q2 q3) q25 :);
     have q32 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q15 2 q7 25 rfl rfl) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 12)) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) q32 :);
     have q43 := (fun (q41 : ¬Tropic.Cmp q6 q36 q9 q10) => have q42 := (Tropic.Op.iffPos _ (AlmostLE 2 x y) q25 (@Iff.mpr _ _ (@Iff.refl _) q41) :); (q1 q42 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43)
     (Tropic.Step.cmp_z _ _ _ _ q44) :); have q47 := (fun (q35 : ¬Tropic.Cmp q6 q36 q10 q14) => have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q35 :); have q40 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 25 12)) q38 (Tropic.Pack.spot (Nat.pow 25 11)) q39 :); (Tropic.Lin.finish q6 q15 false q10 false (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12))
     (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q6 q15 _ 25 rfl rfl) q45 :) :); have q49 := (fun (q34 : ¬Tropic.Good q6 false false q11) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q47) q45 (Tropic.Op.maxComp _ _ q13 q34) :); have q50 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
     (Tropic.spot_intro q6 q15 8 q11 25 rfl rfl) q50 :); have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) _ _
     (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rootMark q6 q36) :); have q60 := (fun (q52 : Tropic.Promo q6 true q14 q12) =>
     have q54 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q52) q53 :); have q56 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.plus q6 q15 q36 _ (@Tropic.Mag.weak q6 q15 q36 q36 q10 _
     (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) q14 _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) (Classical.byContradiction q47) q45 (Tropic.Mag.rootMark q6 q36)) _ (@Tropic.Mag.weak q6 q15 q36 q36 q14 _
     (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q12 _ (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q52) q53 (Tropic.Mag.rootMark q6 q36))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q57 q54 _ q56 q58 :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) q60 :); have q69 := (fun (q66 : Tropic.Good q6 true true q14) => have q67 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q6 (x - y) q13) q66 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q47) q45 q67 :) :); have q71 := (fun (q26 : ¬Tropic.Promo q6 false q14 q8) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) q26 :);
     have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q61 (Tropic.Pack.spot (Nat.pow 25 0)) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 8))) q51 _ q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q29 _ q33) _ q64 :); (Tropic.Lin.finish q6 q15 true q14 true (Tropic.Pack.spot (Nat.pow 25 11))
     (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
     (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 6)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.spot (Nat.pow 25 0))))) q65 0 (@Tropic.checked q6 q15 _ 25 rfl rfl) q69 :) :); have q72 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q71) :); have q73 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.plus q6 q15 q36 _ (@Tropic.Mag.weak q6 q15 q36 q36 q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) q14 _
     (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) (Classical.byContradiction q47) q45 (Tropic.Mag.rootMark q6 q36)) _ (@Tropic.Mag.weak q6 q15 q36 q36 q14 _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q8 _
     (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) q72 q53 (Tropic.Mag.rootMark q6 q36))) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q44
     (Tropic.Step.cmp_link _ q36 _ _ q72 q53) _ q73 q74 :); (Tropic.Mag.finish _ _ q75 :) :); have q77 := (fun (q24 : ¬¬Grow 2 1 q10) => q1 (Tropic.Op.iffNeg _ (AlmostLE 2 x y) q76 q24) :); have q78 := (@Iff.mp _ (¬Tropic.Cmp q6 q36 q9 q10)
     (@Iff.refl _) (Classical.byContradiction q77) :); have q118 := (fun (q79 : Tropic.Good q6 false false q7) => have q81 := (@Iff.mpr _ (Tropic.Good q6 true true q7) (Tropic.Op.leSub q6 q2 q3) (Tropic.Step.of_zero _ _ true q79) :);
     have q82 := (@Iff.mp _ (Tropic.Good q6 true true q7) (Tropic.Op.leSub q6 q2 q3) q81 :); have q83 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q15 2 q7 25 rfl rfl) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 25 12)) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) q83 :); have q89 := (fun (q87 : ¬Tropic.Cmp q6 q36 q9 q10) => have q88 := (Tropic.Op.iffPos _ (AlmostLE 2 x y) q81 (@Iff.mpr _ _
     (@Iff.refl _) q87) :); (q1 q88 :) :); have q90 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) (Tropic.Step.cmp_z _ _ _ _ q44) :); have q95 := (fun (q86 : ¬Tropic.Cmp q6 q36 q10 q14) =>
     have q91 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q86 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 12)) q38 (Tropic.Pack.spot (Nat.pow 25 11)) q91 :);
     (Tropic.Lin.finish q6 q15 false q10 false (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
     (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q92) 0 q93 q90 :) :);
     have q97 := (fun (q85 : ¬Tropic.Good q6 false false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q95) q90 (Tropic.Op.maxComp _ _ q13 q85) :); have q98 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q97) :); have q99 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q15 8 q11 25 rfl rfl) q98 :); have q101 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q95) q90 :); have q104 := (fun
     (q100 : Tropic.Promo q6 true q14 q12) => have q102 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q100) q101 :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) _ _
     (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q57 q102 _ (@Tropic.Mag.plus q6 q15 q36 _ (@Tropic.Mag.weak q6 q15 q36 q36 q9 _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl)
     (Classical.byContradiction q89) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rootMark q6 q36)) _ (@Tropic.Mag.plus q6 q15 q36 _ (@Tropic.Mag.weak q6 q15 q36 q36 q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) q14 _
     (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) (Classical.byContradiction q95) q90 (Tropic.Mag.rootMark q6 q36)) _ (@Tropic.Mag.weak q6 q15 q36 q36 q14 _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q12 _
     (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q100) q101 (Tropic.Mag.rootMark q6 q36)))) q58 :); (Tropic.Mag.finish _ _ q103 :) :); have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) q104 :); have q113 := (fun (q110 : Tropic.Good q6 true true q14) => have q111 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q6 (x - y) q13) q110 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q95) q90 q111 :) :); have q115 := (fun (q80 : ¬Tropic.Promo q6 false q14 q8) => have q106 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) q80 :);
     have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q105 (Tropic.Pack.spot (Nat.pow 25 0)) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 8))) q99 _ q107 :); have q109 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q29 _ q84) _ q108 :); (Tropic.Lin.finish q6 q15 true q14 true (Tropic.Pack.spot (Nat.pow 25 11))
     (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
     (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 6)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.spot (Nat.pow 25 0))))) q109 0 (@Tropic.checked q6 q15 _ 25 rfl rfl) q113 :) :); have q116 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q115) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q44 (Tropic.Step.cmp_link _ q36 _ _ q116 q101) _
     (@Tropic.Mag.plus q6 q15 q36 _ (@Tropic.Mag.weak q6 q15 q36 q36 q9 _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) (Classical.byContradiction q89) (Tropic.Step.cmp_z _ _ _ _ q44)
     (Tropic.Mag.rootMark q6 q36)) _ (@Tropic.Mag.plus q6 q15 q36 _ (@Tropic.Mag.weak q6 q15 q36 q36 q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) q14 _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) (Classical.byContradiction q95) q90
     (Tropic.Mag.rootMark q6 q36)) _ (@Tropic.Mag.weak q6 q15 q36 q36 q14 _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q8 _ (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) q116 q101 (Tropic.Mag.rootMark q6 q36)))) q74 :);
     (Tropic.Mag.finish _ _ q117 :) :); have q159 := (fun (q120 : ¬Tropic.Cmp q6 q36 q9 q7) => have q122 := (@Iff.mp _ (Tropic.Good q6 false false q7) (Tropic.Op.eqSub q6 q2 q3) (@Iff.mp _ _ (@EmbedStd.gap K _ _ qi3 _ a b) (@Iff.mpr _ _
     (@Iff.refl _) q120)) :); have q123 := (@Iff.mpr _ (Tropic.Good q6 true true q7) (Tropic.Op.leSub q6 q2 q3) (Tropic.Step.of_zero _ _ true q122) :); have q124 := (@Iff.mp _ (Tropic.Good q6 true true q7)
     (Tropic.Op.leSub q6 q2 q3) q123 :); have q125 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q15 2 q7 25 rfl rfl) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 12)) q30 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 2))) q125 :); have q131 := (fun (q129 : ¬Tropic.Cmp q6 q36 q9 q10) => have q130 := (Tropic.Op.iffPos _ (AlmostLE 2 x y) q123 (@Iff.mpr _ _ (@Iff.refl _) q129) :); (q1 q130 :) :);
     have q132 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q131) (Tropic.Step.cmp_z _ _ _ _ q44) :); have q136 := (fun (q128 : ¬Tropic.Cmp q6 q36 q10 q14) => have q133 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q128 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 12)) q38 (Tropic.Pack.spot (Nat.pow 25 11)) q133 :); (Tropic.Lin.finish q6 q15 false q10 false (Tropic.Pack.spot
     (Nat.pow 25 9)) (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q134) 0 q93 q132 :) :); have q138 := (fun
     (q127 : ¬Tropic.Good q6 false false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q136) q132 (Tropic.Op.maxComp _ _ q13 q127) :); have q139 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q138) :);
     have q140 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q15 8 q11 25 rfl rfl) q139 :); have q142 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q136) q132 :); have q145 := (fun
     (q141 : Tropic.Promo q6 true q14 q12) => have q143 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q141) q142 :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) _ _
     (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q57 q143 _ (@Tropic.Mag.plus q6 q15 q36 _ (@Tropic.Mag.weak q6 q15 q36 q36 q9 _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl)
     (Classical.byContradiction q131) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rootMark q6 q36)) _ (@Tropic.Mag.plus q6 q15 q36 _ (@Tropic.Mag.weak q6 q15 q36 q36 q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) q14 _
     (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) (Classical.byContradiction q136) q132 (Tropic.Mag.rootMark q6 q36)) _ (@Tropic.Mag.weak q6 q15 q36 q36 q14 _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q12 _
     (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q141) q142 (Tropic.Mag.rootMark q6 q36)))) q58 :); (Tropic.Mag.finish _ _ q144 :) :); have q146 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) q145 :); have q154 := (fun (q151 : Tropic.Good q6 true true q14) => have q152 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q6 (x - y) q13) q151 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q136) q132 q152 :) :); have q156 := (fun (q121 : ¬Tropic.Promo q6 false q14 q8) => have q147 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) q121 :);
     have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q146 (Tropic.Pack.spot (Nat.pow 25 0)) q147 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 8))) q140 _ q148 :); have q150 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q29 _ q126) _ q149 :); (Tropic.Lin.finish q6 q15 true q14 true (Tropic.Pack.spot (Nat.pow 25 11))
     (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
     (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 6)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.spot (Nat.pow 25 0))))) q150 0 (@Tropic.checked q6 q15 _ 25 rfl rfl) q154 :) :); have q157 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q156) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q44 (Tropic.Step.cmp_link _ q36 _ _ q157 q142) _
     (@Tropic.Mag.plus q6 q15 q36 _ (@Tropic.Mag.weak q6 q15 q36 q36 q9 _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) (Classical.byContradiction q131) (Tropic.Step.cmp_z _ _ _ _ q44)
     (Tropic.Mag.rootMark q6 q36)) _ (@Tropic.Mag.plus q6 q15 q36 _ (@Tropic.Mag.weak q6 q15 q36 q36 q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) q14 _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) (Classical.byContradiction q136) q132
     (Tropic.Mag.rootMark q6 q36)) _ (@Tropic.Mag.weak q6 q15 q36 q36 q14 _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q8 _ (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) q157 q142 (Tropic.Mag.rootMark q6 q36)))) q74 :);
     (Tropic.Mag.finish _ _ q158 :) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q7 25 rfl rfl) (Classical.byContradiction q159) (Tropic.Step.cmp_z _ _ _ _ q44)
     (Tropic.Mag.rootMark q6 q36) :); have q163 := (fun (q23 : Tropic.Promo q6 true q7 q10) => have q119 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) q118 :); have q161 := (Tropic.Mag.weak _ _ _ q36 _ _
     (Tropic.spot_intro q6 q15 2 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) q118 (Tropic.Mag.rootMark q6 q36) :); have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q78 q119 _ (Tropic.Mag.plus _ _ _ _ q160 _ q161) (@Tropic.checked q6 q15 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q162 :) :);
     have q164 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) q163 :); have q165 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q164 :); have q170 := (fun
     (q167 : Tropic.Promo q6 false q7 q12) => have q168 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q167) q118 :); have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) _ _
     (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q57 q168 _ (@Tropic.Mag.plus q6 q15 q36 _ q160 _ (@Tropic.Mag.weak q6 q15 q36 q36 q7 _ (Tropic.spot_intro q6 q15 2 q7 25 rfl rfl) q12 _ (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q167) q118 (Tropic.Mag.rootMark q6 q36))) (@Tropic.checked q6 q15 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q169 :) :); have q171 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) q170 :); have q212 := (fun (q175 : Tropic.Good q6 true true q7) => have q177 := (@Iff.mp _ (Tropic.Good q6 true true q7) (Tropic.Op.leSub q6 q2 q3) (@Iff.mpr _ _
     (Tropic.Op.leSub q6 q2 q3) q175) :); have q178 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q15 2 q7 25 rfl rfl) q177 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 12)) q30 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 2))) q178 :); have q184 := (fun (q182 : ¬Tropic.Cmp q6 q36 q9 q10) => have q183 := (Tropic.Op.iffPos _ (AlmostLE 2 x y) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q2 q3) q175) (@Iff.mpr _ _ (@Iff.refl _) q182) :);
     (q1 q183 :) :); have q185 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q184) (Tropic.Step.cmp_z _ _ _ _ q44) :); have q189 := (fun (q181 : ¬Tropic.Cmp q6 q36 q10 q14) =>
     have q186 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q181 :); have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 12)) q38 (Tropic.Pack.spot (Nat.pow 25 11)) q186 :);
     (Tropic.Lin.finish q6 q15 false q10 false (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
     (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 11))))
     (Tropic.Lin.plus _ _ _ _ _ q37 _ q187) 0 q93 q185 :) :); have q191 := (fun (q180 : ¬Tropic.Good q6 false false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q189) q185 (Tropic.Op.maxComp _ _ q13 q180) :);
     have q192 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q191) :); have q193 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q15 8 q11 25 rfl rfl) q192 :); have q195 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q189) q185 :); have q198 := (fun (q194 : Tropic.Promo q6 true q14 q12) => have q196 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q194) q195 :);
     have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q57 q196 _ (@Tropic.Mag.plus q6 q15 q36 _ (@Tropic.Mag.weak q6 q15 q36 q36 q9 _
     (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) (Classical.byContradiction q184) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rootMark q6 q36)) _ (@Tropic.Mag.plus q6 q15 q36 _
     (@Tropic.Mag.weak q6 q15 q36 q36 q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) q14 _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) (Classical.byContradiction q189) q185 (Tropic.Mag.rootMark q6 q36)) _
     (@Tropic.Mag.weak q6 q15 q36 q36 q14 _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q12 _ (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q194) q195 (Tropic.Mag.rootMark q6 q36)))) q58 :);
     (Tropic.Mag.finish _ _ q197 :) :); have q199 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 10 q12 25 rfl rfl) q198 :); have q207 := (fun (q204 : Tropic.Good q6 true true q14) =>
     have q205 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q6 (x - y) q13) q204 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q189) q185 q205 :) :); have q209 := (fun (q176 : ¬Tropic.Promo q6 false q14 q8) =>
     have q200 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) q176 :); have q201 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q199 (Tropic.Pack.spot
     (Nat.pow 25 0)) q200 :); have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q193 _ q201 :); have q203 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q29 _ q179) _ q202 :);
     (Tropic.Lin.finish q6 q15 true q14 true (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5))
     (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.spot (Nat.pow 25 0))))) q203 0 (@Tropic.checked q6 q15 _ 25 rfl rfl) q207 :) :);
     have q210 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q209) :); have q211 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q44
     (Tropic.Step.cmp_link _ q36 _ _ q210 q195) _ (@Tropic.Mag.plus q6 q15 q36 _ (@Tropic.Mag.weak q6 q15 q36 q36 q9 _ (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl)
     (Classical.byContradiction q184) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rootMark q6 q36)) _ (@Tropic.Mag.plus q6 q15 q36 _ (@Tropic.Mag.weak q6 q15 q36 q36 q10 _ (Tropic.spot_intro q6 q15 9 q10 25 rfl rfl) q14 _
     (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) (Classical.byContradiction q189) q185 (Tropic.Mag.rootMark q6 q36)) _ (@Tropic.Mag.weak q6 q15 q36 q36 q14 _ (Tropic.spot_intro q6 q15 11 q14 25 rfl rfl) q8 _
     (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) q210 q195 (Tropic.Mag.rootMark q6 q36)))) q74 :); (Tropic.Mag.finish _ _ q211 :) :); have q214 := (fun (q5 : ¬Tropic.Promo q6 true q7 q8) => have q172 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) q5 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 10)) q171 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q172 :); have q174 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 25 8)) q166 _ q173 :); (Tropic.Lin.finish q6 q15 true q7 true (Tropic.Pack.spot (Nat.pow 25 2)) (@Tropic.spot_intro q6 _ 2 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
     (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))))))
     (Tropic.Lin.plus _ _ _ _ _ q165 _ q174) 0 (@Tropic.checked q6 q15 _ 25 rfl rfl) q212 :) :); have q215 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q214) :); have q216 := (Tropic.Mag.weak _ _ _ q36 _ _
     (Tropic.spot_intro q6 q15 2 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) q215 q118 (Tropic.Mag.rootMark q6 q36) :); have q218 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 25 rfl rfl) _ _
     (Tropic.spot_intro q6 q15 1 q9 25 rfl rfl) q44 (Tropic.Step.cmp_link _ q36 _ _ q215 q118) _ (Tropic.Mag.plus _ _ _ _ q160 _ q216) q217 :); (Tropic.Mag.finish _ _ q218 :)
   exact Classical.byContradiction q219)

lemma lt (h : HasSt x a) (k : HasSt y b) : a < b ↔ ¬ y ≤ₐ[2] x := by
  rw [← k.le h, not_le]

lemma unique (h : HasSt x a) (k : HasSt x b) : a = b := (h.eq k).mpr (.refl _)
lemma sts_eq (h : HasSt x a) : sts x = a := (has_sts h.bdd).unique h

lemma of_up (a : ℝ) : HasSt (up a : K) a := AlmostEq.refl _
lemma ofReal (g : Scale) (a : ℝ) : HasSt (g.ofReal a) a := of_up (K:=g.R) _
lemma of_std (a : ℝ) : HasSt (std a) a := of_up (K:=ℝˢ) _
lemma of_approx (h : HasSt x a) (k : y =ₐ[2] x) : HasSt y a := k.trans h

lemma zero : HasSt (0 : K) (0) := by
  rw [HasSt, EmbedStd.zero]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
   have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q3 }) 0 (0 - 0) 5 rfl rfl
   have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q3 }) 1 (Tropic.Step.zero q3) 5 rfl rfl
   have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
   have q12 := fun (q10 : Tropic.Good q3 false false (Tropic.Step.one q3)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
   have q15 := fun (q1 : @Not (@AlmostEq K _ _ 2 0 0)) => have q9 := (fun (q8 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) (Tropic.Step.one q3) (0 - 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :); have q13 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q9) q12 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ (Tropic.Lin.ofZero _ _ false (0 - 0) _ q7) 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q13 :)
   exact Classical.byContradiction q15)
lemma one : HasSt (1 : K) (1) := by
  rw [HasSt, EmbedStd.one]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   have q4 := Tropic.Op.subRow q3 (Tropic.Step.one q3) (Tropic.Step.one q3)
   have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 1 - 1) fun h => Tropic.Step.one q3 }) 0 (1 - 1) 5 rfl rfl
   have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 1 - 1) fun h => Tropic.Step.one q3 }) 1 (Tropic.Step.one q3) 5 rfl rfl
   have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
   have q12 := fun (q10 : Tropic.Good q3 false false (Tropic.Step.one q3)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
   have q15 := fun (q1 : @Not (@AlmostEq K _ _ 2 1 1)) => have q9 := (fun (q8 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) (Tropic.Step.one q3) (1 - 1)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :); have q13 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q9) q12 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ (Tropic.Lin.ofZero _ _ false (1 - 1) _ q7) 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q13 :)
   exact Classical.byContradiction q15)
lemma ofNat (n : ℕ) [n.AtLeastTwo] : HasSt (ofNat(n) : K) (ofNat(n)) := by
  rw [HasSt, EmbedStd.ofNat]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 _ qi4
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   have q4 := Tropic.Op.subRow q3 (OfNat.ofNat n) (OfNat.ofNat n)
   have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => OfNat.ofNat n - OfNat.ofNat n) fun h => OfNat.ofNat n }) 0 (OfNat.ofNat n - OfNat.ofNat n) 5 rfl rfl
   have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => OfNat.ofNat n - OfNat.ofNat n) fun h => OfNat.ofNat n }) 1 (OfNat.ofNat n) 5 rfl rfl
   have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
   have q8 := Tropic.Lin.ofZero _ _ false (OfNat.ofNat n - OfNat.ofNat n) _ q7
   have q13 := fun (q11 : Tropic.Good q3 false false (Tropic.Step.one q3)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
   have q16 := fun (q1 : @Not (@AlmostEq K _ _ 2 (OfNat.ofNat n) (OfNat.ofNat n))) => have q10 := (fun (q9 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) (Tropic.Step.one q3) (OfNat.ofNat n - OfNat.ofNat n)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
     have q14 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q10) q13 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q14 :)
   exact Classical.byContradiction q16)
lemma natCast (n : ℕ) : HasSt (↑n : K) (↑n) := by
  rw [HasSt, EmbedStd.natCast]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   have q4 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Nat.cast n - Nat.cast n) fun h => Nat.cast n }) 0 (Nat.cast n - Nat.cast n) 5 rfl rfl
   have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Nat.cast n - Nat.cast n) fun h => Nat.cast n }) 1 (Nat.cast n) 5 rfl rfl
   have q6 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q5 (Tropic.Op.subRow q3 (Nat.cast n) (Nat.cast n))
   have q7 := Tropic.Lin.ofZero _ _ false (Nat.cast n - Nat.cast n) _ (Tropic.Lin.rzNeg _ _ _ q6)
   have q12 := fun (q10 : Tropic.Good q3 false false (Tropic.Step.one q3)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
   have q15 := fun (q1 : @Not (@AlmostEq K _ _ 2 (Nat.cast n) (Nat.cast n))) => have q9 := (fun (q8 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) (Tropic.Step.one q3) (Nat.cast n - Nat.cast n)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :);
     have q13 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q9) q12 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q7 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q13 :)
   exact Classical.byContradiction q15)
lemma intCast (n : ℤ) : HasSt (↑n : K) (↑n) := by
  rw [HasSt, EmbedStd.intCast]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   have q4 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Int.cast n - Int.cast n) fun h => Int.cast n }) 0 (Int.cast n - Int.cast n) 5 rfl rfl
   have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Int.cast n - Int.cast n) fun h => Int.cast n }) 1 (Int.cast n) 5 rfl rfl
   have q6 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q5 (Tropic.Op.subRow q3 (Int.cast n) (Int.cast n))
   have q7 := Tropic.Lin.ofZero _ _ false (Int.cast n - Int.cast n) _ (Tropic.Lin.rzNeg _ _ _ q6)
   have q12 := fun (q10 : Tropic.Good q3 false false (Tropic.Step.one q3)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
   have q15 := fun (q1 : @Not (@AlmostEq K _ _ 2 (Int.cast n) (Int.cast n))) => have q9 := (fun (q8 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) (Tropic.Step.one q3) (Int.cast n - Int.cast n)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :);
     have q13 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q9) q12 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q7 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q13 :)
   exact Classical.byContradiction q15)
lemma ratCast (n : ℚ) : HasSt (↑n : K) (↑n) := by
  rw [HasSt, EmbedStd.ratCast]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   have q4 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Rat.cast n - Rat.cast n) fun h => Rat.cast n }) 0 (Rat.cast n - Rat.cast n) 5 rfl rfl
   have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Rat.cast n - Rat.cast n) fun h => Rat.cast n }) 1 (Rat.cast n) 5 rfl rfl
   have q6 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q5 (Tropic.Op.subRow q3 (Rat.cast n) (Rat.cast n))
   have q7 := Tropic.Lin.ofZero _ _ false (Rat.cast n - Rat.cast n) _ (Tropic.Lin.rzNeg _ _ _ q6)
   have q12 := fun (q10 : Tropic.Good q3 false false (Tropic.Step.one q3)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
   have q15 := fun (q1 : @Not (@AlmostEq K _ _ 2 (Rat.cast n) (Rat.cast n))) => have q9 := (fun (q8 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) (Tropic.Step.one q3) (Rat.cast n - Rat.cast n)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :);
     have q13 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q9) q12 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q7 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q13 :)
   exact Classical.byContradiction q15)
lemma neg (h : HasSt x a) : HasSt (-x) (-a) := by
  rw [HasSt, EmbedStd.neg]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   let q5 := Tropic.Step.two q4
   let q6 := -x - -up a
   let q7 := x - up a
   let q8 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) fun h => -x)) (Tropic.fork q4 5 (Tropic.fork q4 4
     (fun h => x) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h => -up a) fun h => up a)) }
   have q9 := Tropic.spot_intro q4 q8 5 (Tropic.Step.zero q4) 15 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 3 (-x) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q8 4 x 15 rfl rfl) _ _ q9 (Tropic.Op.negRow q4 x)
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 6 (-up a) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q8 7 (up a) 15 rfl rfl) _ _ q9 (Tropic.Op.negRow q4 (up a))
   have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
   have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q6 _ (@Tropic.spot_intro q4 q8 2 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q8 6 (-up a) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 (-x) 15 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q7 _ (@Tropic.spot_intro q4 q8 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q8 7 (up a) 15 rfl rfl) x _ (Tropic.spot_intro q4 q8 4 x 15 rfl rfl)
     (@Tropic.Op.subRow q4 x _)))
   have q14 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
   have q19 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Tropic.Step.one q4) q7) (@Iff.refl _) h
   have q24 := Tropic.spot_intro q4 q8 1 (Tropic.Step.one q4) 15 rfl rfl
   have q27 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
   have q29 := fun (q1 : ¬AlmostEq 2 (-x) (-up a)) => have q18 := (fun (q17 : ¬Tropic.Cmp q4 q5 (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18)
     (Tropic.Step.cmp_z _ _ _ _ q19) :); have q22 := (fun (q3 : ¬Tropic.Cmp q4 q5 q6 q7) => have q15 := (Tropic.Lin.ofSmall q4 q8 false q6 false q7 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q8 0 q7 15 rfl rfl) q3 :);
     have q16 := (Tropic.Lin.plus q4 q8 false q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) q14 (Tropic.Pack.spot (Nat.pow 15 0)) q15 :); (Tropic.Lin.finish q4 q8 false q6 true (Tropic.Pack.spot (Nat.pow 15 2))
     (@Tropic.spot_intro q4 _ 2 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.spot (Nat.pow 15 0))) q16 0 (@Tropic.checked q4 q8 _ 15 rfl rfl) q20 :) :);
     have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q20 :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q4 q8 2 q6 15 rfl rfl) (Classical.byContradiction q18)
     (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.rootMark q4 q5) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q8 2 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q8 0 q7 15 rfl rfl) (Classical.byContradiction q22) q20
     (Tropic.Mag.rootMark q4 q5) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q8 0 q7 15 rfl rfl) _ _ q24 q19 q23 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26) q27 :); (Tropic.Mag.finish _ _ q28 :)
   exact Classical.byContradiction q29)
lemma abs (h : HasSt x a) : HasSt (|x|) (|a|) := by
  rw [HasSt, EmbedStd.abs]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : K := up a
   let q4 := |q3|
   let q6 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   let q7 := Tropic.Op.sub q6 |x| x
   let q8 := x - q3
   let q9 := Tropic.Op.neg q6 x
   let q10 := Tropic.Op.sub q6 |x| q9
   let q11 := Tropic.Op.sub q6 q4 q3
   let q12 := |x| - q4
   let q13 := Tropic.Op.neg q6 q3
   let q14 := Tropic.Op.sub q6 q4 q13
   let q15 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q9)
                                      fun h => x) (Tropic.fork q6 5 (fun h => Tropic.Step.zero q6) fun h => q7))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => |x|) (Tropic.fork q6 8 (fun h => q10) fun h => q11)) (Tropic.fork q6 11
     (Tropic.fork q6 10 (fun h => q4) fun h => q12) (Tropic.fork q6 12 (fun h => q13) fun h => q14))) }
   have q16 := Tropic.spot_intro q6 q15 5 (Tropic.Step.zero q6) 23 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 3 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 x 23 rfl rfl) _ _ q16 (Tropic.Op.negRow q6 x)
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 6 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 x 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 7 (|x|) 23 rfl rfl) (Tropic.Op.subRow q6 (|x|) x)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.rzNeg _ _ _ q18)
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 8 q10 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 7 (|x|) 23 rfl rfl) (Tropic.Op.subRow q6 (|x|) q9)
   have q21 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q8 _ (@Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) q3 _ (@Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) x _ (Tropic.spot_intro q6 q15 4 x 23 rfl rfl)
     (@Tropic.Op.subRow q6 x q3))) 2
   have q22 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
   have q23 := Tropic.Step.of_zero _ _ true (@Eq.refl K (Tropic.Step.zero q6))
   have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q16 q23)
   have q26 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q11 _ (@Tropic.spot_intro q6 q15 9 q11 23 rfl rfl) q3 _ (@Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) q4 _
     (@Tropic.spot_intro q6 q15 10 q4 23 rfl rfl) (@Tropic.Op.subRow q6 q4 q3)))
   have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 x 23 rfl rfl) (Tropic.Op.subRow q6 x q3)
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q12 _ (Tropic.spot_intro q6 q15 11 q12 23 rfl rfl) q4 _ (@Tropic.spot_intro q6 q15 10 q4 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 7
     (|x|) 23 rfl rfl) (@Tropic.Op.subRow q6 _ q4))) _ q27
   have q29 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28)
   let q34 := Tropic.Step.two q6
   have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (@Tropic.Lin.rzPlus q6 q15 _ q20 _ (@Tropic.Lin.radd q6 q15 q13 _ (@Tropic.spot_intro q6 q15 12 q13 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) _ _ q16
     (@Tropic.Op.negRow q6 q3)))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q12 _ (Tropic.spot_intro q6 q15 11 q12 23 rfl rfl) q4 _ (@Tropic.spot_intro q6 q15 10 q4 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 7
     (|x|) 23 rfl rfl) (@Tropic.Op.subRow q6 _ q4))) _ (@Tropic.Lin.rzNeg q6 q15 _ q27)
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q14 _ (@Tropic.spot_intro q6 q15 13 q14 23 rfl rfl) q13 _ (@Tropic.spot_intro q6 q15 12 q13 23 rfl rfl) q4 _
     (@Tropic.spot_intro q6 q15 10 q4 23 rfl rfl) (@Tropic.Op.subRow q6 q4 q13))) _ q36
   have q38 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q37)
   have q41 := Tropic.spot_intro q6 q15 1 (Tropic.Step.one q6) 23 rfl rfl
   have q44 := @Iff.mp _ (¬Tropic.Cmp q6 q34 (Tropic.Step.one q6) q8) (@Iff.refl _) h
   have q48 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))) 23 rfl rfl
   have q52 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q6 q15 _ (@Tropic.Lin.rzPlus q6 q15 _ q17 _ q18) _ (@Tropic.Lin.rzPlus q6 q15 _ (@Tropic.Lin.rzNeg q6 q15 _ q20) _ (@Tropic.Lin.rzTimes q6 q15 _ q27 2)))
   have q53 := Tropic.Step.of_zero _ _ false (@Eq.refl K (Tropic.Step.zero q6))
   have q54 := Tropic.Lin.plus _ _ _ _ _ q52 (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q16 q53)
   have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 13 q14 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 12 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 10 q4 23 rfl rfl) (Tropic.Op.subRow q6 q4 q13)
   have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q11 _ (Tropic.spot_intro q6 q15 9 q11 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) q4 _ (@Tropic.spot_intro q6 q15 10 q4 23 rfl rfl)
     (@Tropic.Op.subRow q6 q4 q3))) _ q62
   have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q13 _ (@Tropic.spot_intro q6 q15 12 q13 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) _ _ q16 (@Tropic.Op.negRow q6 q3))) _ q63
   have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q16 q23)
   have q66 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q15 9 q11 23 rfl rfl) (Tropic.Op.maxX q6 q3 q13)
   have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q15 _ q18 _ (@Tropic.Lin.radd q6 q15 q13 _ (Tropic.spot_intro q6 q15 12 q13 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) _ _ q16 (@Tropic.Op.negRow q6 q3))) _
     (@Tropic.Lin.rzPlus q6 q15 _ (@Tropic.Lin.rzNeg q6 q15 _ q62) _ q28)
   have q70 := Tropic.Lin.ofGood _ _ false q12 false _ _ q16 rfl
   have q86 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) 1))) 23 rfl rfl
   have q136 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 12 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) _ _ q16 (Tropic.Op.negRow q6 q3)
   have q137 := Tropic.Lin.rzPlus _ _ _ q136 _ (@Tropic.Lin.rzPlus q6 q15 _ (@Tropic.Lin.radd q6 q15 q11 _ (Tropic.spot_intro q6 q15 9 q11 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) q4 _
     (Tropic.spot_intro q6 q15 10 q4 23 rfl rfl) (@Tropic.Op.subRow q6 q4 q3)) _ (@Tropic.Lin.rzNeg q6 q15 _ q62))
   have q138 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q137) (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q16 q53)
   have q146 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q15 _ q14 _ q137) (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q16 q53)
   have q158 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q15 13 q14 23 rfl rfl) (Tropic.Op.maxY q6 q3 q13)
   have q181 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q15 6 q7 23 rfl rfl) (Tropic.Op.maxX q6 x q9)
   have q187 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q15 _ q3 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q16 q23)
   have q194 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q196 := fun (q1 : ¬AlmostEq 2 |x| q4) => have q43 := (fun (q42 : ¬Tropic.Cmp q6 q34 (Tropic.Step.one q6) q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q42) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43)
     (Tropic.Step.cmp_z _ _ _ _ q44) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q6 q15 11 q12 23 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rootMark q6 q34) :);
     have q50 := (fun (q40 : Tropic.Cmp q6 q34 q12 q8) => have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 11 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) q40 q45 (Tropic.Mag.rootMark q6 q34) :);
     have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) _ _ q41 q44 (Tropic.Step.cmp_link _ _ _ _ q40 q45) _ (Tropic.Mag.plus _ _ _ _ q46 _ q47) q48 :); (Tropic.Mag.finish _ _ q49 :) :);
     have q82 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) q50 :); have q118 := (fun (q39 : Tropic.Cmp q6 q34 q12 q10) => have q57 := (fun (q55 : ¬Tropic.Good q6 false false q7) =>
     Tropic.Step.cmp_link _ _ _ _ q39 q45 (Tropic.Op.maxComp _ _ _ q55) :); have q58 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q57) :); have q59 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
     (Tropic.spot_intro q6 q15 6 q7 23 rfl rfl) q58 :); have q73 := (fun (q71 : Tropic.Cmp q6 q34 q12 q7) => Tropic.Step.cmp_link _ _ _ _ q71 q45 (Classical.byContradiction q57) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q6 q15 6 q7 23 rfl rfl) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q12 _ q69) _ q75 :); have q84 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q6 q15 6 q7 23 rfl rfl) (Classical.byContradiction q57) :); have q85 := (Tropic.Lin.plus _ _ _ _ _ q29
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q84 :); have q88 := (fun (q80 : Tropic.Good q6 false false q11) => have q81 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q15 9 q11 23 rfl rfl) q80 :);
     have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q82 :); (Tropic.Lin.finish q6 q15 false q12 true (Tropic.Pack.spot (Nat.pow 23 11))
     (Tropic.spot_intro q6 q15 11 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q83) 0 q86 q45 :) :); have q90 := (fun (q79 : Tropic.Cmp q6 q34 q12 q14) => Tropic.Step.cmp_link _ _ _ _ q79 q45 (Tropic.Op.maxComp _ _ _ q88) :);
     have q91 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q15 13 q14 23 rfl rfl) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q91 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 0))) q82 :); have q95 := (fun (q68 : ¬Tropic.Cmp q6 q34 q12 q3) => have q77 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) q68 :); have q78 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q77 2 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ q76 _ (Tropic.Lin.plus _ _ _ _ _ q78 _ q92) :); (Tropic.Lin.finish q6 q15 false q12 true (Tropic.Pack.spot (Nat.pow 23 11))
     (Tropic.spot_intro q6 q15 11 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
     (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 2))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))) q93 0 (@Tropic.checked q6 q15 _ 23 rfl rfl) q45 :) :);
     have q96 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q95) q45 :); have q98 := (fun (q67 : Tropic.Cmp q6 q34 q3 q14) => Tropic.Step.cmp_link _ _ _ _ q67 q96 (Tropic.Op.maxComp _ _ _ q88) :);
     have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 13 q14 23 rfl rfl) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q66 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 13))) q99 :); have q102 := (fun (q61 : ¬Tropic.Good q6 true true q3) => Tropic.Lin.finish q6 q15 true q3 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
     (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q100) 1 (@Tropic.checked q6 q15 _ 23 rfl rfl) q61 :); have q104 := (fun (q60 : Tropic.Promo q6 true q10 q3) => Tropic.Step.promo_sign _ _ _ _ q60 (Classical.byContradiction q102) :);
     have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) q104 :); have q106 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q105 2 :); have q112 := (fun
     (q110 : Tropic.Good q6 true true q10) => have q111 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q6 x q9) q110 :); (Tropic.Step.cmp_link _ _ _ _ q39 q45 q111 :) :); have q114 := (fun (q51 : ¬Tropic.Promo q6 true q10 q8) =>
     have q107 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) q51 :); have q108 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q107 2 :);
     have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q59 _ (Tropic.Lin.plus _ _ _ _ _ q106 _ q108) :); (Tropic.Lin.finish q6 q15 true q10 true (Tropic.Pack.spot (Nat.pow 23 8))
     (Tropic.spot_intro q6 q15 8 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) 2))) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q109) 0
     (@Tropic.checked q6 q15 _ 23 rfl rfl) q112 :) :); have q115 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q114) :); have q116 := (Tropic.Step.cmp_link _ q34 _ _ q115 (Tropic.Step.cmp_link _ _ _ _ q39 q45) :);
     have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 11 q12 23 rfl rfl) q50 q116 _ (@Tropic.Mag.plus q6 q15 q34 _ (@Tropic.Mag.weak q6 q15 q34 q34 q12 _
     (Tropic.spot_intro q6 q15 11 q12 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 8 q10 23 rfl rfl) q39 q45 (Tropic.Mag.rootMark q6 q34)) _ (@Tropic.Mag.weak q6 q15 q34 q34 q10 _ (Tropic.spot_intro q6 q15 8 q10 23 rfl rfl) q8 _
     (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) q115 (Tropic.Step.cmp_link _ _ _ _ q39 q45) (Tropic.Mag.rootMark q6 q34))) (@Tropic.checked q6 q15 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :);
     have q119 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q15 8 q10 23 rfl rfl) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q119 :);
     have q122 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) q50 :); have q125 := (fun (q33 : ¬Tropic.Cmp q6 q34 q12 q14) => have q121 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q6 q15 13 q14 23 rfl rfl) q33 :); have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q121 (Tropic.Pack.spot (Nat.pow 23 0)) q122 :); (Tropic.Lin.finish q6 q15 false q12 true (Tropic.Pack.spot
     (Nat.pow 23 11)) (Tropic.spot_intro q6 q15 11 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
     (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
     (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 0))))
     (Tropic.Lin.plus _ _ _ _ _ q120 _ q123) 0 (@Tropic.checked q6 q15 _ 23 rfl rfl) q45 :) :); have q127 := (fun (q32 : ¬Tropic.Good q6 false false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q125) q45
     (Tropic.Op.maxComp _ _ _ q32) :); have q128 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q15 9 q11 23 rfl rfl) (Classical.byContradiction q127) :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 23 9)) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q82 :); have q131 := (fun (q25 : Tropic.Good q6 false false q7) => have q30 := (Tropic.Lin.ofGood _ _ false q12 true _ _
     (Tropic.spot_intro q6 q15 6 q7 23 rfl rfl) q25 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q30 :); (Tropic.Lin.finish q6 q15 false q12 true (Tropic.Pack.spot (Nat.pow 23 11))
     (Tropic.spot_intro q6 q15 11 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q129) 0 q86 q45 :) :); have q132 := (Tropic.Step.of_zero _ q10 true (Tropic.Op.maxComp _ _ _ q131) :);
     have q133 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q15 8 q10 23 rfl rfl) q132 :); have q143 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q127) :); have q144 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
     (Tropic.spot_intro q6 q15 9 q11 23 rfl rfl) q143 :); have q150 := (fun (q147 : Tropic.Good q6 true true q14) => have q148 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q6 q3 q13) q147 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q125) q45 q148 :) :); have q152 := (fun (q140 : ¬Tropic.Promo q6 true q14 q3) => have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) q140 :);
     have q142 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q141 2 :); have q145 := (Tropic.Lin.plus _ _ _ _ _ q142 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q144 :);
     (Tropic.Lin.finish q6 q15 true q14 true (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q6 q15 13 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 10))))))) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))
     (Tropic.Lin.plus _ _ _ _ _ q146 _ q145) 0 (@Tropic.checked q6 q15 _ 23 rfl rfl) q150 :) :); have q153 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q152) :); have q154 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q125) q45 :); have q156 := (fun (q139 : Tropic.Cmp q6 q34 q3 q11) => Tropic.Step.cmp_link _ _ _ _ q139 (Tropic.Step.cmp_link _ q34 _ _ q153 q154) (Classical.byContradiction q127) :);
     have q157 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 9 q11 23 rfl rfl) q156 :); have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q157 (Tropic.Pack.spot
     (Nat.pow 23 13)) q158 :); have q161 := (fun (q135 : ¬Tropic.Good q6 true false q3) => Tropic.Lin.finish q6 q15 true q3 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
     (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.spot
     (Nat.pow 23 13)))) (Tropic.Lin.plus _ _ _ _ _ q138 _ q159) 1 (@Tropic.checked q6 q15 _ 23 rfl rfl) q135 :); have q163 := (fun (q134 : Tropic.Promo q6 false q7 q3) => Tropic.Step.promo_sign _ _ _ _ q134
     (Classical.byContradiction q161) :); have q164 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) q163 :); have q165 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q164 2 :);
     have q174 := (fun (q169 : Tropic.Good q6 true true q7) => have q170 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q6 x q9) q169 :); have q171 := (Tropic.Lin.ofGood _ _ false q12 true _ _
     (Tropic.spot_intro q6 q15 6 q7 23 rfl rfl) q170 :); have q172 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q171 :); (Tropic.Lin.finish q6 q15 false q12 true (Tropic.Pack.spot (Nat.pow 23 11))
     (Tropic.spot_intro q6 q15 11 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q172 _ q129) 0 q86 q45 :) :); have q176 := (fun (q5 : ¬Tropic.Promo q6 false q7 q8) => have q166 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) q5 :); have q167 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q166 2 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q133 _
     (Tropic.Lin.plus _ _ _ _ _ q165 _ q167) :); (Tropic.Lin.finish q6 q15 true q7 true (Tropic.Pack.spot (Nat.pow 23 6)) (@Tropic.spot_intro q6 _ 6 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
     (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 4))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 23 2)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q168) 0 (@Tropic.checked q6 q15 _ 23 rfl rfl) q174 :) :); have q177 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q176) :); have q178 := (Tropic.Op.orElim _ _ (@And.right _ _ (@EmbedStd.estimates K _ _ qi3 _ a)) (Tropic.Step.cmp_link _ q34 _ _ q153 q154) :); have q179 := (Tropic.Mag.weak _ _ _ q34 _ _ q41 _ _
     (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) q178 (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rootMark q6 q34) :); have q182 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q15 8 q10 23 rfl rfl) q132 :); have q190 := (fun
     (q188 : Tropic.Good q6 true true q3) => have q189 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q161) q188 :); (Tropic.Step.cmp_link _ q34 _ _ q153 q154 q189 :) :); have q192 := (fun (q180 : ¬Tropic.Cmp q6 q34 q3 q8) =>
     have q183 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) q180 :); have q184 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q183 2 :); have q185 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q182 _ q184 :); have q186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) q181 _ q185 :); (Tropic.Lin.finish q6 q15 true q3 true (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
     (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q187 _ q186) 1
     (@Tropic.checked q6 q15 _ 23 rfl rfl) q190 :) :); have q193 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) (Classical.byContradiction q192)
     (Tropic.Step.cmp_link _ q34 _ _ q153 q154) (Tropic.Mag.rootMark q6 q34) :); have q195 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) _ _ q41 q44 (Tropic.Step.cmp_link _ q34 _ _ q177 q131) _
     (Tropic.Mag.plus _ _ _ _ q179 _ q193) q194 :); (Tropic.Mag.finish _ _ q195 :)
   exact Classical.byContradiction q196)
lemma add (h : HasSt x a) (k : HasSt y b) : HasSt (x+y) (a+b) := by
  rw [HasSt, EmbedStd.add]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : K := up a + up b
   let q5 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   let q6 := Tropic.Step.two q5
   let q7 := x + y - q3
   let q8 := y - up b
   let q9 := Tropic.Step.one q5
   let q10 := x - up a
   let q11 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => x) fun h => y))) (Tropic.fork q5 6
     (Tropic.fork q5 5 (fun h => x + y) fun h => up a) (Tropic.fork q5 7 (fun h => up b) (Tropic.fork q5 8 (fun h => q3) fun h => q10))) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 x 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 y 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 (x + y) 19 rfl rfl) (@Eq.refl K (x + y))
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 6 (up a) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 7 (up b) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 8 q3 19 rfl rfl) (@Eq.refl K q3)
   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 8 q3 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 (x + y) 19 rfl rfl) (Tropic.Op.subRow q5 (x + y) q3)
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 6 (up a) 19 rfl rfl) x _ (Tropic.spot_intro q5 q11 3 x 19 rfl rfl)
     (@Tropic.Op.subRow q5 x _))) _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q8 _ (@Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 7 (up b) 19 rfl rfl) y _ (Tropic.spot_intro q5 q11 4 y 19 rfl rfl)
     (@Tropic.Op.subRow q5 y _)))
   have q17 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
   have q21 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q9 q8) (@Iff.refl _) k
   have q23 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q9 q10) (@Iff.refl _) h
   have q26 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q37 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q39 := fun (q1 : ¬AlmostEq 2 (x + y) q3) => have q20 := (fun (q19 : ¬Tropic.Cmp q5 q6 q9 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20)
     (Tropic.Step.cmp_z _ _ _ _ q21) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21)
     (Tropic.Mag.rootMark q5 q6) :); have q28 := (fun (q18 : Tropic.Cmp q5 q6 q7 q10) => have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) q18 q22
     (Tropic.Mag.rootMark q5 q6) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q9 19 rfl rfl) q23 (Tropic.Step.cmp_link _ _ _ _ q18 q22) _
     (Tropic.Mag.plus _ _ _ _ q24 _ q25) q26 :); (Tropic.Mag.finish _ _ q27 :) :); have q29 := (Tropic.Lin.ofSmall q5 q11 false q7 false q10 (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) q28 :);
     have q34 := (fun (q4 : ¬Tropic.Cmp q5 q6 q7 q8) => have q30 := (Tropic.Lin.ofSmall q5 q11 false q7 false q8 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) q4 :);
     have q31 := (Tropic.Lin.plus q5 q11 false q7 (Tropic.Pack.spot (Nat.pow 19 9)) q29 (Tropic.Pack.spot (Nat.pow 19 0)) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q17) _ q31 :);
     (Tropic.Lin.finish q5 q11 false q7 false (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
     (Nat.pow 19 0)))) q32 0 (@Tropic.checked q5 q11 _ 19 rfl rfl) q22 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q22 :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) (Classical.byContradiction q34) q22 (Tropic.Mag.rootMark q5 q6) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q9 19 rfl rfl) q21 q35 _ (Tropic.Mag.plus _ _ _ _ q24 _ q36) q37 :); (Tropic.Mag.finish _ _ q38 :)
   exact Classical.byContradiction q39)
lemma mul (h : HasSt x a) (k : HasSt y b) : HasSt (x*y) (a*b) := by
  rw [HasSt, EmbedStd.mul]
  exact AlmostEq.mul h k h.bdd k.bdd
lemma sub (h : HasSt x a) (k : HasSt y b) : HasSt (x-y) (a-b) := by
  rw [HasSt, EmbedStd.sub]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : K := up a - up b
   let q5 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   let q6 := Tropic.Step.two q5
   let q7 := x - y - q3
   let q8 := y - up b
   let q9 := Tropic.Step.one q5
   let q10 := x - up a
   let q11 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => x - y) fun h => y))) (Tropic.fork q5 6
     (Tropic.fork q5 5 (fun h => x) fun h => q3) (Tropic.fork q5 7 (fun h => up b) (Tropic.fork q5 8 (fun h => up a) fun h => q10))) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 (x - y) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 y 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 x 19 rfl rfl) (Tropic.Op.subRow q5 x y)
   have q13 := Tropic.Lin.radd q5 q11 q3 (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q5 q11 6 q3 19 rfl rfl) (up b) (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q5 q11 7 (up b) 19 rfl rfl) (up a) (Tropic.Pack.spot
     (Nat.pow 19 8)) (Tropic.spot_intro q5 q11 8 (up a) 19 rfl rfl) (Tropic.Op.subRow q5 (up a) (up b))
   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 8 (up a) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 x 19 rfl rfl) (Tropic.Op.subRow q5 x (up a))
   have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q8 _ (@Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 7 (up b) 19 rfl rfl) y _
     (Tropic.spot_intro q5 q11 4 y 19 rfl rfl) (@Tropic.Op.subRow q5 y _)))
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q7 _ (@Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) q3 _ (Tropic.spot_intro q5 q11 6 q3 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 (x - y) 19 rfl rfl)
     (@Tropic.Op.subRow q5 _ q3))) _ q16
   have q18 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q17)
   have q22 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q9 q8) (@Iff.refl _) k
   have q24 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q9 q10) (@Iff.refl _) h
   have q27 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q37 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q39 := fun (q1 : ¬AlmostEq 2 (x - y) q3) => have q21 := (fun (q20 : ¬Tropic.Cmp q5 q6 q9 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21)
     (Tropic.Step.cmp_z _ _ _ _ q22) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22)
     (Tropic.Mag.rootMark q5 q6) :); have q29 := (fun (q19 : Tropic.Cmp q5 q6 q7 q10) => have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) q19 q23
     (Tropic.Mag.rootMark q5 q6) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q9 19 rfl rfl) q24 (Tropic.Step.cmp_link _ _ _ _ q19 q23) _
     (Tropic.Mag.plus _ _ _ _ q25 _ q26) q27 :); (Tropic.Mag.finish _ _ q28 :) :); have q30 := (Tropic.Lin.ofSmall q5 q11 false q7 true q10 (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) q29 :);
     have q34 := (fun (q4 : ¬Tropic.Cmp q5 q6 q7 q8) => have q31 := (Tropic.Lin.ofSmall q5 q11 false q7 false q8 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) q4 :);
     have q32 := (Tropic.Lin.plus q5 q11 false q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q30 (Tropic.Pack.spot (Nat.pow 19 0)) q31 :); (Tropic.Lin.finish q5 q11 false q7 true (Tropic.Pack.spot (Nat.pow 19 2))
     (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot
     (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q32) 0
     (@Tropic.checked q5 q11 _ 19 rfl rfl) q23 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q23 :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) _ _
     (Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) (Classical.byContradiction q34) q23 (Tropic.Mag.rootMark q5 q6) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) _ _
     (Tropic.spot_intro q5 q11 1 q9 19 rfl rfl) q22 q35 _ (Tropic.Mag.plus _ _ _ _ q25 _ q36) q37 :); (Tropic.Mag.finish _ _ q38 :)
   exact Classical.byContradiction q39)
lemma pow (h : HasSt x a) (n : ℕ) : HasSt (x^n) (a^n) := by
  rw [HasSt, EmbedStd.pow]
  exact AlmostEq.pow h h.bdd n
lemma min (h : HasSt x a) (k : HasSt y b) : HasSt (min x y) (min a b) := by
  rw [HasSt, EmbedStd.min]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : K := Min.min (up a) (up b)
   let q5 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   let q6 := Tropic.Step.two q5
   let q7 := Tropic.Op.sub q5 (up b) q3
   let q8 := Min.min x y - q3
   let q9 := Tropic.Op.sub q5 y (Min.min x y)
   let q10 := Tropic.Op.sub q5 (up a) q3
   let q11 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => x - up a) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q8)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q7)
                                      fun h => Tropic.Op.sub q5 x (Min.min x y)) (Tropic.fork q5 5 (fun h => Min.min x y) fun h => x))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q9) (Tropic.fork q5 8 (fun h => y) fun h => q10))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q3) fun h => up a) (Tropic.fork q5 12 (fun h => up b) fun h => y - up b))) }
   have q12 := Tropic.spot_intro q5 q11 4 (Tropic.Op.sub q5 x (Min.min x y)) 25 rfl rfl
   have q13 := Tropic.spot_intro q5 q11 5 (Min.min x y) 25 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ (Tropic.spot_intro q5 q11 6 x 25 rfl rfl) (Tropic.Op.subRow q5 x (Min.min x y))
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q5 q11 8 y 25 rfl rfl) (Tropic.Op.subRow q5 y (Min.min x y))
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 9 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 10 q3 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 11 (up a) 25 rfl rfl) (Tropic.Op.subRow q5 (up a) q3)
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 11 (up a) 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 6 x 25 rfl rfl) (Tropic.Op.subRow q5 x (up a))
   have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 13 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 12 _ 25 rfl rfl) y _ (Tropic.spot_intro q5 q11 8 y 25 rfl rfl)
     (@Tropic.Op.subRow q5 y _)))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q7 _ (@Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) q3 _ (Tropic.spot_intro q5 q11 10 q3 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 12 _ 25 rfl rfl)
     (@Tropic.Op.subRow q5 _ q3))) _ q19
   have q21 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
   have q22 := Tropic.Lin.ofGood _ _ true q7 false _ _ q12 (Tropic.Op.minX q5 x y)
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q11 _ q14 _ (@Tropic.Lin.rzNeg q5 q11 _ q16)) _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.radd q5 q11 q8 _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) q3 _
     (Tropic.spot_intro q5 q11 10 q3 25 rfl rfl) _ _ q13 (@Tropic.Op.subRow q5 _ q3)) _ (@Tropic.Lin.rzNeg q5 q11 _ q18))
   have q28 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q7 _ (@Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) q3 _ (Tropic.spot_intro q5 q11 10 q3 25 rfl rfl) _ _
     (@Tropic.spot_intro q5 q11 12 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ q3)))
   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 10 q3 25 rfl rfl) _ _ q13 (Tropic.Op.subRow q5 (Min.min x y) q3)
   have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 13 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 12 _ 25 rfl rfl) y _ (Tropic.spot_intro q5 q11 8 y 25 rfl rfl)
     (@Tropic.Op.subRow q5 y _)))
   have q31 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30)
   have q33 := Tropic.spot_intro q5 q11 13 (y - up b) 25 rfl rfl
   have q35 := Tropic.spot_intro q5 q11 1 (Tropic.Step.one q5) 25 rfl rfl
   have q38 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Tropic.Step.one q5) (y - up b)) (@Iff.refl _) k
   have q42 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) 25 rfl rfl
   have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 10 q3 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 12 (up b) 25 rfl rfl) (Tropic.Op.subRow q5 (up b) q3)
   have q47 := Tropic.Lin.rzPlus _ _ _ q46 _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.rzNeg q5 q11 _ q18) _ (@Tropic.Lin.radd q5 q11 _ _ q33 _ _ (Tropic.spot_intro q5 q11 12 (up b) 25 rfl rfl) y _ (Tropic.spot_intro q5 q11 8 y 25 rfl rfl)
     (@Tropic.Op.subRow q5 y _)))
   have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q11 _ q14 _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.rzNeg q5 q11 _ q15) _ (@Tropic.Lin.rzNeg q5 q11 _ q16))) _ q47
   have q53 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q5 q11 9 q10 25 rfl rfl) (Tropic.Op.minX q5 (up a) (up b))
   have q120 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Tropic.Step.one q5) (x - up a)) (@Iff.refl _) h
   have q122 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
   have q124 := fun (q1 : ¬AlmostEq 2 (Min.min x y) q3) => have q37 := (fun (q36 : ¬Tropic.Cmp q5 q6 (Tropic.Step.one q5) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38)
     (Tropic.Mag.rootMark q5 q6) :); have q44 := (fun (q34 : Tropic.Cmp q5 q6 q8 (y - up b)) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) _ _ q33 q34 q39 (Tropic.Mag.rootMark q5 q6) :);
     have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q35 q38 (Tropic.Step.cmp_link _ _ _ _ q34 q39) _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) q42 :); (Tropic.Mag.finish _ _ q43 :) :); have q61 := (fun (q59 : Tropic.Cmp q5 q6 q8
     (x - up a)) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q11 q6 q6 _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) _ _ q35 (@Iff.mp _ _ (@Iff.refl _) h) (@Tropic.Step.cmp_link q5 q6 q8 _ q59 q39) _
     (@Tropic.Mag.plus q5 q11 q6 _ q40 _ (@Tropic.Mag.weak q5 q11 q6 q6 q8 _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) q59 q39 (Tropic.Mag.rootMark q5 q6)))
     (@Tropic.checked q5 q11 _ 25 rfl rfl)) :); have q62 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) q61 :); have q86 := (fun (q32 : Tropic.Cmp q5 q6 q8 q9) => have q51 := (fun
     (q49 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 x (Min.min x y))) => Tropic.Step.cmp_link _ _ _ _ q32 q39 (Tropic.Op.minComp _ _ _ q49) :); have q52 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q51) :);
     have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q12 q52) (Tropic.Pack.spot (Nat.pow 25 9)) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q9 _ q48) _ q54 :); have q64 := (Tropic.Lin.ofGood _ _ false q8 true _ _ q12 (Classical.byContradiction q51) :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q24)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q64 :); have q67 := (fun (q57 : Tropic.Good q5 false false q10) => have q58 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q11 9 q10 25 rfl rfl) q57 :);
     have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q58 (Tropic.Pack.spot (Nat.pow 25 0)) q62 :); (Tropic.Lin.finish q5 q11 false q8 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot
     (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 0))))
     (Tropic.Lin.plus _ _ _ _ _ q65 _ q63) 0 (@Tropic.checked q5 q11 _ 25 rfl rfl) q39 :) :); have q69 := (fun (q56 : Tropic.Cmp q5 q6 q9 q7) => Tropic.Step.cmp_link _ _ _ _ q56 (Tropic.Step.cmp_link _ _ _ _ q32 q39)
     (Tropic.Op.minComp _ _ _ q67) :); have q70 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) q69 :); have q74 := (fun (q71 : Tropic.Promo q5 false q9 (x - up a)) =>
     have q72 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q71) (Tropic.Step.cmp_link _ _ _ _ q32 q39) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) _ _
     (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) q61 q72 _ (@Tropic.Mag.plus q5 q11 q6 _ (@Tropic.Mag.weak q5 q11 q6 q6 q8 _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) q9 _ (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) q32 q39
     (Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q11 q6 q6 q9 _ (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q71)
     (Tropic.Step.cmp_link _ _ _ _ q32 q39) (Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q11 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :) :); have q75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0
     (x - up a) 25 rfl rfl) q74 :); have q80 := (fun (q78 : Tropic.Good q5 true true q9) => have q79 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q5 x y) q78 :); (Tropic.Step.cmp_link _ _ _ _ q32 q39 q79 :) :); have q82 := (fun
     (q45 : ¬Tropic.Promo q5 true q9 (y - up b)) => have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0)) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q33 q45) :);
     have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q70 _ q76 :); (Tropic.Lin.finish q5 q11 true q9 true (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
     (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q77) 0 (@Tropic.checked q5 q11 _ 25 rfl rfl) q80 :) :); have q83 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q82) :);
     have q84 := (Tropic.Step.cmp_link _ q6 _ _ q83 (Tropic.Step.cmp_link _ _ _ _ q32 q39) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) q44 q84 _ (@Tropic.Mag.plus q5 q11 q6 _
     (@Tropic.Mag.weak q5 q11 q6 q6 q8 _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) q9 _ (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) q32 q39 (Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q11 q6 q6 q9 _
     (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) _ _ q33 q83 (Tropic.Step.cmp_link _ _ _ _ q32 q39) (Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q11 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :) :);
     have q87 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ _ q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q87 :); have q92 := (fun
     (q27 : ¬Tropic.Cmp q5 q6 q8 q7) => have q89 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) q27 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 3)) q89 (Tropic.Pack.spot
     (Nat.pow 25 13)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q33 q44) :); (Tropic.Lin.finish q5 q11 false q8 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Lin.plus _ _ _ _ _ q88 _ q90) 0
     (@Tropic.checked q5 q11 _ 25 rfl rfl) q39 :) :); have q94 := (fun (q26 : ¬Tropic.Good q5 false false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) q39 (Tropic.Op.minComp _ _ _ q26) :);
     have q95 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q11 9 q10 25 rfl rfl) (Classical.byContradiction q94) :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q95 (Tropic.Pack.spot
     (Nat.pow 25 0)) q62 :); have q98 := (fun (q23 : Tropic.Good q5 false false (Tropic.Op.sub q5 x (Min.min x y))) => have q25 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q24) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 4))) (Tropic.Lin.ofGood _ _ false q8 true _ _ q12 q23) :); (Tropic.Lin.finish q5 q11 false q8 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q96) 0
     (@Tropic.checked q5 q11 _ 25 rfl rfl) q39 :) :); have q99 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp _ _ _ q98) :); have q100 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) q99 :);
     have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 4)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q100 :); have q102 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q94) :);
     have q103 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q11 9 q10 25 rfl rfl) q102 :); have q106 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) q39 :); have q109 := (fun (q105 : Tropic.Promo q5 false q7
     (y - up b)) => have q107 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q105) q106 :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q35 q38 q107 _ (@Tropic.Mag.plus q5 q11 q6 _ q40 _
     (@Tropic.Mag.plus q5 q11 q6 _ (@Tropic.Mag.weak q5 q11 q6 q6 q8 _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) q7 _ (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) (Classical.byContradiction q92) q39 (Tropic.Mag.rootMark q5 q6)) _
     (@Tropic.Mag.weak q5 q11 q6 q6 q7 _ (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) _ _ q33 (Tropic.Step.promo_cmp _ _ _ _ q105) q106 (Tropic.Mag.rootMark q5 q6)))) (@Tropic.checked q5 q11 _ 25 rfl rfl) :);
     (Tropic.Mag.finish _ _ q108 :) :); have q116 := (fun (q113 : Tropic.Good q5 true true q7) => have q114 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q5 (up a) (up b)) q113 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q92) q39 q114 :) :); have q118 := (fun (q4 : ¬Tropic.Cmp q5 q6 q7 (x - up a)) => have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) q4 :);
     have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q104 (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q33 q109) :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 9))) q103 _ q110 :); have q112 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q21 _ q101) _ q111 :); (Tropic.Lin.finish q5 q11 true q7 true (Tropic.Pack.spot (Nat.pow 25 3))
     (@Tropic.spot_intro q5 _ 3 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot
     (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 8)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 13))))) q112 0 (@Tropic.checked q5 q11 _ 25 rfl rfl) q116 :) :); have q119 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q118) q106 :);
     have q121 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.plus q5 q11 q6 _ (@Tropic.Mag.weak q5 q11 q6 q6 q8 _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) q7 _ (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl)
     (Classical.byContradiction q92) q39 (Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q11 q6 q6 q7 _ (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl)
     (Classical.byContradiction q118) q106 (Tropic.Mag.rootMark q5 q6))) :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) _ _ q35 q120 q119 _ q121 q122 :); (Tropic.Mag.finish _ _ q123 :)
   exact Classical.byContradiction q124)
lemma max (h : HasSt x a) (k : HasSt y b) : HasSt (max x y) (max a b) := by
  rw [HasSt, EmbedStd.max]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : K := Max.max (up a) (up b)
   let q5 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   let q6 := Tropic.Step.two q5
   let q7 := Tropic.Op.sub q5 q3 (up b)
   let q8 := Max.max x y - q3
   let q9 := Tropic.Op.sub q5 (Max.max x y) y
   let q10 := Tropic.Op.sub q5 q3 (up a)
   let q11 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => x - up a) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q8)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q7)
                                      fun h => Tropic.Op.sub q5 (Max.max x y) x) (Tropic.fork q5 5 (fun h => x) fun h => Max.max x y))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q9) (Tropic.fork q5 8 (fun h => y) fun h => q10))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => up a) fun h => q3) (Tropic.fork q5 12 (fun h => up b) fun h => y - up b))) }
   have q12 := Tropic.spot_intro q5 q11 4 (Tropic.Op.sub q5 (Max.max x y) x) 25 rfl rfl
   have q13 := Tropic.spot_intro q5 q11 6 (Max.max x y) 25 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 5 x 25 rfl rfl) _ _ q13 (Tropic.Op.subRow q5 (Max.max x y) x)
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 8 y 25 rfl rfl) _ _ q13 (Tropic.Op.subRow q5 (Max.max x y) y)
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 9 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 10 (up a) 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 11 q3 25 rfl rfl) (Tropic.Op.subRow q5 q3 (up a))
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
   have q18 := Tropic.spot_intro q5 q11 13 (y - up b) 25 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro q5 q11 12 (up b) 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 8 y 25 rfl rfl) (Tropic.Op.subRow q5 y (up b))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 0 _ 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 10 (up a) 25 rfl rfl) x _ (Tropic.spot_intro q5 q11 5 x 25 rfl rfl)
     (@Tropic.Op.subRow q5 x _))) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q7 _ (@Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 12 _ 25 rfl rfl) q3 _ (Tropic.spot_intro q5 q11 11 q3 25 rfl rfl)
     (@Tropic.Op.subRow q5 q3 _))) _ q20
   have q22 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q21)
   have q23 := Tropic.Lin.ofGood _ _ true q7 false _ _ q12 (Tropic.Op.maxX q5 x y)
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 11 q3 25 rfl rfl) _ _ q13 (Tropic.Op.subRow q5 (Max.max x y) q3)
   have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 0 _ 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 10 (up a) 25 rfl rfl) x _
     (Tropic.spot_intro q5 q11 5 x 25 rfl rfl) (@Tropic.Op.subRow q5 x _)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q11 _ (Tropic.Lin.rzNeg _ _ _ q14) _ q16) _ q26
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.rzNeg q5 q11 _ q15) _ (@Tropic.Lin.radd q5 q11 q7 _ (@Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 12 (up b) 25 rfl rfl) q3 _
     (Tropic.spot_intro q5 q11 11 q3 25 rfl rfl) (@Tropic.Op.subRow q5 q3 _))) _ (@Tropic.Lin.rzPlus q5 q11 _ q25 _ (@Tropic.Lin.rzNeg q5 q11 _ q19))
   have q34 := Tropic.spot_intro q5 q11 1 (Tropic.Step.one q5) 25 rfl rfl
   have q37 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Tropic.Step.one q5) (y - up b)) (@Iff.refl _) k
   have q41 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) 25 rfl rfl
   have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 12 (up b) 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 11 q3 25 rfl rfl) (Tropic.Op.subRow q5 q3 (up b))
   have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 0 _ 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 10 (up a) 25 rfl rfl) x _
     (Tropic.spot_intro q5 q11 5 x 25 rfl rfl) (@Tropic.Op.subRow q5 x _)) _ (@Tropic.Lin.rzNeg q5 q11 _ q19))
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q11 _ q14 _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.rzNeg q5 q11 _ q15) _ (@Tropic.Lin.rzNeg q5 q11 _ q16))) _ q46
   have q52 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q5 q11 9 q10 25 rfl rfl) (Tropic.Op.maxX q5 (up a) (up b))
   have q119 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Tropic.Step.one q5) (x - up a)) (@Iff.refl _) h
   have q121 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
   have q123 := fun (q1 : ¬AlmostEq 2 (Max.max x y) q3) => have q36 := (fun (q35 : ¬Tropic.Cmp q5 q6 (Tropic.Step.one q5) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q37) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q37)
     (Tropic.Mag.rootMark q5 q6) :); have q43 := (fun (q33 : Tropic.Cmp q5 q6 q8 (y - up b)) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) _ _ q18 q33 q38 (Tropic.Mag.rootMark q5 q6) :);
     have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q34 q37 (Tropic.Step.cmp_link _ _ _ _ q33 q38) _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) q41 :); (Tropic.Mag.finish _ _ q42 :) :); have q60 := (fun (q58 : Tropic.Cmp q5 q6 q8
     (x - up a)) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q11 q6 q6 _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) _ _ q34 (@Iff.mp _ _ (@Iff.refl _) h) (@Tropic.Step.cmp_link q5 q6 q8 _ q58 q38) _
     (@Tropic.Mag.plus q5 q11 q6 _ q39 _ (@Tropic.Mag.weak q5 q11 q6 q6 q8 _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) q58 q38 (Tropic.Mag.rootMark q5 q6)))
     (@Tropic.checked q5 q11 _ 25 rfl rfl)) :); have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) q60 :); have q85 := (fun (q32 : Tropic.Cmp q5 q6 q8 q9) => have q50 := (fun
     (q48 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 (Max.max x y) x)) => Tropic.Step.cmp_link _ _ _ _ q32 q38 (Tropic.Op.maxComp _ _ _ q48) :); have q51 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q50) :);
     have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q12 q51) (Tropic.Pack.spot (Nat.pow 25 9)) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q9 _ q47) _ q53 :); have q63 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q12 (Classical.byContradiction q50) :); have q64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q27) (Tropic.Pack.spot
     (Nat.pow 25 4)) q63 :); have q66 := (fun (q56 : Tropic.Good q5 false false q10) => have q57 := (Tropic.Lin.ofGood _ _ false q8 true _ _ (Tropic.spot_intro q5 q11 9 q10 25 rfl rfl) q56 :); have q62 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q57 (Tropic.Pack.spot (Nat.pow 25 0)) q61 :); (Tropic.Lin.finish q5 q11 false q8 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))))) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.spot (Nat.pow 25 0))))
     (Tropic.Lin.plus _ _ _ _ _ q64 _ q62) 0 (@Tropic.checked q5 q11 _ 25 rfl rfl) q38 :) :); have q68 := (fun (q55 : Tropic.Cmp q5 q6 q9 q7) => Tropic.Step.cmp_link _ _ _ _ q55 (Tropic.Step.cmp_link _ _ _ _ q32 q38)
     (Tropic.Op.maxComp _ _ _ q66) :); have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) q68 :); have q73 := (fun (q70 : Tropic.Promo q5 true q9 (x - up a)) =>
     have q71 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q70) (Tropic.Step.cmp_link _ _ _ _ q32 q38) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) _ _
     (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) q60 q71 _ (@Tropic.Mag.plus q5 q11 q6 _ (@Tropic.Mag.weak q5 q11 q6 q6 q8 _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) q9 _ (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) q32 q38
     (Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q11 q6 q6 q9 _ (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q70)
     (Tropic.Step.cmp_link _ _ _ _ q32 q38) (Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q11 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0
     (x - up a) 25 rfl rfl) q73 :); have q79 := (fun (q77 : Tropic.Good q5 true true q9) => have q78 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q5 x y) q77 :); (Tropic.Step.cmp_link _ _ _ _ q32 q38 q78 :) :); have q81 := (fun
     (q44 : ¬Tropic.Promo q5 false q9 (y - up b)) => have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q74 (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q44) :);
     have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q69 _ q75 :); (Tropic.Lin.finish q5 q11 true q9 true (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
     (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q76) 0 (@Tropic.checked q5 q11 _ 25 rfl rfl) q79 :) :); have q82 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q81) :);
     have q83 := (Tropic.Step.cmp_link _ q6 _ _ q82 (Tropic.Step.cmp_link _ _ _ _ q32 q38) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) q43 q83 _ (@Tropic.Mag.plus q5 q11 q6 _
     (@Tropic.Mag.weak q5 q11 q6 q6 q8 _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) q9 _ (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) q32 q38 (Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q11 q6 q6 q9 _
     (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) _ _ q18 q82 (Tropic.Step.cmp_link _ _ _ _ q32 q38) (Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q11 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :);
     have q86 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q31) (Tropic.Pack.spot (Nat.pow 25 7)) q86 :);
     have q91 := (fun (q30 : ¬Tropic.Cmp q5 q6 q8 q7) => have q88 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) q30 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 3))) q88 (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q18 q43) :); (Tropic.Lin.finish q5 q11 false q8 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot
     (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.spot (Nat.pow 25 13))))
     (Tropic.Lin.plus _ _ _ _ _ q87 _ q89) 0 (@Tropic.checked q5 q11 _ 25 rfl rfl) q38 :) :); have q93 := (fun (q29 : ¬Tropic.Good q5 false false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) q38
     (Tropic.Op.maxComp _ _ _ q29) :); have q94 := (Tropic.Lin.ofGood _ _ false q8 true _ _ (Tropic.spot_intro q5 q11 9 q10 25 rfl rfl) (Classical.byContradiction q93) :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 9))) q94 (Tropic.Pack.spot (Nat.pow 25 0)) q61 :); have q97 := (fun (q24 : Tropic.Good q5 false false (Tropic.Op.sub q5 (Max.max x y) x)) => have q28 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q8 _ q27) (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q12 q24) :); (Tropic.Lin.finish q5 q11 false q8 false (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot
     (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))))) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))
     (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q95) 0 (@Tropic.checked q5 q11 _ 25 rfl rfl) q38 :) :); have q98 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp _ _ _ q97) :);
     have q99 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q11 7 q9 25 rfl rfl) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 4)) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q99 :);
     have q101 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q93) :); have q102 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q11 9 q10 25 rfl rfl) q101 :); have q105 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q91) q38 :); have q108 := (fun (q104 : Tropic.Promo q5 true q7 (y - up b)) => have q106 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q104) q105 :);
     have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q34 q37 q106 _ (@Tropic.Mag.plus q5 q11 q6 _ q39 _ (@Tropic.Mag.plus q5 q11 q6 _ (@Tropic.Mag.weak q5 q11 q6 q6 q8 _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) q7 _
     (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) (Classical.byContradiction q91) q38 (Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q11 q6 q6 q7 _ (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) _ _ q18
     (Tropic.Step.promo_cmp _ _ _ _ q104) q105 (Tropic.Mag.rootMark q5 q6)))) (@Tropic.checked q5 q11 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :); have q115 := (fun (q112 : Tropic.Good q5 true true q7) =>
     have q113 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q5 (up a) (up b)) q112 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) q38 q113 :) :); have q117 := (fun (q4 : ¬Tropic.Cmp q5 q6 q7 (x - up a)) =>
     have q103 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) q4 :); have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0)) q103 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 13))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q108) :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q102 _ q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q22 _ q100) _ q110 :); (Tropic.Lin.finish q5 q11 true q7 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q5 _ 3 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot
     (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))))) q111 0
     (@Tropic.checked q5 q11 _ 25 rfl rfl) q115 :) :); have q118 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q117) q105 :); have q120 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.plus q5 q11 q6 _
     (@Tropic.Mag.weak q5 q11 q6 q6 q8 _ (Tropic.spot_intro q5 q11 2 q8 25 rfl rfl) q7 _ (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) (Classical.byContradiction q91) q38 (Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q11 q6 q6 q7 _
     (Tropic.spot_intro q5 q11 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) (Classical.byContradiction q117) q105 (Tropic.Mag.rootMark q5 q6))) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q11 0 (x - up a) 25 rfl rfl) _ _ q34 q119 q118 _ q120 q121 :); (Tropic.Mag.finish _ _ q122 :)
   exact Classical.byContradiction q123)

lemma inv (h : HasSt x a) (ha : a ≠ 0) : HasSt x⁻¹ a⁻¹ := by
  have k := (h.eq zero).not.mp ha
  rw [HasSt, EmbedStd.inv]
  have hx : x ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2 qi3 qi4
                         let q2 := x - 0
                         let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
                         have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q2) (Tropic.fork q3 1 (fun h => Tropic.Step.zero q3) fun h => x) }) 0 q2 7 rfl rfl
                         have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q2) (Tropic.fork q3 1 (fun h => Tropic.Step.zero q3) fun h => x) }) 1 (Tropic.Step.zero q3) 7 rfl rfl
                         have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q2) (Tropic.fork q3 1 (fun h => Tropic.Step.zero q3) fun h => x) }) 2 x 7 rfl rfl
                         have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.subRow q3 x (Tropic.Step.zero q3))
                         have q8 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q7)
                         have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q17 := fun (q14 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) (Tropic.Step.one q3) q2) => @Iff.mp _ (¬¬Grow 2 1 q2) (Iff.refl (¬AlmostEq 2 x 0)) k (@Iff.mpr _ _ (@Iff.refl _) q14)
                         have q18 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Tropic.Step.one q3) (x - up a)) (@Iff.refl _) h
                         have q19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) (Tropic.Step.cmp_z _ _ _ _ q18)
                         have q21 := fun (q1 : ¬x ≠ 0) => have q11 := (fun (q9 : ¬Tropic.Good q3 false false x) => have q10 := (@Iff.mpr _ (¬Tropic.Good q3 false false x) (Iff.refl (¬x = 0)) q9 :); (q1 q10 :) :);
                           have q12 := (Tropic.Lin.ofGood _ _ false q2 true _ _ q6 (Classical.byContradiction q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Lin.ofGood _ _ false q2 false _ _ q5 rfl)
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q12 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q8 _ q13) 0
                                                                                          (@Tropic.checked q3 _ _ 7 rfl rfl) q19 :)
                         exact Classical.byContradiction q21)
  have hy : (up a : K) ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 qi2 qi3 qi4
                                  let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
                                  let q4 := Tropic.Step.two q3
                                  let q5 := x - up a
                                  let q6 := x - 0
                                  let q7 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h => q6)) (Tropic.fork q3 3 (fun h => up a)
                                    (Tropic.fork q3 4 (fun h => x) fun h => Tropic.Step.zero q3)) }
                                  have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q7 3 (up a) 11 rfl rfl) _ _ (Tropic.spot_intro q3 q7 4 x 11 rfl rfl) (Tropic.Op.subRow q3 x (up a))
                                  have q9 := Tropic.Lin.ofZero _ _ false x _ (Tropic.Lin.rzNeg _ _ _ q8)
                                  have q15 := @Iff.mp _ (¬Tropic.Good q3 false false x) (Iff.refl (¬x = 0)) hx
                                  have q19 := Tropic.spot_intro q3 q7 1 (Tropic.Step.one q3) 11 rfl rfl
                                  have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  have q23 := fun (q20 : ¬Tropic.Cmp q3 q4 (Tropic.Step.one q3) q6) => @Iff.mp _ (¬¬Grow 2 1 q6) (Iff.refl (¬AlmostEq 2 x 0)) k (@Iff.mpr _ _ (@Iff.refl _) q20)
                                  have q24 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Tropic.Step.one q3) q5) (@Iff.refl _) h
                                  have q25 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q3 q7 2 q6 11 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q3 q4)
                                  have q27 := Tropic.Lin.rzPlus _ _ _ q8 _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 q6 _ (Tropic.spot_intro q3 q7 2 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 5 _ 11 rfl rfl) x _
                                    (Tropic.spot_intro q3 q7 4 x 11 rfl rfl) (@Tropic.Op.subRow q3 x _)))
                                  have q28 := Tropic.spot_intro q3 q7 5 (Tropic.Step.zero q3) 11 rfl rfl
                                  have q29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q27) (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q28 rfl)
                                  have q33 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24)
                                  have q37 := Tropic.checked q3 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 11 2)))))) 11 rfl rfl
                                  have q39 := fun (q1 : ¬@up _ qi1 qi2 qi3 _ a ≠ OfNat.ofNat (nat_lit 0)) => have q11 := (fun (q10 : ¬Tropic.Good q3 false false (up a)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :);
                                    have q12 := (Tropic.Lin.ofGood _ _ _ x _ _ _ (Tropic.spot_intro q3 q7 3 (up a) 11 rfl rfl) (Classical.byContradiction q11) :); have q17 := (fun (q2 : ¬Tropic.Cmp q3 q4 x q5) =>
                                    have q13 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q7 0 q5 11 rfl rfl) q2 :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q12 (Tropic.Pack.spot
                                    (Nat.pow 11 0)) q13 :); (Tropic.Lin.finish q3 q7 false x false (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q3 _ 4 x 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                    (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q9 _ q14) 0 (@Tropic.checked q3 q7 _ 11 rfl rfl) q15 :) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) q15 :);
                                    have q30 := (Tropic.Lin.ofGood _ _ false q6 true _ _ (Tropic.spot_intro q3 q7 3 (up a) 11 rfl rfl) (Classical.byContradiction q11) :); have q35 := (fun (q26 : ¬Tropic.Cmp q3 q4 q6 q5) =>
                                    have q31 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q7 0 q5 11 rfl rfl) q26 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q30
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q31 :); (Tropic.Lin.finish q3 q7 false q6 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q7 2 q6 11 rfl rfl) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.spot
                                    (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0
                                    (@Tropic.checked q3 q7 _ 11 rfl rfl) q33 :) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q7 2 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q7 0 q5 11 rfl rfl)
                                    (Classical.byContradiction q35) q33 (Tropic.Mag.rootMark q3 q4) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q7 0 q5 11 rfl rfl) _ _ q19 q24 q18 _
                                    (Tropic.Mag.plus _ _ _ _ q25 _ q36) q37 :); (Tropic.Mag.finish _ _ q38 :)
                                  exact Classical.byContradiction q39)
  rw [AlmostEq, inv_sub_inv hx hy]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : K := up a
   let q4 := q3 - x
   let q5 := q4 / (x * q3)
   let q7 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
   let q8 := Tropic.Step.two q7
   let q9 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => x - q3) fun h => Tropic.Step.one q7) (Tropic.fork q7 2 (fun h => q3) fun h => q4)) (Tropic.fork q7 5 (Tropic.fork q7 4
     (fun h => x) fun h => x * q3) (Tropic.fork q7 6 (fun h => Tropic.Op.inv q7 (x * q3)) fun h => q5)) }
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q9 3 q4 23 rfl rfl) _ _ (Tropic.spot_intro q7 q9 4 x 23 rfl rfl) _ _ (Tropic.spot_intro q7 q9 2 q3 23 rfl rfl) (Tropic.Op.subRow q7 q3 x)
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q9 0 (x - q3) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q9 2 q3 23 rfl rfl) _ _ (Tropic.spot_intro q7 q9 4 x 23 rfl rfl) (Tropic.Op.subRow q7 x q3)
   have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ (Tropic.Lin.rzNeg _ _ _ q11)
   have q18 := Tropic.Step.cmp_link q7 q8 q3 (Tropic.Step.one q7) (@And.left _ _ (@EmbedStd.estimates K _ _ qi3 _ a)) (@Iff.mp _ _ (@Iff.refl _) hy)
   have q25 := Tropic.spot_intro q7 q9 1 (Tropic.Step.one q7) 23 rfl rfl
   have q26 := Tropic.Op.orElim _ _ (@And.right _ _ (@EmbedStd.estimates K _ _ qi3 _ a)) (@Iff.mp _ _ (@Iff.refl _) hy)
   have q27 := Tropic.Mag.weak _ _ _ q8 _ _ q25 _ _ (Tropic.spot_intro q7 q9 2 q3 23 rfl rfl) q26 q18 (Tropic.Mag.rootMark q7 q8)
   have q30 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.ofOne _ _ _ q25)
   have q31 := @Iff.mp _ (¬Tropic.Good q7 false false x) (Iff.refl (¬x = 0)) hx
   have q32 := Tropic.Step.prod_nz q7 x q3 (x * q3) rfl q31 (@Iff.mp _ _ (@Iff.refl _) hy)
   have q33 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q9 4 x 23 rfl rfl) _ _ (Tropic.spot_intro q7 q9 2 q3 23 rfl rfl) _ _ (Tropic.spot_intro q7 q9 5 (x * q3) 23 rfl rfl) rfl q32
   have q34 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q33)
   have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q30 2) _ q34
   have q36 := Tropic.spot_intro q7 q9 6 (Tropic.Op.inv q7 (x * q3)) 23 rfl rfl
   have q37 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q9 5 (x * q3) 23 rfl rfl) _ _ q36 rfl q32
   have q38 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q37)
   have q44 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Tropic.Step.one q7) (x - q3)) (@Iff.refl _) h
   have q45 := Tropic.checked q7 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 23 1)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))))) 23 rfl rfl
   have q55 := Tropic.checked q7 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q57 := fun (q1 : ¬Much 2 q5 1) => have q17 := (fun (q16 : ¬Tropic.Cmp q7 q8 (Tropic.Step.one q7) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q21 := (fun (q15 : Tropic.Good q7 false false q4) =>
     have q19 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.divRow q7 q4 (x * q3)) q15 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) q18 q19 :) :); have q23 := (fun (q6 : ¬Tropic.Cmp q7 q8 q4 (x - q3)) =>
     have q13 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q9 0 (x - q3) 23 rfl rfl) q6 :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q12) (Tropic.Pack.spot (Nat.pow 23 0)) q13 :);
     (Tropic.Lin.finish q7 q9 false q4 true (Tropic.Pack.spot (Nat.pow 23 3)) (@Tropic.spot_intro q7 _ 3 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.spot (Nat.pow 23 0))) q14 0 (@Tropic.checked q7 q9 _ 23 rfl rfl) q21 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q21 :);
     have q39 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.ofUnit q7 q9 q8 _ (@Tropic.Mag.ofMul q7 q9 q4 _ (Tropic.spot_intro q7 q9 3 q4 23 rfl rfl) _ _ q36 q5 _ (@Tropic.spot_intro q7 q9 7 q5 23 rfl rfl) (Tropic.Op.divRow q7 q4 (x * q3))
     (@Tropic.Step.cmp_link q7 q8 _ q5 (Classical.byContradiction q17) q18))) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q9 3 q4 23 rfl rfl) _ _ (Tropic.spot_intro q7 q9 0 (x - q3) 23 rfl rfl)
     (Classical.byContradiction q23) q21 (Tropic.Mag.rootMark q7 q8) :); have q47 := (fun (q29 : Tropic.Cmp q7 q8 q3 x) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q9 2 q3 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q9 4 x 23 rfl rfl) q29 (@Iff.mp _ _ (@Iff.refl _) hy) (Tropic.Mag.rootMark q7 q8) :); have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q9 q8 _ (@Tropic.Mag.weak q7 q9 q8 q8 _ _ q25 q5 _
     (@Tropic.spot_intro q7 q9 7 q5 23 rfl rfl) (Classical.byContradiction q17) q18 (Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.times q7 q9 q8 _ q27 2)) _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) :); have q43 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q35 _ q39) _ q42 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q9 0 (x - q3) 23 rfl rfl) _ _ q25 q44 q24 _ q43 q45 :); (Tropic.Mag.finish _ _ q46 :) :);
     have q48 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q9 4 x 23 rfl rfl) q47 :); have q53 := (fun (q28 : ¬Tropic.Cmp q7 q8 q3 (x - q3)) => have q49 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q7 q9 0 (x - q3) 23 rfl rfl) q28 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q7 q9 _ q3 _ q11) _ q50 :); (Tropic.Lin.finish q7 q9 false q3 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q9 2 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q51 0
     (@Tropic.checked q7 q9 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hy) :) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q9 2 q3 23 rfl rfl) _ _ (Tropic.spot_intro q7 q9 0 (x - q3) 23 rfl rfl)
     (Classical.byContradiction q53) (@Iff.mp _ _ (@Iff.refl _) hy) (Tropic.Mag.rootMark q7 q8) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q9 0 (x - q3) 23 rfl rfl) _ _ q25 q44 q24 _
     (Tropic.Mag.plus _ _ _ _ q27 _ q54) q55 :); (Tropic.Mag.finish _ _ q56 :)
   exact Classical.byContradiction q57)

lemma div (h : HasSt x a) (k : HasSt y b) (hb : b ≠ 0) : HasSt (x/y) (a/b) := by
  simp_rw [div_eq_mul_inv]
  exact h.mul (k.inv hb)

lemma val {g : Scale} {z : g.R} : HasSt z.val a ↔ HasSt z a := Iff.rfl

end HasSt

theorem sts_val {g : Scale} (z : g.R) : sts z.val = sts z := rfl

end OAI.NumberTheory.RankCircuits.NSA
