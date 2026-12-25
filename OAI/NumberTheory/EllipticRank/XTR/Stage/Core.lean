-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Stage.Attr
public import OAI.NumberTheory.RankCircuits.Flags.Score

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Common frame and scores for evaluating expressions in X,Y. -/
structure Stage (X Y : V.Flag) where
  F : V.Frame
  x : F.Code X
  y : F.Code Y

def stageOf (X Y : V.Flag) : Stage X Y :=
  Classical.choice (by obtain ⟨F,x,y,_⟩ := X.frame Y; exact ⟨⟨F,x,y⟩⟩)

namespace Stage

abbrev Fn := ℝˢ → ℝˢ → ℝˢ
abbrev Pred := ℝˢ → ℝˢ → Prop

variable {X Y : V.Flag} (s : Stage X Y)

def run {α : Sort*} (f : ℝˢ → ℝˢ → α) (i) := f (s.x.val i) (s.y.val i)

def Eval (A : V.Flag) (f : Fn) : Prop :=
  ∃ z : s.F.Code A, ∀ i, z.val i = s.run f i

def Mark (a : V.Sub) (p : Pred) : Prop :=
  s.F.Marks a (s.run p)

/-- Integral of a residue representative. -/
def Val (a : G.R) (f : Fn) : Prop :=
  ∃ r : s.F.index → G.R, Legal r ∧
    a = Scale.sum (fun i => r i * s.F.mass i) ∧
    ∀ i, G.Mod (s.run f i) ∧ r i = G.res (s.run f i)

def AE (p : Pred) : Prop := ∀ i, 0 < s.F.mass i → s.run p i

/-- If we can prove `p` pointwise (on positive mass), we get the goal `a`. -/
def Goal (a : Prop) (p : Pred) : Prop := s.AE p → a

/-- The given hypothesis implies the pointwise hypothesis (on positive mass). -/
def Hyp (a : Prop) (p : Pred) : Prop := a → s.AE p

theorem finish {a : Prop} {p} (g : s.Goal a p)
    (h : ∀ x y, G.Mod x → G.Mod y → p x y) : a :=
  g (fun _ _ => h _ _ (s.x.mod _) (s.y.mod _))

theorem usingHyp {a b : Prop} {p q} (g : s.Goal b q) (h : s.Hyp a p) (ha : a) :
    s.Goal b (fun x y => p x y → q x y) :=
  fun k => g (fun i hi => k i hi (h ha i hi))

variable {s} {a b : G.R} {f g : Fn}

theorem le (h : s.Val a f) (k : s.Val b g) :
    s.Goal (a ≤ b) (fun x y => f x y ≤ g x y) := by
  rintro p
  obtain ⟨r,lr,rfl,e⟩ := h
  obtain ⟨t,lt,rfl,d⟩ := k
  (suffices q0 : ∀ (i : NSA.Obj.El s.F.index), r i * Frame.mass s.F i ≤ t i * Frame.mass s.F i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := s.F.index
      have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Scale.legal_mul G q1) (Plot.app (lr q1) q4) :); (Plot.app q5 (Plot.app (@Frame.legal_mass G κ C V s.F q1) q4) :)
      have q8 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => r i * Frame.mass s.F i) q7
      have q9 := @Frame.small G κ C V s.F
      have q10 := @Scale.small_hFinite _ _ q9
      let q11 := @HFinset.univ q3 q10
      have q12 := @testable_sub _ (HFinset.pred q11) (@Scale.Small.testable _ _ q9)
      have q13 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q12
      have q14 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q9)
      have q15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q11)) (fun i => r i * Frame.mass s.F i) q8
      have q21 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El q3) (q18 : Plot q17) => have q19 := (Plot.app (@Scale.legal_mul G q16) (Plot.app (lt q16) q18) :); (Plot.app q19 (Plot.app
        (@Frame.legal_mass G κ C V s.F q16) q18) :)
      have q22 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
        t i * Frame.mass s.F i) q21
      have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q11)) (fun i => t i * Frame.mass s.F i) q22
      have q24 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportCount q3 q11)
      have q25 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q15 q23 True.intro q0))
  intro i
  rcases (s.F.mass_nonneg i).eq_or_lt with z | pos
  · simp [← z]
  rw [(e i).2, (d i).2]
  exact mul_le_mul_of_nonneg_right ((Scale.res_le_iff (e i).1 (d i).1).mpr
    (.of_le (p i pos))) pos.le

theorem eq (h : s.Val a f) (k : s.Val b g) :
    s.Goal (a = b) (fun x y => f x y = g x y) :=
  fun p => le_antisymm (le h k (fun i hi => le_of_eq (p i hi)))
    (le k h (fun i hi => ge_of_eq (p i hi)))

theorem zero (s : Stage X Y) : s.Val 0 (fun _ _ => 0) :=
  ⟨fun _ => 0, by exact fun I => plot_fun fun J r x a => legal_auto 0 J, by (suffices q0 : ∀ (i : NSA.Obj.El s.F.index), 0 = (fun x => 0) i * Frame.mass s.F i from (by
                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                let q1 := s.F.index
                                                                                have q2 := @Frame.small G κ C V s.F
                                                                                have q3 := @Scale.small_hFinite _ _ q2
                                                                                let q4 := @HFinset.univ q1 q3
                                                                                have q5 := @testable_sub _ (HFinset.pred q4) (@Scale.Small.testable _ _ q2)
                                                                                have q6 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q5
                                                                                have q7 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q2)
                                                                                have q8 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El q1) Scale.sum (instSummatorRElReval (HMeasure.count q4))
                                                                                have q14 := fun (q9 : Probe) (q10 : NSA.Obj.El q9.obj → NSA.Obj.El q1) (q11 : Plot q10) => have q12 := (Plot.app (@Scale.legal_mul G q9) (@legal_auto _ _ _
                                                                                  (Scale.instAllLegalR G) 0 q9) :); (Plot.app q12 (Plot.app (@Frame.legal_mass G κ C V s.F q9) q11) :)
                                                                                have q15 := @legal_fun (NSA.Obj.El q1) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q1) (fun x =>
                                                                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i => 0 * Frame.mass s.F i) q14
                                                                                have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q1) Scale.sum (instSummatorRElReval (HMeasure.count q4)) (fun i => 0 * Frame.mass s.F i) q15
                                                                                have q17 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q6 q7 _ (@instSupportCount q1 q4)
                                                                                have q18 := @Scale.instIsStrictOrderedRingR G
                                                                                exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q8 q16 True.intro q0)); simp, fun _ => ⟨G.mod_zero,Scale.res_zero.symm⟩⟩

theorem Val.add (h : s.Val a f) (k : s.Val b g) :
    s.Val (a+b) (fun x y => f x y + g x y) := by
  obtain ⟨r,lr,rfl,e⟩ := h
  obtain ⟨t,lt,rfl,d⟩ := k
  refine ⟨fun i => r i + t i, by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (lr J) ‹Plot x›)) (Plot.app (lt J) ‹Plot x›), by 
                                                                          (suffices q0 : ∀ (i : NSA.Obj.El s.F.index), r i * Frame.mass s.F i + t i * Frame.mass s.F i = (fun i => r i + t i) i * Frame.mass s.F i from (by
                                                                              set_option backward.isDefEq.respectTransparency false in
                                                                              let q3 := s.F.index
                                                                              have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Scale.legal_mul G q1) (Plot.app (lr q1) q4) :);
                                                                                (Plot.app q5 (Plot.app (@Frame.legal_mass G κ C V s.F q1) q4) :)
                                                                              let q8 : (Space.{1}) := Space.witness (internalSpace Dyn)
                                                                              have q9 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn q3) (fun x =>
                                                                                Scale.instLawRWitnessInternalSpaceDyn G) (fun i => r i * Frame.mass s.F i) q7
                                                                              have q10 := @Frame.small G κ C V s.F
                                                                              have q11 := @Scale.small_hFinite _ _ q10
                                                                              let q12 := @HMeasure.count q3 (@HFinset.univ q3 q11)
                                                                              have q13 := @testable_sub _ (@HFinset.pred q3 (@HFinset.univ q3 q11)) (@Scale.Small.testable _ _ q10)
                                                                              have q14 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q13
                                                                              have q15 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q10)
                                                                              have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q12) (fun i => r i * Frame.mass s.F i) q9
                                                                              have q22 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El q3) (q19 : Plot q18) => have q20 := (Plot.app (@Scale.legal_mul G q17) (Plot.app
                                                                                (lt q17) q19) :); (Plot.app q20 (Plot.app (@Frame.legal_mass G κ C V s.F q17) q19) :)
                                                                              have q23 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn q3) (fun x =>
                                                                                Scale.instLawRWitnessInternalSpaceDyn G) (fun i => t i * Frame.mass s.F i) q22
                                                                              have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q12) (fun i => t i * Frame.mass s.F i) q23
                                                                              have q31 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El q3) (q27 : Plot q26) => have q28 := (Plot.app (@Scale.legal_add G q25) (Plot.app
                                                                                (lr q25) q27) :); have q29 := (Plot.app (@Scale.legal_mul G q25) (Plot.app q28 (Plot.app (lt q25) q27)) :); (Plot.app q29 (Plot.app
                                                                                (@Frame.legal_mass G κ C V s.F q25) q27) :)
                                                                              have q32 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn q3) (fun x =>
                                                                                Scale.instLawRWitnessInternalSpaceDyn G) (fun i => (r i + t i) * Frame.mass s.F i) q31
                                                                              have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q12) (fun i => (r i + t i) * Frame.mass s.F i) q32
                                                                              have q34 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ (@instSupportCount q3 (@HFinset.univ q3 q11))
                                                                              have q35 := @Scale.instIsStrictOrderedRingR G
                                                                              exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.add _ q16 q24) q33 True.intro q0)); intro; ring, ?_⟩
  intro i
  exact ⟨(e i).1.add (d i).1,
    ((congrArg₂ _ (e i).2 (d i).2).trans (Scale.res_add (e i).1 (d i).1).symm)⟩

def Scalar (a : G.R) (x : ℝˢ) := G.Mod x ∧ a = G.res x

theorem scalar_rep (x h) : Scalar (G.res' x h) x := ⟨h,rfl⟩
theorem scalar_default (a : G.R) : Scalar a a.val := ⟨a.mod,(Scale.res_val _).symm⟩

theorem Val.neg (h : s.Val a f) : s.Val (-a) (fun x y => -f x y) := by
  obtain ⟨r,lr,rfl,e⟩ := h
  refine ⟨fun i => -r i, by exact fun I => plot_fun fun J r_1 x a => Plot.app (Scale.legal_neg J) (Plot.app (lr J) ‹Plot x›), by 
                                                                     (suffices q0 : ∀ (i : NSA.Obj.El s.F.index), -(r i * Frame.mass s.F i) = (fun i => -r i) i * Frame.mass s.F i from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         let q3 := s.F.index
                                                                         have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Scale.legal_mul G q1) (Plot.app (lr q1) q4) :);
                                                                           (Plot.app q5 (Plot.app (@Frame.legal_mass G κ C V s.F q1) q4) :)
                                                                         have q8 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x =>
                                                                           Scale.instLawRWitnessInternalSpaceDyn G) (fun i => r i * Frame.mass s.F i) q7
                                                                         have q9 := @Frame.small G κ C V s.F
                                                                         have q10 := @Scale.small_hFinite _ _ q9
                                                                         let q11 := @HFinset.univ q3 q10
                                                                         have q12 := @testable_sub _ (HFinset.pred q11) (@Scale.Small.testable _ _ q9)
                                                                         have q13 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q12
                                                                         have q14 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q9)
                                                                         have q15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q11)) (fun i => r i * Frame.mass s.F i) q8
                                                                         have q21 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El q3) (q18 : Plot q17) => have q19 := (Plot.app (@Scale.legal_neg G q16) (Plot.app (lr q16) q18) :);
                                                                           (Plot.app (Plot.app (@Scale.legal_mul G q16) q19) (Plot.app (@Frame.legal_mass G κ C V s.F q16) q18) :)
                                                                         have q22 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x =>
                                                                           Scale.instLawRWitnessInternalSpaceDyn G) (fun i => -r i * Frame.mass s.F i) q21
                                                                         have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q11)) (fun i => -r i * Frame.mass s.F i) q22
                                                                         have q24 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportCount q3 q11)
                                                                         have q25 := @Scale.instIsStrictOrderedRingR G
                                                                         exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.neg _ q15) q23 True.intro q0)); intro; ring, ?_⟩
  intro i
  exact ⟨(e i).1.neg,(congrArg _ (e i).2).trans (Scale.res_neg ..).symm⟩

theorem Val.sub (h : s.Val a f) (k : s.Val b g) :
    s.Val (a-b) (fun x y => f x y - g x y) := by simp only [sub_eq_add_neg]; exact h.add k.neg

theorem Val.mul_r {c} (h : s.Val a f) (k : Scalar b c) :
    s.Val (a*b) (fun x y => f x y * c) := by
  obtain ⟨r,lr,rfl,e⟩ := h
  refine ⟨fun i => r i * b, by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (lr J) ‹Plot x›)) (legal_auto b J), by 
                                                                        (suffices q0 : ∀ (i : NSA.Obj.El s.F.index), r i * Frame.mass s.F i * b = (fun i => r i * b) i * Frame.mass s.F i from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            let q3 := s.F.index
                                                                            have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Scale.legal_mul G q1) (Plot.app (lr q1) q4) :);
                                                                              (Plot.app q5 (Plot.app (@Frame.legal_mass G κ C V s.F q1) q4) :)
                                                                            have q8 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x =>
                                                                              Scale.instLawRWitnessInternalSpaceDyn G) (fun i => r i * Frame.mass s.F i) q7
                                                                            have q9 := @Frame.small G κ C V s.F
                                                                            have q10 := @Scale.small_hFinite _ _ q9
                                                                            let q11 := @HFinset.univ q3 q10
                                                                            have q12 := @testable_sub _ (HFinset.pred q11) (@Scale.Small.testable _ _ q9)
                                                                            have q13 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q12
                                                                            have q14 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q9)
                                                                            have q15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q11)) (fun i => r i * Frame.mass s.F i) q8
                                                                            have q22 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El q3) (q18 : Plot q17) => have q19 := (Plot.app (@Scale.legal_mul G q16) (Plot.app
                                                                              (lr q16) q18) :); have q20 := (Plot.app q19 (@legal_auto _ _ _ (Scale.instAllLegalR G) b q16) :); (Plot.app (Plot.app (@Scale.legal_mul G q16) q20) (Plot.app
                                                                              (@Frame.legal_mass G κ C V s.F q16) q18) :)
                                                                            have q23 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x =>
                                                                              Scale.instLawRWitnessInternalSpaceDyn G) (fun i => r i * b * Frame.mass s.F i) q22
                                                                            have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q11)) (fun i => r i * b * Frame.mass s.F i) q23
                                                                            have q25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportCount q3 q11)
                                                                            have q26 := @Scale.instIsStrictOrderedRingR G
                                                                            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.mul_right _ b q15) q24 True.intro q0)); intro; ring, ?_⟩
  intro i
  exact ⟨(e i).1.mul k.1,(congrArg₂ _ (e i).2 k.2).trans (Scale.res_mul (e i).1 k.1).symm⟩

theorem Val.mul_l {c} (h : s.Val a f) (k : Scalar b c) :
    s.Val (b*a) (fun x y => c * f x y) := by simp only [mul_comm b a,mul_comm c]; exact h.mul_r k

theorem Val.div (h : s.Val a f) :
    s.Val (a/b) (fun x y => f x y / b.val) := by
  simp only [div_eq_mul_inv]
  exact h.mul_r (scalar_default _)

theorem goal_abs (h : s.Val a f) (k : s.Val b g) :
    s.Goal (|a| ≤ b) (fun x y => |f x y| ≤ g x y) :=
  fun p => abs_le.mpr ⟨le k.neg h (fun i hi => (abs_le.mp (p i hi)).1),
    le h k (fun i hi => (abs_le.mp (p i hi)).2)⟩

end Stage
end OAI.NumberTheory.RankCircuits.HX.Obj
