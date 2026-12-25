-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Apartment

/-!
# Lifting supermodular functions
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open HX NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Intersection first. -/
def Supermodular {α β : Type*} [Lattice α] [Add β] [LE β] (h : α → β) : Prop :=
  ∀ a b, h a + h b ≤ h (a ⊓ b) + h (a ⊔ b)

/-- Intersection first. -/
def Submodular {α β : Type*} [Lattice α] [Add β] [LE β] (h : α → β) : Prop :=
  ∀ a b, h (a ⊓ b) + h (a ⊔ b) ≤ h a + h b

namespace HX.Obj.Flag

variable (X Y : V.Flag) (h : V.Sub → G.R)

theorem lift_nonneg (k : ∀ a, 0 ≤ h a) (bot : h ⊥ = 0) (top : h ⊤ = 0)
    (l : Legal h) : 0 ≤ X.lift h := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), 0 ≤ h (X.cut t) - h (cut 0 t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @congrArg _ Prop _ _ (LE.le 0) (lift_layer X _ (fun (q1 : Probe) => l q1))
      have q5 := fun (q4 : Probe) => l q4
      have q7 := fun (q3 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal LE.le q3 (Piece.val 0 q3) ((density X h q5).val q3)) (q0 q3)
      exact Eq.mpr (id q2) (Piece.Layer.right q7)); intro t); rw [cut_zero]; split <;> simpa [bot,top] using k (X.cut t)

theorem lift_scale (a) (ma : G.Mod a) (l : Legal h) :
    (X.scale a ma).lift h = max (G.res a) 0 * X.lift h := by
  obtain ⟨_,x,o⟩ := X.ordered_frame
  rw [(o.scale a ma).lift (l := by exact fun I => l I) h,o.lift (l := by exact fun I => l I) h]
  (suffices q0 : (by rename_i qi1; exact (∀ (i : NSA.Obj.El qi1.index), Frame.Code.res (Frame.Code.scale x a ma) i * Frame.step qi1 h i = max (Scale.res G a) 0 * (Frame.Code.res x i * Frame.step qi1 h i)) : Prop) from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      let q3 := qi1.index
      have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@Frame.Code.legal_res G κ C V qi1 (scale X a ma) (Frame.Code.scale x a ma) q1 :); have q6 := (Plot.app (@Scale.legal_mul G q1)
        (Plot.app q5 q4) :); have q7 := (Plot.app (@Frame.legal_step G κ C V qi1 q1) (l q1) :); (Plot.app q6 (Plot.app q7 q4) :)
      have q9 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Frame.Code.res
        (Frame.Code.scale x a ma) i * Frame.step qi1 h i) q8
      have q10 := @Frame.small G κ C V qi1
      have q11 := @Scale.small_hFinite _ _ q10
      let q12 := @HFinset.univ q3 q11
      have q13 := @testable_sub _ (HFinset.pred q12) (@Scale.Small.testable _ _ q10)
      have q14 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q13
      have q15 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q10)
      have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q12)) (fun i => Frame.Code.res (Frame.Code.scale x a ma) i * Frame.step qi1 h i) q9
      have q23 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El q3) (q19 : Plot q18) => have q20 := (Plot.app (@Frame.Code.legal_res G κ C V qi1 X x q17) q19 :); have q21 := (Plot.app (@Frame.legal_step G κ C V qi1 q17)
        (l q17) :); (Plot.app (Plot.app (@Scale.legal_mul G q17) q20) (Plot.app q21 q19) :)
      have q24 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
        Frame.Code.res x i * Frame.step qi1 h i) q23
      have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q12)) (fun i => Frame.Code.res x i * Frame.step qi1 h i) q24
      have q26 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ (@instSupportCount q3 q12)
      have q27 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q16 (Sums.mul_left _ (max (Scale.res G a) 0) q25) True.intro q0))
  intro; rw [Frame.Code.res_scale,mul_assoc]

theorem lift_shift (a) (ma : G.Mod a) (l : Legal h) :
    (X.shift a ma).lift h = X.lift h + G.res a * (h ⊤ - h ⊥) := by
  obtain ⟨F,x,o⟩ := X.ordered_frame
  rw [(o.shift a ma).lift (l := by exact fun I => l I) h,o.lift (l := by exact fun I => l I) h,← F.sum_step (l := by exact fun I => l I) h]
  (suffices q0 : ∀ (i : NSA.Obj.El F.index), Frame.Code.res (Frame.Code.shift x a ma) i * Frame.step F h i = Frame.Code.res x i * Frame.step F h i + Scale.res G a * Frame.step F h i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := F.index
      have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@Frame.Code.legal_res G κ C V F (shift X a ma) (Frame.Code.shift x a ma) q1 :); have q6 := (Plot.app (@Scale.legal_mul G q1)
        (Plot.app q5 q4) :); have q7 := (Plot.app (Plot.app (@Frame.legal_step G κ C V F q1) (l q1)) q4 :); (Plot.app q6 q7 :)
      let q9 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q10 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Frame.Code.res
        (Frame.Code.shift x a ma) i * Frame.step F h i) q8
      have q11 := @Frame.small G κ C V F
      have q12 := @Scale.small_hFinite _ _ q11
      let q13 := @HMeasure.count q3 (@HFinset.univ q3 q12)
      have q14 := @testable_sub _ (@HFinset.pred q3 (@HFinset.univ q3 q12)) (@Scale.Small.testable _ _ q11)
      have q15 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q14
      have q16 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q11)
      have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q13) (fun i => Frame.Code.res (Frame.Code.shift x a ma) i * Frame.step F h i) q10
      have q24 := fun (q18 : Probe) (q19 : NSA.Obj.El q18.obj → NSA.Obj.El q3) (q20 : Plot q19) => have q21 := (Plot.app (@Frame.Code.legal_res G κ C V F X x q18) q20 :); have q22 := (Plot.app (@Frame.legal_step G κ C V F q18) (l q18) :);
        (Plot.app (Plot.app (@Scale.legal_mul G q18) q21) (Plot.app q22 q20) :)
      have q25 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Frame.Code.res x i * Frame.step F h i) q24
      have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q13) (fun i => Frame.Code.res x i * Frame.step F h i) q25
      have q31 := fun (q27 : Probe) (q28 : NSA.Obj.El q27.obj → NSA.Obj.El q3) (q29 : Plot q28) => have q30 := (Plot.app (@Frame.legal_step G κ C V F q27) (l q27) :); (Plot.app q30 q29 :)
      have q32 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Frame.step F h i) q31
      have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q13) (fun i => Frame.step F h i) q32
      have q34 := Sums.add _ q26 (Sums.mul_left _ (Scale.res G a) q33)
      have q35 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ (@instSupportCount q3 (@HFinset.univ q3 q12))
      have q36 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q17 q34 True.intro q0))
  intro; rw [Frame.Code.res_shift,add_mul]

@[simp] theorem tr_shift (a ma) :
    (X.shift a ma).tr = X.tr + G.res a * V.dim := by
  rw [tr,X.lift_shift (l := by exact fun I => Plot.app (Sub.legal_dim I) (legal_auto V I)) Sub.dim a ma,Sub.dim_bot,sub_zero]
  rfl

@[simp] theorem tr_scale (a ma) : (X.scale a ma).tr = max (G.res a) 0 * X.tr :=
  X.lift_scale (l := by exact fun I => Plot.app (Sub.legal_dim I) (legal_auto V I)) Sub.dim a ma

@[simp] theorem tr_add : (X + Y).tr = X.tr + Y.tr := by
  obtain ⟨_,x,y,_⟩ := X.frame Y
  rw [(x.add y).tr,x.tr,y.tr]
  (suffices q0 : (by rename_i qi1 _; exact (∀ (i : NSA.Obj.El qi1.index), Frame.Code.res (Frame.Code.add x y) i * Frame.mass qi1 i = Frame.Code.res x i * Frame.mass qi1 i + Frame.Code.res y i * Frame.mass qi1 i) : Prop) from (by
      rename_i qi1 _
      set_option backward.isDefEq.respectTransparency false in
      let q3 := qi1.index
      have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@Frame.Code.legal_res G κ C V qi1 (X + Y) (Frame.Code.add x y) q1 :); have q6 := (Plot.app (@Scale.legal_mul G q1) (Plot.app q5 q4) :);
        (Plot.app q6 (Plot.app (@Frame.legal_mass G κ C V qi1 q1) q4) :)
      let q9 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q10 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Frame.Code.res
        (Frame.Code.add x y) i * Frame.mass qi1 i) q8
      have q11 := @Frame.small G κ C V qi1
      have q12 := @Scale.small_hFinite _ _ q11
      let q13 := @HMeasure.count q3 (@HFinset.univ q3 q12)
      have q14 := @testable_sub _ (@HFinset.pred q3 (@HFinset.univ q3 q12)) (@Scale.Small.testable _ _ q11)
      have q15 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q14
      have q16 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q11)
      have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q13) (fun i => Frame.Code.res (Frame.Code.add x y) i * Frame.mass qi1 i) q10
      have q23 := fun (q18 : Probe) (q19 : NSA.Obj.El q18.obj → NSA.Obj.El q3) (q20 : Plot q19) => have q21 := (Plot.app (@Frame.Code.legal_res G κ C V qi1 X x q18) q20 :); (Plot.app (Plot.app (@Scale.legal_mul G q18) q21) (Plot.app
        (@Frame.legal_mass G κ C V qi1 q18) q20) :)
      have q24 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Frame.Code.res x i * Frame.mass qi1 i) q23
      have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q13) (fun i => Frame.Code.res x i * Frame.mass qi1 i) q24
      have q31 := fun (q26 : Probe) (q27 : NSA.Obj.El q26.obj → NSA.Obj.El q3) (q28 : Plot q27) => have q29 := (Plot.app (@Frame.Code.legal_res G κ C V qi1 Y y q26) q28 :); (Plot.app (Plot.app (@Scale.legal_mul G q26) q29) (Plot.app
        (@Frame.legal_mass G κ C V qi1 q26) q28) :)
      have q32 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Frame.Code.res y i * Frame.mass qi1 i) q31
      have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q13) (fun i => Frame.Code.res y i * Frame.mass qi1 i) q32
      have q34 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ (@instSupportCount q3 (@HFinset.univ q3 q12))
      have q35 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q17 (Sums.add _ q25 q33) True.intro q0))
  intro; rw [Frame.Code.res_add,add_mul]

end HX.Obj.Flag

variable {h : V.Sub → G.R}

theorem Submodular.neg (s : Submodular h) : Supermodular (fun a => -h a) :=
  fun a b => by linarith [s a b]
theorem Supermodular.neg (s : Supermodular h) : Submodular (fun a => -h a) :=
  fun a b => by linarith [s a b]

theorem Supermodular.lift (s : Supermodular h) (l : Legal h) :
    Supermodular (fun X : V.Flag => X.lift h) := by
  intro X Y; (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @LE.le (Scale.R G) _ (h (X.cut t) - h (Obj.Flag.cut 0 t) + (h (Y.cut t) - h (Obj.Flag.cut 0 t))) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G)
                (Scale.R G) _ (@h (@Obj.Flag.cut G κ C V (@min (Obj.Flag V) SemilatticeInf.toMin X Y) t)) (h (Obj.Flag.cut 0 t))) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@h (@Obj.Flag.cut G κ C V (@max
                (Obj.Flag V) SemilatticeSup.toMax X Y) t)) (h (Obj.Flag.cut 0 t)))) from (by
                 set_option backward.isDefEq.respectTransparency false in
                 have q2 := Obj.Flag.lift_layer X _ (fun (q1 : Probe) => l q1)
                 have q3 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd q2
                 have q4 := Obj.Flag.lift_layer Y _ (fun (q1 : Probe) => l q1)
                 have q6 := fun (q5 : Probe) => l q5
                 have q7 := @Piece.integral_add G (Obj.Flag.density X h q6) (Obj.Flag.density Y h q6)
                 have q8 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (Eq.trans (congr q3 q4) (Eq.symm q7))
                 have q9 := @Piece.integral_add G (Obj.Flag.density (X ⊓ Y) h q6) (Obj.Flag.density (X ⊔ Y) h q6)
                 have q10 := Eq.trans (@congr _ _ _ _ _ _ (@congrArg _ _ _ _ _ (@Obj.Flag.lift_layer G κ C V _ h q6)) (@Obj.Flag.lift_layer G κ C V _ h q6)) (Eq.symm q9)
                 have q13 := fun (q11 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal LE.le q11 ((Obj.Flag.density X h q6 + Obj.Flag.density Y h q6).val q11) ((Obj.Flag.density (X ⊓ Y) h q6 + Obj.Flag.density (X ⊔ Y) h q6).val q11))
                   (q0 q11)
                 exact Eq.mpr (id (congr q8 q10)) (Piece.Layer.both q13)); intro t); simp only [Obj.Flag.cut_inf,Obj.Flag.cut_sup]
  linarith [s (X.cut t) (Y.cut t)]

theorem Submodular.lift (s : Submodular h) (l : Legal h) :
    Submodular (fun X : V.Flag => X.lift h) := by
  intro X Y; (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @LE.le (Scale.R G) _ (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@h (@Obj.Flag.cut G κ C V (@min
                (Obj.Flag V) SemilatticeInf.toMin X Y) t)) (h (Obj.Flag.cut 0 t))) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@h (@Obj.Flag.cut G κ C V (@max (Obj.Flag V) SemilatticeSup.toMax X Y) t)) (h (Obj.Flag.cut 0 t)))) (h
                (X.cut t) - h (Obj.Flag.cut 0 t) + (h (Y.cut t) - h (Obj.Flag.cut 0 t))) from (by
                 set_option backward.isDefEq.respectTransparency false in
                 have q2 := Obj.Flag.lift_layer (X ⊓ Y) _ (fun (q1 : Probe) => l q1)
                 have q3 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd q2
                 have q4 := Obj.Flag.lift_layer (X ⊔ Y) _ (fun (q1 : Probe) => l q1)
                 have q6 := fun (q5 : Probe) => l q5
                 have q7 := @Piece.integral_add G (Obj.Flag.density (X ⊓ Y) h q6) (Obj.Flag.density (X ⊔ Y) h q6)
                 have q8 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (Eq.trans (congr q3 q4) (Eq.symm q7))
                 have q9 := @Piece.integral_add G (Obj.Flag.density X h q6) (Obj.Flag.density Y h q6)
                 have q10 := Eq.trans (@congr _ _ _ _ _ _ (@congrArg _ _ _ _ _ (@Obj.Flag.lift_layer G κ C V X h q6)) (@Obj.Flag.lift_layer G κ C V Y h q6)) (Eq.symm q9)
                 have q13 := fun (q11 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal LE.le q11 ((Obj.Flag.density (X ⊓ Y) h q6 + Obj.Flag.density (X ⊔ Y) h q6).val q11) ((Obj.Flag.density X h q6 + Obj.Flag.density Y h q6).val q11))
                   (q0 q11)
                 exact Eq.mpr (id (congr q8 q10)) (Piece.Layer.both q13)); intro t); simp only [Obj.Flag.cut_inf,Obj.Flag.cut_sup]
  linarith [s (X.cut t) (Y.cut t)]

theorem Supermodular.defect (s : Supermodular h) (F : V.Frame) (a)
    (l : Legal h) : 0 ≤ F.defect h a := by
  unfold Obj.Frame.defect; (suffices q0 : ∀ (i : NSA.Obj.El F.index), 0 ≤ Obj.Frame.gap h (F.pre i) (F.post i ⊓ a) from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q1 := @Obj.Frame.small G κ C V F
                               have q2 := @Scale.small_hFinite _ _ q1
                               let q3 := @HFinset.univ F.index q2
                               have q4 := @testable_sub _ (HFinset.pred q3) (@Scale.Small.testable _ _ q1)
                               have q5 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q4
                               have q6 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q1)
                               have q7 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El F.index) Scale.sum (instSummatorRElReval (HMeasure.count q3))
                               have q16 := fun (q8 : Probe) (q9 : NSA.Obj.El q8.obj → NSA.Obj.El F.index) (q10 : Plot q9) => have q11 := (Plot.app (@Obj.Frame.legal_gap G κ C q8) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q8) :);
                                 have q12 := (Plot.app (Plot.app q11 (l q8)) (Plot.app (@Obj.Frame.legal_pre G κ C V F q8) q10) :); have q13 := (Plot.app (@Obj.Sub.legal_inf G κ C q8) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q8) :);
                                 have q14 := (Plot.app (@Obj.Frame.legal_post G κ C V F q8) q10 :); have q15 := (@legal_auto _ _ _ (@Obj.Sub.instAllLegal G κ C V) a q8 :); (Plot.app q12 (Plot.app (Plot.app q13 q14) q15) :)
                               have q17 := @legal_fun (NSA.Obj.El F.index) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn F.index) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                 (fun i => Obj.Frame.gap h (F.pre i) (F.post i ⊓ a)) q16
                               have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El F.index) Scale.sum (instSummatorRElReval (HMeasure.count q3)) (fun i => Obj.Frame.gap h (F.pre i) (F.post i ⊓ a)) q17
                               have q19 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q5 q6 _ (@instSupportCount F.index q3)
                               have q20 := @Scale.instIsStrictOrderedRingR G
                               exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q7 q18 True.intro q0))
  intro i; unfold Obj.Frame.gap
  linarith [s (F.pre i) (F.post i ⊓ a)]

theorem Supermodular.lift_add (s : Supermodular h) (X Y : V.Flag)
    (l : Legal h) :
    X.lift h + Y.lift h ≤ (X+Y).lift h := by
  obtain ⟨F,x,y,o⟩ := X.frame Y
  have p (Z : V.Flag) : 0 ≤ Z.lift (F.defect h) :=
    Z.lift_nonneg (l := by exact fun I => Plot.app (Obj.Frame.legal_defect F I) (l I)) _ (fun a => s.defect (l := by exact fun I => l I) F a) (F.defect_bot (l := by exact fun I => l I) h) (F.defect_top (l := by exact fun I => l I) h)
  rw [x.lift_add (l := by exact fun I => l I) y o h]; linarith [p X,p Y]

theorem Submodular.lift_add (s : Submodular h) (X Y : V.Flag)
    (l : Legal h) :
    (X+Y).lift h ≤ X.lift h + Y.lift h := by
  simpa only [Obj.Flag.lift_neg _ _ l,← neg_add,neg_le_neg_iff] using s.neg.lift_add (l := by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_neg J) (Plot.app (l J) ‹Plot x›)) X Y

set_option maxHeartbeats 4000000 in
theorem Supermodular.lift_seg (s : Supermodular h) (X Y : V.Flag) {t : ℝˢ}
    (lo : 0 ≤ t) (hi : t ≤ 1) (l : Legal h) :
    (1 - G.res t) * X.lift h + G.res t * Y.lift h ≤ (X.seg Y t).lift h := by
  unfold Obj.Flag.seg
  refine le_trans ?_ (s.lift_add (l := by exact fun I => l I) _ _)
  rw [X.lift_scale (l := by exact fun I => l I) h _ _,Y.lift_scale (l := by exact fun I => l I) h _ _,max_eq_left lo,min_eq_left hi,
    show max (G.res (1-t)) 0 = 1-G.res t by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := 1 - t
                                             let q3 := Scale.res G q2
                                             let q4 := 1 - Scale.res G t
                                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                             let q8 := Tropic.Step.one q7
                                             have q13 := fun (q11 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
                                             let q15 := Tropic.Step.two q7
                                             let q16 := t - Scale.R.val (Scale.res G t)
                                             let q17 := Scale.R.val q3
                                             let q18 := @max (NSA.Obj.El (fixed ℝ)) _ q17 (@Scale.R.val G 0)
                                             let q19 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G t))
                                             let q20 := Tropic.Op.sub q7 q18 q19
                                             let q21 := q2 - q17
                                             let q22 := Tropic.Op.sub q7 q18 q17
                                             let q23 := Tropic.Step.zero q7
                                             let q24 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q16) (Tropic.fork q7 1 (fun h => q8) fun h => q20)) (Tropic.fork q7 4
                                                                                (Tropic.fork q7 3 (fun h => q19) fun h => Tropic.Op.sub q7 t q8) (Tropic.fork q7 5 (fun h => t) fun h => q2))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h =>
                                               q21) (Tropic.fork q7 8 (fun h => q22) fun h => q17)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q18) fun h => Scale.R.val (Scale.res G t)) (Tropic.fork q7 12 (fun h =>
                                               Tropic.Op.sub q7 q18 q23) fun h => q23))) }
                                             have q26 := Tropic.spot_intro q7 q24 4 (Tropic.Op.sub q7 t q8) 23 rfl rfl
                                             have q27 := @Iff.mp (t ≤ 1) (Tropic.Good q7 true true (Tropic.Op.sub q7 t q8)) (Tropic.Op.leSub q7 t q8) hi
                                             have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 t 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl)
                                               (Tropic.Op.subRow q7 q8 t)
                                             have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q19 _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 11 _ 23 rfl rfl) q8 _
                                               (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) (@Tropic.Op.subRow q7 q8 _))) _ q40
                                             have q42 := Tropic.Lin.rzPlus _ _ _ q41 _ (@Tropic.Lin.rzPlus q7 q24 _ (@Tropic.Lin.radd q7 q24 q21 _ (@Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q17 _
                                               (@Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) (@Tropic.Op.subRow q7 q2 q17)) _ (@Tropic.Lin.radd q7 q24 q16 _
                                               (@Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 11 _ 23 rfl rfl) t _ (Tropic.spot_intro q7 q24 5 t 23 rfl rfl) (@Tropic.Op.subRow q7 t _)))
                                             have q62 := Tropic.Lin.radd _ _ _ _ q26 _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 t 23 rfl rfl) (Tropic.Op.subRow q7 t q8)
                                             have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q22 _ (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) q17 _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q18 _
                                               (@Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (@Tropic.Op.subRow q7 q18 q17))) _ q62
                                             have q64 := Tropic.Lin.rzPlus _ _ _ q63 _ (@Tropic.Lin.rzPlus q7 q24 _ q40 _ (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q17 _
                                               (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) (@Tropic.Op.subRow q7 q2 q17)))
                                             have q66 := Tropic.Lin.ofGood _ _ false q18 true _ _ (Tropic.spot_intro q7 q24 13 q23 23 rfl rfl) rfl
                                             have q68 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl)
                                               (Tropic.Op.subRow q7 q18 q17)
                                             have q69 := Tropic.spot_intro q7 q24 11 (Scale.R.val (Scale.res G t)) 23 rfl rfl
                                             have q70 := Tropic.Op.subRow q7 q8 (Scale.R.val (Scale.res G t))
                                             have q71 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) _ _ q69 _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q70
                                             have q72 := Tropic.Lin.rzPlus _ _ _ q71 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q20 _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) q19 _
                                               (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q18 _ (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (@Tropic.Op.subRow q7 q18 q19)))
                                             have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q17 _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q2 _
                                               (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) (@Tropic.Op.subRow q7 q2 q17))) _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q16 _ (@Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) _ _ q69 t _
                                               (Tropic.spot_intro q7 q24 5 t 23 rfl rfl) (@Tropic.Op.subRow q7 t _)))
                                             have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ q40) _ q73
                                             have q75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q68 _ q72) _ q74
                                             let q84 := Scale.R.val (max q3 0)
                                             have q121 := Tropic.Lin.rzPlus _ _ _ q62 _ (@Tropic.Lin.rzPlus q7 q24 _ q40 _ (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q17 _
                                               (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) (@Tropic.Op.subRow q7 q2 q17)))
                                             have q134 := Tropic.Lin.ofZero _ _ false q20 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q20 _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) q19 _
                                               (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q18 _ (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (@Tropic.Op.subRow q7 q18 q19)))
                                             have q161 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) 23 rfl rfl
                                             have q236 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap
                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1))) 23 rfl rfl
                                             have q268 := fun (q1 : ¬max q3 0 = q4) => have q81 := (fun (q79 : Tropic.Good q7 false false q20) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q4) (@Iff.mpr _ _ (@Tropic.Op.eqSub q7 q18 q19) q79)) :);
                                               have q85 := (fun (q83 : q84 = Scale.R.val q4) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q4) q83) :); have q86 := (Tropic.Op.impApp _ _ (@Scale.R.gap G _ q4) (Iff.mpr (@Iff.refl _) q85) :);
                                               have q88 := (fun (q82 : ¬Tropic.Cmp q7 (Scale.v G) q8 q20) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q84 - Scale.R.val q4)) (@Iff.refl _) q86 (@Iff.mpr _ _ (@Iff.refl _) q82) :);
                                               have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) (Classical.byContradiction q88) q13 (Tropic.Mag.rootMark q7
                                               (Scale.v G)) :); have q163 := (fun (q9 : ¬Tropic.Good q7 false false t) => have q31 := (fun (q30 : Tropic.Good q7 true true t) => q9 (Tropic.Step.sign_zero q7 t lo q30) :); have q33 := (fun
                                               (q14 : ¬Tropic.Cmp q7 q15 t q8) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q14 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 23 1))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ t _ _ _ q26 q27) :); have q29 := (Tropic.Lin.plus _ _ _ _ _
                                               (@Tropic.Lin.ofZero q7 _ _ t _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 4 _ 23 rfl rfl) q8 _ (@Tropic.spot_intro q7 _ 1 q8 23 rfl rfl) t _ (@Tropic.spot_intro q7 _ 5 t 23 rfl rfl)
                                               (@Tropic.Op.subRow q7 t q8))) _ q28 :); (Tropic.Lin.finish q7 q24 true t true (Tropic.Pack.spot (Nat.pow 23 5)) (@Tropic.spot_intro q7 _ 5 t 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) q29 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q31 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q7 q24 5 t 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) (Classical.byContradiction q33) q9 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q36 := (fun
                                               (q10 : ¬Tropic.Cmp q7 (Scale.v G) t q8) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 t 23 rfl rfl) q10 q13 _ q34
                                               (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :); have q37 := (Tropic.Op.impApp _ _ (@Scale.res_approx G t) (Classical.byContradiction q36) :); have q38 := (@Iff.mp _
                                               (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q37 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 t 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl)
                                               (Classical.byContradiction q36) q9 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q58 := (fun (q44 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q49 := (fun (q47 : Tropic.Cmp q7 q15 q2 q8) =>
                                               Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q24 _ _ q8 _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) q44 q13 _
                                               (@Tropic.Mag.weak q7 q24 _ q15 q2 _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q47 (@Tropic.Step.cmp_z q7 _ q2 q8 q44) (Tropic.Mag.twoMark q7
                                               (Scale.v G))) (@Tropic.checked q7 q24 _ 23 rfl rfl)) :); have q50 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q49 :); have q55 := (fun
                                               (q46 : ¬Tropic.Cmp q7 q15 q2 t) => have q51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 5 t 23 rfl rfl) q46 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 23 1))) q50 (Tropic.Pack.spot (Nat.pow 23 5)) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q2 _
                                               (@Tropic.Lin.rzNeg q7 q24 _ q40)) _ q52 :); (Tropic.Lin.finish q7 q24 false q2 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.spot (Nat.pow 23 5)))) q53 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q44) :) :);
                                               have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 t 23 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q44)
                                               (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) q44 q13 _
                                               (Tropic.Mag.plus _ _ _ _ q45 _ q56) (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                                               (Classical.byContradiction q58) :); have q60 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q21) (@Iff.refl _) q59 :); have q92 := (fun (q78 : Tropic.Cmp q7 q15 q20 q21) =>
                                               have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q78 q81 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
                                               have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q60 (Tropic.Step.cmp_link _ _ _ _ q78 q81) _
                                               (Tropic.Mag.plus _ _ _ _ q89 _ q90) (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :) :); have q93 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                               (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q92 :); have q96 := (fun (q94 : Tropic.Cmp q7 q15 q20 q16) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q24 _ _ q16 _
                                               (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q38 (@Tropic.Step.cmp_link q7 q15 q20 q16 q94 q81) _ (@Tropic.Mag.plus q7 q24 _ _ q89 _
                                               (@Tropic.Mag.weak q7 q24 _ q15 q20 _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) q16 _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q94 q81 (Tropic.Mag.twoMark q7 (Scale.v G))))
                                               (@Tropic.checked q7 q24 _ 23 rfl rfl)) :); have q97 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.spot (Nat.pow 23 7)) q93 (Tropic.Pack.spot (Nat.pow 23 0)) q97 :); have q100 := (fun (q67 : Tropic.Good q7 false false q22) => have q76 := (Tropic.Lin.ofGood _ _ false q20 true _ _
                                               (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) q67 :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q20 _ q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q76 :);
                                               (Tropic.Lin.finish q7 q24 false q20 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0))))
                                               (Tropic.Lin.plus _ _ _ _ _ q77 _ q98) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q81 :) :); have q101 := (Tropic.Lin.ofGood _ _ false q18 true _ _ (@Tropic.spot_intro q7 q24 12 _ 23 rfl rfl)
                                               (Tropic.Op.maxComp q7 q17 q23 q100) :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q66 (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 12))) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q18 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 12 _ 23 rfl rfl) q23 _
                                               (@Tropic.spot_intro q7 q24 13 q23 23 rfl rfl) q18 _ (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (@Tropic.Op.subRow q7 q18 q23))) _ q102 :); have q105 := (fun
                                               (q65 : ¬Tropic.Good q7 false false q18) => Tropic.Lin.finish q7 q24 false q18 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) q103 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q65 :);
                                               have q106 := (Tropic.Step.of_zero q7 q18 true (Classical.byContradiction q105) :); have q107 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) q106 :);
                                               have q108 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q107 :); have q116 := (fun
                                               (q111 : Tropic.Good q7 true true q22) => have q112 := (Tropic.Step.sign_zero _ q22 (Tropic.Op.maxX q7 q17 q23) q111 :); have q113 := (Tropic.Lin.ofGood _ _ false q20 true _ _
                                               (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) q112 :); have q114 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q20 _ q75) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 8))) q113 :); (Tropic.Lin.finish q7 q24 false q20 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 11)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
                                               (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q114 _ q98) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q81 :) :); have q118 := (fun (q61 : ¬Tropic.Promo q7 true q22 q21) =>
                                               have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q61 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))
                                               (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q26 q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q109 :); (Tropic.Lin.finish q7 q24 true q22 true (Tropic.Pack.spot (Nat.pow 23 8))
                                               (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
                                               (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
                                               (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q110) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q116 :) :); have q119 := (Tropic.Step.promo_cmp _ _ _ _
                                               (Classical.byContradiction q118) :); have q127 := (fun (q125 : ¬Tropic.Promo q7 false q22 q17) => Tropic.Lin.finish q7 q24 true q22 true (Tropic.Pack.spot (Nat.pow 23 8))
                                               (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))
                                               (@Tropic.Lin.plus q7 q24 _ q22 _ (@Tropic.Lin.ofZero q7 q24 _ q22 _ (@Tropic.Lin.rzNeg q7 q24 _ q68)) _ (@Tropic.Lin.plus q7 q24 _ q22 _ (@Tropic.Lin.ofNotPromo q7 q24 q22 _ q17 _
                                               (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q125) _ q107)) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q116 :); have q128 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q127) :);
                                               have q130 := (fun (q120 : ¬Tropic.Cmp q7 q15 q17 q21) => have q122 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q120 :);
                                               have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q26 q27) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 7))) q122 :); have q124 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q121) _ q123 :); (Tropic.Lin.finish q7 q24 true q17 false (Tropic.Pack.spot (Nat.pow 23 9))
                                               (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) q124 0
                                               (@Tropic.checked q7 q24 _ 23 rfl rfl) q128 :) :); have q131 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) (Classical.byContradiction q130) (Tropic.Step.cmp_link _ q15 _ _ q131 q100) (Tropic.Mag.twoMark q7
                                               (Scale.v G)) :); have q137 := (fun (q135 : Tropic.Cmp q7 q15 q20 q18) => Tropic.Step.cmp_link _ _ _ _ q135 q81 (Classical.byContradiction q105) :);
                                               have q138 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) q137 :); have q142 := (fun (q133 : ¬Tropic.Cmp q7 q15 q20 q19) =>
                                               have q139 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q133 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 10))) q138 (Tropic.Pack.spot (Nat.pow 23 3)) q139 :); (Tropic.Lin.finish q7 q24 false q20 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl)
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q140) 0
                                               (@Tropic.checked q7 q24 _ 23 rfl rfl) q81 :) :); have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl)
                                               (Classical.byContradiction q142) q81 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q144 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q142) q81 :); have q148 := (fun
                                               (q43 : Tropic.Cmp q7 q15 q19 q17) => have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q43 q144
                                               (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q146 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q89 _ q132) _ (Tropic.Mag.plus _ _ _ _ q143 _ q145) :);
                                               have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q60 (Tropic.Step.cmp_link _ q15 _ _ q119 q100) _ q146
                                               (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :) :); have q149 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q148 :);
                                               have q150 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q19 _ q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q149 :); have q153 := (fun
                                               (q151 : Tropic.Cmp q7 q15 q19 q21) => have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q60
                                               (Tropic.Step.cmp_link _ q15 _ _ q119 q100) _ (@Tropic.Mag.plus q7 q24 _ _ q89 _ (@Tropic.Mag.plus q7 q24 _ _ q143 _ (@Tropic.Mag.weak q7 q24 _ q15 q19 _
                                               (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q151 q144 (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q24 _ 23 rfl rfl) :);
                                               (Tropic.Mag.finish _ _ q152 :) :); have q154 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q153 :); have q158 := (fun
                                               (q39 : ¬Tropic.Cmp q7 q15 q19 q16) => have q155 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q39 :); have q156 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q155 :); (Tropic.Lin.finish q7 q24 false q19 true (Tropic.Pack.spot
                                               (Nat.pow 23 3)) (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                                               (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                               (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q150 _ q156) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q144 :) :);
                                               have q159 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q158) q144 :); have q160 := (Tropic.Mag.plus _ _ _ _ q89 _ (@Tropic.Mag.plus q7 q24 _ _
                                               (@Tropic.Mag.weak q7 q24 _ q15 q19 _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q16 _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) (Classical.byContradiction q158) q144 (Tropic.Mag.twoMark q7
                                               (Scale.v G))) _ q143) :); have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q38 q159 _ q160 q161 :);
                                               (Tropic.Mag.finish _ _ q162 :) :); have q165 := (fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) t q8) => Tropic.Step.cmp_z _ _ _ _ q5 (Classical.byContradiction q163) :);
                                               have q166 := (Tropic.Op.impApp _ _ (@Scale.res_approx G t) (Classical.byContradiction q165) :); have q167 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q166 :);
                                               have q177 := (fun (q175 : Tropic.Cmp q7 q15 q8 t) => Tropic.Step.cmp_link _ _ _ _ q175 q13 (Classical.byContradiction q163) :); have q178 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q7 q24 5 t 23 rfl rfl) q177 :); have q183 := (fun (q174 : ¬Tropic.Promo q7 true q8 q2) => have q179 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                               (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) q174 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q178 (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 6))) q179 :); have q181 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q8 _ q40) _ q180 :); (Tropic.Lin.finish q7 q24 true q8 true (Tropic.Pack.spot (Nat.pow 23 1))
                                               (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) q181 0
                                               (@Tropic.checked q7 q24 _ 23 rfl rfl) (Tropic.Step.pos_one q7) :) :); have q184 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q183) :); have q186 := (fun
                                               (q173 : Tropic.Cmp q7 q15 q2 t) => Tropic.Step.cmp_link _ _ _ _ q173 (Tropic.Step.cmp_link _ q15 _ _ q184 q13) (Classical.byContradiction q163) :);
                                               have q187 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 5 t 23 rfl rfl) q186 :); have q191 := (fun (q171 : ¬Tropic.Cmp q7 q15 q2 q8) =>
                                               have q172 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q171 :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 1))) q172 (Tropic.Pack.spot (Nat.pow 23 5)) q187 :); have q189 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q2 _ (@Tropic.Lin.rzNeg q7 q24 _ q40)) _ q188 :);
                                               (Tropic.Lin.finish q7 q24 false q2 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 1))) (Tropic.Pack.spot (Nat.pow 23 5)))) q189 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) (Tropic.Step.cmp_link _ q15 _ _ q184 q13) :) :); have q192 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) (Classical.byContradiction q191) (Tropic.Step.cmp_link _ q15 _ _ q184 q13) (Tropic.Mag.twoMark q7
                                               (Scale.v G)) :); have q194 := (fun (q170 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) _ _
                                               (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) q170 q13 _ q192 (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q193 :) :); have q195 := (Tropic.Op.impApp _ _
                                               (@Scale.res_approx G q2) (Classical.byContradiction q194) :); have q196 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q21) (@Iff.refl _) q195 :); have q204 := (fun
                                               (q202 : Tropic.Cmp q7 q15 q20 q21) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q24 _ _ q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q8 _
                                               (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q196 (@Tropic.Step.cmp_link q7 q15 q20 q21 q202 q81) _ (@Tropic.Mag.plus q7 q24 _ _ q89 _ (@Tropic.Mag.weak q7 q24 _ q15 q20 _
                                               (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q202 q81 (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q24 _ 23 rfl rfl)) :);
                                               have q205 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q204 :); have q208 := (fun (q206 : Tropic.Cmp q7 q15 q20 q16) => Tropic.Mag.finish _ _
                                               (@Tropic.Mag.forceOut q7 q24 _ _ q16 _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q167 (@Tropic.Step.cmp_link q7 q15 q20 q16 q206 q81) _
                                               (@Tropic.Mag.plus q7 q24 _ _ q89 _ (@Tropic.Mag.weak q7 q24 _ q15 q20 _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) q16 _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q206 q81
                                               (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q24 _ 23 rfl rfl)) :); have q209 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q208 :);
                                               have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q205 (Tropic.Pack.spot (Nat.pow 23 0)) q209 :); have q214 := (fun (q201 : Tropic.Good q7 false false q22) =>
                                               have q211 := (Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) q201 :); have q212 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q20 _ q75)
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q211 :); (Tropic.Lin.finish q7 q24 false q20 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl)
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 11)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
                                               (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                                               (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                               (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q212 _ q210) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q81 :) :);
                                               have q215 := (Tropic.Lin.ofGood _ _ false q18 true _ _ (@Tropic.spot_intro q7 q24 12 _ 23 rfl rfl) (Tropic.Op.maxComp q7 q17 q23 q214) :); have q216 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q215 :); have q217 := (Tropic.Lin.plus _ _ _ _ _
                                               (@Tropic.Lin.ofZero q7 q24 _ q18 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 12 _ 23 rfl rfl) q23 _ (Tropic.spot_intro q7 q24 13 q23 23 rfl rfl) q18 _
                                               (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (@Tropic.Op.subRow q7 q18 q23))) _ q216 :); have q219 := (fun (q200 : ¬Tropic.Good q7 false false q18) => Tropic.Lin.finish q7 q24 false q18 true
                                               (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
                                               (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 12))))) q217 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q200 :); have q220 := (Tropic.Step.of_zero q7 q18 true (Classical.byContradiction q219) :);
                                               have q221 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) q220 :); have q229 := (fun (q224 : Tropic.Good q7 true true q22) =>
                                               have q225 := (Tropic.Step.sign_zero _ q22 (Tropic.Op.maxX q7 q17 q23) q224 :); have q226 := (Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) q225 :);
                                               have q227 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q20 _ q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q226 :); (Tropic.Lin.finish q7 q24 false q20 true
                                               (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q227 _ q210) 0
                                               (@Tropic.checked q7 q24 _ 23 rfl rfl) q81 :) :); have q231 := (fun (q198 : ¬Tropic.Promo q7 false q22 q17) => have q199 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                               (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q198 :); have q222 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q199 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q221 :);
                                               have q223 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q22 _ (@Tropic.Lin.rzNeg q7 q24 _ q68)) _ q222 :); (Tropic.Lin.finish q7 q24 true q22 true (Tropic.Pack.spot (Nat.pow 23 8))
                                               (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) q223 0
                                               (@Tropic.checked q7 q24 _ 23 rfl rfl) q229 :) :); have q232 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q231) :); have q238 := (fun (q197 : ¬Tropic.Cmp q7 q15 q17 q21) =>
                                               have q233 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q197 :); have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q26 q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q233 :); have q235 := (Tropic.Lin.plus _ _ _ _ _
                                               (Tropic.Lin.ofZero _ _ true q17 _ q121) _ q234 :); (Tropic.Lin.finish q7 q24 true q17 false (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) q235 0 q236 q232 :) :); have q239 := (Tropic.Step.promo_cmp _ _ _ _
                                               (Classical.byContradiction q231) :); have q240 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q238) (Tropic.Step.cmp_link _ q15 _ _ q239 q214) :); have q244 := (fun
                                               (q242 : Tropic.Cmp q7 q15 q20 q18) => Tropic.Step.cmp_link _ _ _ _ q242 q81 (Classical.byContradiction q219) :); have q245 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                               (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) q244 :); have q249 := (fun (q241 : ¬Tropic.Cmp q7 q15 q20 q19) => have q246 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                               (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q241 :); have q247 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q245 (Tropic.Pack.spot (Nat.pow 23 3)) q246 :);
                                               (Tropic.Lin.finish q7 q24 false q20 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 10))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q247) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q81 :) :); have q250 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) (Classical.byContradiction q249) q81 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
                                               have q251 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q249) q81 :); have q255 := (fun (q169 : Tropic.Cmp q7 q15 q19 q17) => have q252 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q169 q251 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q253 := (Tropic.Mag.plus _ _ _ _
                                               (@Tropic.Mag.plus q7 q24 _ _ q89 _ (@Tropic.Mag.weak q7 q24 _ q15 q17 _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl)
                                               (Classical.byContradiction q238) (Tropic.Step.cmp_link _ q15 _ _ q239 q214) (Tropic.Mag.twoMark q7 (Scale.v G)))) _ (Tropic.Mag.plus _ _ _ _ q250 _ q252) :);
                                               have q254 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q196 q240 _ q253
                                               (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q254 :) :); have q256 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q255 :);
                                               have q257 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q19 _ q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q256 :); have q260 := (fun
                                               (q258 : Tropic.Cmp q7 q15 q19 q21) => have q259 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q196 q240 _
                                               (@Tropic.Mag.plus q7 q24 _ _ q89 _ (@Tropic.Mag.plus q7 q24 _ _ q250 _ (@Tropic.Mag.weak q7 q24 _ q15 q19 _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q21 _
                                               (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q258 q251 (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q259 :) :);
                                               have q261 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q260 :); have q265 := (fun (q168 : ¬Tropic.Cmp q7 q15 q19 q16) =>
                                               have q262 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q168 :); have q263 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 7))) q261 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q262 :); (Tropic.Lin.finish q7 q24 false q19 true (Tropic.Pack.spot (Nat.pow 23 3))
                                               (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
                                               (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                                               (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                               (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q257 _ q263) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q251 :) :);
                                               have q266 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q265) q251 :); have q267 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _
                                               (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q167 q266 _ (@Tropic.Mag.plus q7 q24 _ _ q89 _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q15 q19 _
                                               (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q16 _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) (Classical.byContradiction q265) q251 (Tropic.Mag.twoMark q7 (Scale.v G))) _ q250)) q161 :);
                                               (Tropic.Mag.finish _ _ q267 :)
                                             exact Classical.byContradiction q268),
    max_eq_left (show 0 ≤ G.res t by (set_option backward.isDefEq.respectTransparency false in
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      let q5 := Tropic.Step.one q4
                                      let q7 := Scale.R.val (Scale.res G t)
                                      let q12 := Tropic.Step.two q4
                                      let q13 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q7
                                      let q14 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => t - q7) (Tropic.fork q4 1 (fun h => q5) fun h => q13)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7)
                                        fun h => Tropic.Op.sub q4 t q5) (Tropic.fork q4 5 (fun h => t) fun h => Tropic.Step.zero q4)) }
                                      have q16 := Tropic.spot_intro q4 q14 4 (Tropic.Op.sub q4 t q5) 9 rfl rfl
                                      have q17 := @Iff.mp (t ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 t q5)) (Tropic.Op.leSub q4 t q5) hi
                                      have q31 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q4 q14 5 t 9 rfl rfl) lo
                                      have q42 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q7))
                                      have q53 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q13 _ (Tropic.spot_intro q4 q14 2 q13 9 rfl rfl) q7 _ (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) _ _
                                        (@Tropic.spot_intro q4 q14 6 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q7)))
                                      have q54 := Tropic.spot_intro q4 q14 6 (Tropic.Step.zero q4) 9 rfl rfl
                                      have q62 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                      have q64 := fun (q1 : ¬0 ≤ Scale.res G t) => have q9 := (fun (q6 : Tropic.Good q4 false false q7) => have q8 := (@Iff.mpr _ (Tropic.Good q4 true false q7) (@RTrop.le G 0 (Scale.res G t))
                                        (Tropic.Step.of_zero q4 q7 false q6) :); (q1 q8 :) :); have q10 := (Tropic.Step.cmp_link q4 (Scale.v G) q7 q5 (@Scale.R.mod G (Scale.res G t)) q9 :); have q27 := (fun (q2 : ¬Tropic.Cmp q4
                                        (Scale.v G) t q5) => have q22 := (fun (q20 : Tropic.Good q4 true true t) => Tropic.Step.cmp_z _ _ _ _ q2 (Tropic.Step.sign_zero q4 t lo q20) :); have q24 := (fun (q11 : ¬Tropic.Cmp q4 q12 t q5) =>
                                        have q15 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q14 1 q5 9 rfl rfl) q11 :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) q15
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Lin.ofGood _ _ _ t _ _ _ q16 q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ t _ (@Tropic.Lin.radd q4 _ _ _
                                        (@Tropic.spot_intro q4 _ 4 _ 9 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 1 q5 9 rfl rfl) t _ (@Tropic.spot_intro q4 _ 5 t 9 rfl rfl) (@Tropic.Op.subRow q4 t q5))) _ q18 :);
                                        (Tropic.Lin.finish q4 q14 true t true (Tropic.Pack.spot (Nat.pow 9 5)) (@Tropic.spot_intro q4 _ 5 t 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4))
                                        (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 9 4))))) q19 0 (@Tropic.checked q4 q14 _ 9 rfl rfl) q22 :) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 5 t 9 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 9 rfl rfl)
                                        (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q2) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q5 9 rfl rfl) _ _
                                        (@Tropic.spot_intro q4 _ 5 t 9 rfl rfl) q2 q10 _ q25 (@Tropic.checked q4 q14 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Op.impApp _ _ (@Scale.res_approx G t)
                                        (Classical.byContradiction q27) :); have q29 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (t - q7)) (@Iff.refl _) q28 :); have q37 := (fun (q35 : Tropic.Good q4 true false q7) => q1 (@Iff.mpr _ _
                                        (@RTrop.le G 0 (Scale.res G t)) q35) :); have q39 := (fun (q30 : ¬Tropic.Promo q4 true q7 (t - q7)) => have q32 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0
                                        (t - q7) 9 rfl rfl) q30 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 5)) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _
                                        (@Tropic.Lin.ofZero q4 q14 _ q7 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 0 _ 9 rfl rfl) q7 _ (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) t _ (Tropic.spot_intro q4 q14 5 t 9 rfl rfl)
                                        (@Tropic.Op.subRow q4 t q7))) _ q33 :); (Tropic.Lin.finish q4 q14 true q7 false (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q34 0 (@Tropic.checked q4 q14 _ 9 rfl rfl) q37 :) :); have q40 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39) :);
                                        have q46 := (fun (q43 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q7) => have q44 := (Tropic.Step.of_zero q4 q7 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q7) q43) :); have q45 := (@Iff.mpr _
                                        (Tropic.Good q4 true false q7) (@RTrop.le G 0 (Scale.res G t)) q44 :); (q1 q45 :) :); have q47 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 (Scale.res G t)) (Iff.mpr q42 q46) :); have q49 := (fun
                                        (q41 : ¬Tropic.Cmp q4 (Scale.v G) q5 q13) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q13) (@Iff.refl _) q47 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
                                        (Tropic.spot_intro q4 q14 1 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q13 9 rfl rfl) (Classical.byContradiction q49) q10 (Tropic.Mag.rootMark q4 (Scale.v G)) :);
                                        have q51 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q14 0 (t - q7) 9 rfl rfl) q40 q9 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                        have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q10 :); have q59 := (fun (q52 : ¬Tropic.Cmp q4 q12 q13 q7) => have q55 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                        (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) q52 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Lin.ofGood _ _ false q13 true _ _ q54 rfl)
                                        (Tropic.Pack.spot (Nat.pow 9 3)) q55 :); (Tropic.Lin.finish q4 q14 false q13 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q14 2 q13 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) 0 (@Tropic.checked q4 q14 _ 9 rfl rfl) q57 :) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
                                        (Tropic.spot_intro q4 q14 2 q13 9 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) (Classical.byContradiction q59) q57 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                        have q61 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q51 _ q60) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 (t - q7) 9 rfl rfl) _ _
                                        (Tropic.spot_intro q4 q14 1 q5 9 rfl rfl) q29 (Tropic.Step.cmp_link _ q12 _ _ q40 q9) _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
                                      exact Classical.byContradiction q64))]

theorem Submodular.lift_seg (s : Submodular h) (X Y : V.Flag) {t : ℝˢ}
    (lo : 0 ≤ t) (hi : t ≤ 1) (l : Legal h) :
    (X.seg Y t).lift h ≤ (1 - G.res t) * X.lift h + G.res t * Y.lift h := by
  simpa only [Obj.Flag.lift_neg _ _ l,mul_neg,← neg_add,neg_le_neg_iff]
    using s.neg.lift_seg (l := by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_neg J) (Plot.app (l J) ‹Plot x›)) X Y lo hi

end OAI.NumberTheory.RankCircuits
