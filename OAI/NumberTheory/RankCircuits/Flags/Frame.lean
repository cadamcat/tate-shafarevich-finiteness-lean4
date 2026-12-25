-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Leakage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Certificate that tracks subspaces in a distributive lattice as sets of
atoms. A subspace is marked present at atom i when it contains low i;
absent if it's contained in high i. The atoms are gaps between pre and post
in a chain from ⊥ to ⊤. We allow zero-length gaps. -/
structure Frame (V : C.Obj) where
  index : NSA.Obj.{0}
  [small : G.Small index]
  pre : index → V.Sub
  post : index → V.Sub
  low : index → V.Sub
  high : index → V.Sub
  legal_pre : Legal pre
  legal_post : Legal post
  legal_low : Legal low
  legal_high : Legal high
  join i : pre i ⊔ low i = post i
  meet i : post i ⊓ high i = pre i
  telescope (h : V.Sub → G.R) (lh : Legal h) :
    Scale.sum (fun i => h (post i) - h (pre i)) = h ⊤ - h ⊥

namespace Frame
open Tally
attribute [instance] small

def gap (h : V.Sub → G.R) (a b : V.Sub) := h (a ⊓ b) + h (a ⊔ b) - h a - h b

theorem legal_gap : Legal (@gap G κ C) := by unfold gap; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Scale.legal_sub J_3) (Plot.app
                                               (Plot.app (Scale.legal_sub J_3) (Plot.app (Plot.app (Scale.legal_add J_3) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                               (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                               (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)))
                                               (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Plot.app (Sub.legal_sup J_3)
                                               (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
                                               (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                               (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app
  (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)

theorem gap_of_le (h : V.Sub → G.R) {a b} (k : a ≤ b) : gap h a b = 0 := by
  rw [gap,inf_of_le_left k,sup_of_le_right k]; ring

theorem gap_of_ge (h : V.Sub → G.R) {a b} (k : b ≤ a) : gap h a b = 0 := by
  rw [gap,inf_of_le_right k,sup_of_le_left k]; ring

variable (F : V.Frame)

def step (h : V.Sub → G.R) (i : F.index) := h (F.post i) - h (F.pre i)
def mass := F.step Sub.dim
def defect (h : V.Sub → G.R) (a : V.Sub) :=
  Scale.sum (fun i => gap h (F.pre i) (F.post i ⊓ a))

theorem legal_step : Legal F.step := by unfold step; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                          (legal_ieval_const r J_1) (plot_id J_1))) (Plot.app (F.legal_post J_1) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))) (Plot.app
  (F.legal_pre J_1) ‹Plot x_1›))
theorem legal_mass : Legal F.mass := by unfold mass; exact fun I => Plot.app (legal_step F I) (Plot.app (Sub.legal_dim I) (legal_auto V I))
theorem legal_defect : Legal F.defect := by unfold defect; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J_1) (legal_auto F.index J_1)) (plot_proof fun i => F.small))
                                              (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_gap J_2) (legal_auto V J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (F.legal_pre J_2) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_2) (legal_auto V J_2)) (Plot.app (F.legal_post J_2) ‹Plot x_2›)) (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
  (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))

theorem pre_le_post (i) : F.pre i ≤ F.post i := by rw [← F.join]; exact le_sup_left
theorem low_le_post (i) : F.low i ≤ F.post i := by rw [← F.join]; exact le_sup_right
theorem pre_le_high (i) : F.pre i ≤ F.high i := by rw [← F.meet]; exact inf_le_right

theorem sum_step (h : V.Sub → G.R) (l : Legal h) :
    Scale.sum (F.step h) = h ⊤ - h ⊥ := F.telescope h l

@[simp] theorem sum_mass : Scale.sum F.mass = V.dim := by rw [mass,F.sum_step (l := by exact fun I => Plot.app (Sub.legal_dim I) (legal_auto V I)) _]; simp

theorem mass_nonneg (i) : 0 ≤ F.mass i :=
  sub_nonneg.mpr (Sub.dim_mono (F.pre_le_post i))

theorem post_eq_pre {i} (z : F.mass i = 0) : F.post i = F.pre i := by
  exact (Sub.eq_of_le_of_dim_ge (F.pre_le_post i) (sub_eq_zero.mp z).le).symm

theorem step_zero {i} (z : F.mass i = 0) (h) : F.step h i = 0 := by simp [step,F.post_eq_pre z]

theorem cross_zero {i} (h : F.low i ≤ F.high i) : F.mass i = 0 := by
  have k : F.post i ≤ F.high i := by rw [← F.join]; exact sup_le (F.pre_le_high i) h
  rw [mass,step,← F.meet,inf_of_le_left k,sub_self]

theorem in_step {a : V.Sub} {i} (h : F.low i ≤ a) :
    F.pre i ⊔ (F.post i ⊓ a) = F.post i :=
  le_antisymm (sup_le (F.pre_le_post i) inf_le_left)
    ((F.join i).symm.le.trans (sup_le_sup le_rfl (le_inf (F.low_le_post i) h)))

theorem outside {a : V.Sub} {i} (h : a ≤ F.high i) : F.post i ⊓ a ≤ F.pre i := by
  rw [← F.meet]; exact inf_le_inf le_rfl h

theorem defect_bot (h : V.Sub → G.R) (l : Legal h) :
    F.defect h ⊥ = 0 := by
  unfold defect; (suffices q0 : ∀ (i : NSA.Obj.El F.index), gap h (F.pre i) (F.post i ⊓ ⊥) = 0 from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El F.index) (q3 : Plot q2) => have q4 := (Plot.app (@legal_gap G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q5 := (Plot.app (Plot.app q4
                       (l q1)) (Plot.app (@legal_pre G κ C V F q1) q3) :); have q6 := (Plot.app (@Sub.legal_inf G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q7 := (Plot.app q6 (Plot.app
                       (@legal_post G κ C V F q1) q3) :); have q8 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) ⊥ q1 :); (Plot.app q5 (Plot.app q7 q8) :)
                     have q10 := @legal_fun (NSA.Obj.El F.index) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn F.index) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                       gap h (F.pre i) (F.post i ⊓ ⊥)) q9
                     have q11 := @small G κ C V F
                     have q12 := @Scale.small_hFinite _ _ q11
                     let q13 := @HFinset.univ F.index q12
                     have q14 := @testable_sub _ (HFinset.pred q13) (@Scale.Small.testable _ _ q11)
                     have q15 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q14
                     have q16 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q11)
                     have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El F.index) Scale.sum (instSummatorRElReval (HMeasure.count q13)) (fun i => gap h (F.pre i) (F.post i ⊓ ⊥)) q10
                     have q18 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El F.index) Scale.sum (instSummatorRElReval (HMeasure.count q13))
                     have q19 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ (@instSupportCount F.index q13)
                     have q20 := @Scale.instIsStrictOrderedRingR G
                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q17 q18 True.intro q0))
  intro i; apply gap_of_ge; simp

theorem defect_top (h : V.Sub → G.R) (l : Legal h) :
    F.defect h ⊤ = 0 := by
  unfold defect; (suffices q0 : ∀ (i : NSA.Obj.El F.index), gap h (F.pre i) (F.post i ⊓ ⊤) = 0 from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El F.index) (q3 : Plot q2) => have q4 := (Plot.app (@legal_gap G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q5 := (Plot.app (Plot.app q4
                       (l q1)) (Plot.app (@legal_pre G κ C V F q1) q3) :); have q6 := (Plot.app (@Sub.legal_inf G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q7 := (Plot.app q6 (Plot.app
                       (@legal_post G κ C V F q1) q3) :); have q8 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) ⊤ q1 :); (Plot.app q5 (Plot.app q7 q8) :)
                     have q10 := @legal_fun (NSA.Obj.El F.index) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn F.index) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                       gap h (F.pre i) (F.post i ⊓ ⊤)) q9
                     have q11 := @small G κ C V F
                     have q12 := @Scale.small_hFinite _ _ q11
                     let q13 := @HFinset.univ F.index q12
                     have q14 := @testable_sub _ (HFinset.pred q13) (@Scale.Small.testable _ _ q11)
                     have q15 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q14
                     have q16 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q11)
                     have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El F.index) Scale.sum (instSummatorRElReval (HMeasure.count q13)) (fun i => gap h (F.pre i) (F.post i ⊓ ⊤)) q10
                     have q18 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El F.index) Scale.sum (instSummatorRElReval (HMeasure.count q13))
                     have q19 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ (@instSupportCount F.index q13)
                     have q20 := @Scale.instIsStrictOrderedRingR G
                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q17 q18 True.intro q0))
  intro i; exact gap_of_le _ (le_inf (F.pre_le_post i) le_top)

@[simp] theorem defect_dim (a) : F.defect Sub.dim a = 0 := by
  unfold defect; (suffices q0 : ∀ (i : NSA.Obj.El F.index), gap Sub.dim (F.pre i) (F.post i ⊓ a) = 0 from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El F.index) (q3 : Plot q2) => have q4 := (Plot.app (@legal_gap G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q5 := (Plot.app
                       (@Sub.legal_dim G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q6 := (Plot.app (Plot.app q4 q5) (Plot.app (@legal_pre G κ C V F q1) q3) :); have q7 := (Plot.app (@Sub.legal_inf G κ C q1)
                       (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q8 := (Plot.app q7 (Plot.app (@legal_post G κ C V F q1) q3) :); have q9 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) a q1 :);
                       (Plot.app q6 (Plot.app q8 q9) :)
                     have q11 := @legal_fun (NSA.Obj.El F.index) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn F.index) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                       gap Sub.dim (F.pre i) (F.post i ⊓ a)) q10
                     have q12 := @small G κ C V F
                     have q13 := @Scale.small_hFinite _ _ q12
                     let q14 := @HFinset.univ F.index q13
                     have q15 := @testable_sub _ (HFinset.pred q14) (@Scale.Small.testable _ _ q12)
                     have q16 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q15
                     have q17 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q12)
                     have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El F.index) Scale.sum (instSummatorRElReval (HMeasure.count q14)) (fun i => gap Sub.dim (F.pre i) (F.post i ⊓ a)) q11
                     have q19 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El F.index) Scale.sum (instSummatorRElReval (HMeasure.count q14))
                     have q20 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ (@instSupportCount F.index q14)
                     have q21 := @Scale.instIsStrictOrderedRingR G
                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q18 q19 True.intro q0))
  intro i; rw [gap,Sub.dim_inf_add_sup]; ring

structure Marks (a : V.Sub) (p : F.index → Prop) : Prop where
  legal : Legal p
  yes {i} : p i → F.low i ≤ a
  no {i} : ¬p i → a ≤ F.high i

theorem marks_top : F.Marks ⊤ (fun _ => True) := ⟨by exact fun I => plot_fun fun J r x a => legal_auto True J,fun _ => le_top,by simp⟩
theorem marks_bot : F.Marks ⊥ (fun _ => False) := ⟨by exact fun I => plot_fun fun J r x a => legal_auto False J,by simp,fun _ => bot_le⟩

variable {F} {a b : V.Sub} {p q : F.index → Prop}

theorem Marks.congr (h : F.Marks a p) (e : ∀ i, p i ↔ q i) : F.Marks a q :=
  (funext fun i => propext (e i)) ▸ h

theorem Marks.inf (h : F.Marks a p) (k : F.Marks b q) :
    F.Marks (a ⊓ b) (fun i => p i ∧ q i) where
  legal := by have hp : Legal p := h.legal; have hq : Legal q := k.legal; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_and J) (Plot.app (hp J) ‹Plot x›)) (Plot.app (hq J) ‹Plot x›)
  yes e := le_inf (h.yes e.1) (k.yes e.2)
  no e := (not_and_or.mp e).elim (fun x => inf_le_left.trans (h.no x))
    (fun x => inf_le_right.trans (k.no x))

theorem Marks.sup (h : F.Marks a p) (k : F.Marks b q) :
    F.Marks (a ⊔ b) (fun i => p i ∨ q i) where
  legal := by have hp : Legal p := h.legal; have hq : Legal q := k.legal; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_or J) (Plot.app (hp J) ‹Plot x›)) (Plot.app (hq J) ‹Plot x›)
  yes e := e.elim (fun x => (h.yes x).trans le_sup_left) (fun x => (k.yes x).trans le_sup_right)
  no e := sup_le (h.no (not_or.mp e).1) (k.no (not_or.mp e).2)

theorem Marks.formula [DecidablePred p] (m : F.Marks a p)
    (h : V.Sub → G.R) (l : Legal h) :
    h a - h ⊥ + F.defect h a = Scale.sum (fun i => if p i then F.step h i else 0) := by
  have lp : Legal p := m.legal
  have e := F.telescope (fun u => h (u ⊓ a)) (by exact fun I => plot_fun fun J r x a_1 => Plot.app (l J) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) ‹Plot x›) (legal_auto a J)))
  rw [top_inf_eq,bot_inf_eq] at e
  rw [← e,defect]; (suffices q0 : ∀ (i : NSA.Obj.El F.index), h (F.post i ⊓ a) - h (F.pre i ⊓ a) + gap h (F.pre i) (F.post i ⊓ a) = if p i then step F h i else 0 from (by
                       set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       let q3 := F.index
                       have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Sub.legal_inf G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q6 := (Plot.app q5
                         (Plot.app (@legal_post G κ C V F q1) q4) :); have q7 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) a q1 :); have q8 := (Plot.app (@Scale.legal_sub G q1) (Plot.app (l q1) (Plot.app q6 q7)) :);
                         have q9 := (Plot.app q5 (Plot.app (@legal_pre G κ C V F q1) q4) :); (Plot.app q8 (Plot.app (l q1) (Plot.app q9 q7)) :)
                       let q11 : (Space.{1}) := Space.witness (internalSpace Dyn)
                       have q12 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q11 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => h (F.post i ⊓ a) - h (F.pre i ⊓ a)) q10
                       have q13 := @small G κ C V F
                       have q14 := @Scale.small_hFinite _ _ q13
                       let q15 := @HMeasure.count q3 (@HFinset.univ q3 q14)
                       have q16 := @testable_sub _ (@HFinset.pred q3 (@HFinset.univ q3 q14)) (@Scale.Small.testable _ _ q13)
                       have q17 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q16
                       have q18 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q13)
                       have q19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q15) (fun i => h (F.post i ⊓ a) - h (F.pre i ⊓ a)) q12
                       have q28 := fun (q20 : Probe) (q21 : NSA.Obj.El q20.obj → NSA.Obj.El q3) (q22 : Plot q21) => have q23 := (Plot.app (@legal_gap G κ C q20) (@legal_auto _ _ _ (@instAllLegal G κ C) V q20) :); have q24 := (Plot.app
                         (Plot.app q23 (l q20)) (Plot.app (@legal_pre G κ C V F q20) q22) :); have q25 := (Plot.app (@Sub.legal_inf G κ C q20) (@legal_auto _ _ _ (@instAllLegal G κ C) V q20) :); have q26 := (Plot.app q25 (Plot.app
                         (@legal_post G κ C V F q20) q22) :); have q27 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) a q20 :); (Plot.app q24 (Plot.app q26 q27) :)
                       have q29 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q11 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => gap h (F.pre i) (F.post i ⊓ a)) q28
                       have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q15) (fun i => gap h (F.pre i) (F.post i ⊓ a)) q29
                       have q36 := fun (q31 : Probe) (q32 : NSA.Obj.El q31.obj → NSA.Obj.El q3) (q33 : Plot q32) => have q34 := (Plot.app (Plot.app (@legal_step G κ C V F q31) (l q31)) q33 :);
                         (plot_ite (Plot.app (lp q31) q33) q34 (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q31) :)
                       have q37 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q11 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => if p i then step F h i else 0) q36
                       have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q15) (fun i => if p i then step F h i else 0) q37
                       have q39 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q17 q18 _ (@instSupportCount q3 (@HFinset.univ q3 q14))
                       have q40 := @Scale.instIsStrictOrderedRingR G
                       exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.add _ q19 q30) q38 True.intro q0))
  intro i
  rw [gap, ← inf_assoc, inf_of_le_left (F.pre_le_post i)]
  split
  · next k => rw [F.in_step (m.yes k),step]; ring
  · next k => rw [sup_of_le_left (F.outside (m.no k))]; ring

theorem Marks.dim [DecidablePred p] (m : F.Marks a p) :
    a.dim = Scale.sum (fun i => if p i then F.mass i else 0) := by
  simpa [mass] using m.formula (l := by exact fun I => Plot.app (Sub.legal_dim I) (legal_auto V I)) Sub.dim

theorem Marks.le_iff (ma : F.Marks a p) (mb : F.Marks b q) :
    a ≤ b ↔ ∀ i, 0 < F.mass i → p i → q i := by
  classical
  refine ⟨fun h i w k => by_contra fun n =>
    w.ne' (F.cross_zero ((ma.yes k).trans (h.trans (mb.no n)))), ?_⟩
  intro h
  apply inf_eq_left.mp
  refine Sub.eq_of_le_of_dim_ge inf_le_left ?_
  have lp : Legal p := ma.legal; have lq : Legal q := mb.legal
  rw [ma.dim,(ma.inf mb).dim]; (suffices qqq0 : ∀ (i : NSA.Obj.El F.index), (if p i then mass F i else 0) ≤ if p i ∧ q i then mass F i else 0 from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let qq3 := F.index
                                   have qq6 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El qq3) (qq4 : Plot qq2) => plot_ite (Plot.app (lp qq1) qq4) (Plot.app (@legal_mass G κ C V F qq1) qq4) (@legal_auto _ _ _
                                     (Scale.instAllLegalR G) 0 qq1)
                                   have qq7 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                     (fun i => if p i then mass F i else 0) qq6
                                   have qq8 := @small G κ C V F
                                   have qq9 := @Scale.small_hFinite _ _ qq8
                                   let qq10 := @HFinset.univ qq3 qq9
                                   have qq11 := @testable_sub _ (HFinset.pred qq10) (@Scale.Small.testable _ _ qq8)
                                   have qq12 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq11
                                   have qq13 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qq8)
                                   have qq14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) Scale.sum (instSummatorRElReval (HMeasure.count qq10)) (fun i => if p i then mass F i else 0) qq7
                                   have qq20 := fun (qq15 : Probe) (qq16 : NSA.Obj.El qq15.obj → NSA.Obj.El qq3) (qq17 : Plot qq16) => have qq18 := (Plot.app (legal_and qq15) (Plot.app (lp qq15) qq17) :);
                                     (plot_ite (Plot.app qq18 (Plot.app (lq qq15) qq17)) (Plot.app (@legal_mass G κ C V F qq15) qq17) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 qq15) :)
                                   have qq21 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                     (fun i => if p i ∧ q i then mass F i else 0) qq20
                                   have qq22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) Scale.sum (instSummatorRElReval (HMeasure.count qq10)) (fun i => if p i ∧ q i then mass F i else 0) qq21
                                   have qq23 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq12 qq13 _ (@instSupportCount qq3 qq10)
                                   have qq24 := @Scale.instIsStrictOrderedRingR G
                                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ qq14 qq22 True.intro qqq0))
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with z|z
  · simp [← z]
  by_cases t : p i
  · simp [t,h i z t]
  · simp [t]

end Frame
end OAI.NumberTheory.RankCircuits.HX.Obj
