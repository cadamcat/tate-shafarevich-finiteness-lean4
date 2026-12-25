-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Model
import OAI.NumberTheory.RankCircuits.Leaf.Empirical

/-!
# Lane sampler

Choose one short lane list simultaneously sampling continuum-many observables up
to infinitesimals. Each individual test has tiny expected squared error; any finite
set can be passed by some internal sample. Then apply strong saturation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


open Finset Leaf in
open scoped BigOperators in
/-- Variant of Leaf.empirical_var for bounded real observables. -/
private lemma sample_variance (I : Type) [Fintype I] [Nonempty I] [DecidableEq I]
    {P : Type} [Fintype P] [Nonempty P] (u : P → ℝ) (hu : ∀ p, |u p| ≤ 2) :
    (𝔼 z : I → P, ((𝔼 i, u (z i)) - 𝔼 p, u p)^2) ≤ 16 / Fintype.card I := by
  let m := 𝔼 p, u p
  let f p := u p - m
  have mf : (𝔼 p, f p) = 0 := by rw [expect_sub_distrib,Fintype.expect_const,sub_self]
  have sub (z : I → P) : ((𝔼 i, u (z i)) - 𝔼 p, u p) = 𝔼 i, f (z i) := by
    rw [expect_sub_distrib,Fintype.expect_const]
  simp_rw [sub]
  simp_rw [pow_two,Fintype.expect_mul_expect]
  rw [expect_comm]
  refine expect_le univ_nonempty fun i _ => ?_
  rw [expect_comm,Fintype.expect_eq_sum_div_card,sum_eq_single_of_mem i (mem_univ _)]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine expect_le univ_nonempty fun z _ => ?_
    have lo : -2 ≤ m := le_expect univ_nonempty fun p _ => neg_le_of_abs_le (hu p)
    have hi : m ≤ 2 := expect_le univ_nonempty fun p _ => le_of_abs_le (hu p)
    unfold f; nlinarith [(abs_le.mp (hu (z i))).1,(abs_le.mp (hu (z i))).2]
  · intro j _ h
    have ij : Indep (fun z : I → P => z i) (fun z => z j) :=
      (Mutual.pi {i}).of
        (fun _ _ e => congrFun e ⟨i,rfl⟩) (fun _ _ e => congrFun e ⟨j,h⟩)
    rw [ij.expect_mul, (uniform_coordinate (T := fun _ => P) i).expect f, mf, zero_mul]

variable {I P : NSA.Obj.{0}} [HFinite I] [Nonempty I] [HFinite P] [Nonempty P]

def mean (u : I ⟶ᵢ fixed ℝ) : ℝˢ :=
  HMeasure.eval (HDist.measure (HDist.unif I)) u

def afterSample (u : P ⟶ᵢ fixed ℝ) (z : I ⟶ᵢ P) : I ⟶ᵢ fixed ℝ :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → ℝ)) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → ℝ) (fun ρ =>
    (delta% (delta% ρ.1).2) ∘ (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → ℝ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (Arr I P) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% ρ.2) → ℝ) (Arr P (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) P) u) z) (Arr I (fixed ℝ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 P q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q28 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℝ) (q9 : Rep q7.stage u q8) => have q26 := (fun (q10 : ShelfModel.Sample → Type) (q11 : Rep q7.stage I q10) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _
         (fun i => q2 (q7.run i)) q12 (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q25 := (fun (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → q10 (q15.run i) → q2 (q7.run
         (q15.run i))) (q17 : Rep q15.stage z q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q10 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q11 q15) :);
         have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i => q2 (q7.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q3 q7) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ)
         (Arr P (fixed ℝ)) _ u _ (fun i => q8 (q15.run i)) q19 (Rep.reidx q9 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I P) _ z _ q16 q20 q17 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q18 (@Transfer.tr_std q15.stage Type ℝ) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (@Transfer.Prog.fits q15.stage
         ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℝ)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ℝ) (fun ρ => ρ.1.2 ∘ ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℝ)) (fun ρ =>
         ρ.1.1.2 → ρ.1.2) (Arr I P) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ℝ) (Arr P (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) P) u) z) (Arr I (fixed ℝ)) (fun i => ⟨⟨⟨⟨PUnit.unit, q10 (q15.run i)⟩, q2 (q7.run (q15.run i))⟩, q8 (q15.run i)⟩, q16 i⟩) q21 q23 :);
         (Transfer.doneBase q15.stage _ q24 :) :); (Transfer.discharge _ _ (Arr I P) _ _ q14 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) Type) q26 :) :); (Transfer.discharge _ _ (Arr P
         (fixed ℝ)) _ _ q6 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
       exact Transfer.doneClose _ _ q32))

def error (u : P ⟶ᵢ fixed ℝ) : (I ⟶ᵢ P) ⟶ᵢ fixed ℝ :=
  opack (fun z => (mean (afterSample u z) - mean u)^2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
private lemma mean_error [Nonempty (I ⟶ᵢ P)] (u : P ⟶ᵢ fixed ℝ) (h : ∀ p, |u p| ≤ 2) :
    mean (error (I := I) u) ≤ 16 / hcard I := by
  have ni : Nonempty I := inferInstance
  have np : Nonempty P := inferInstance
  (suffices q0 : ∀ {P : Type} (u : P → Real), (∀ (p : P), @LE.le Real Real.instLE (@abs Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)) Real.instAddGroup (u p)) (@Nat.cast Real Real.instNatCast
     (nat_lit 2))) → ∀ {I : Type}, Nonempty I → Nonempty P → ∀ (capture : Finite (I → P)) (capture_1 : ∃ (i : I → P), @Membership.mem (I → P) (Finset (I → P)) (@SetLike.instMembership (Finset (I → P)) (I → P) (@Finset.instSetLike (I → P)))
     (@Finset.univ (I → P) (@Fintype.ofFinite (I → P) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun
     (ρ : PUnit.{1}) => Type) PUnit.unit (I → P)) capture)))) i) [inst : Finite I] (capture_2 : ∃ (i : I), @Membership.mem I (Finset I) (@SetLike.instMembership (Finset I) I (@Finset.instSetLike I)) (@Finset.univ I (@Fintype.ofFinite I
     (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
     Type) PUnit.unit I) inst)))) i) [inst_1 : Finite P] (capture_3 : ∃ (i : P), @Membership.mem P (Finset P) (@SetLike.instMembership (Finset P) P (@Finset.instSetLike P)) (@Finset.univ P (@Fintype.ofFinite P (HFinset.univ._proof_1
     (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit P) inst_1)))) i), @LE.le Real Real.instLE
     (@FMeasure.eval (I → P) (@FProb.toFMeasure (I → P) (@FProb.uniform (I → P) (@Finset.univ (I → P) (@Fintype.ofFinite (I → P) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun
     (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (I → P)) capture)))) (HDist.uniform._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
     Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) =>
     ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (I → P)) (@Finset.univ (I → P) (@Fintype.ofFinite (I → P) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (I → P)) capture))))) capture_1)))) fun (z : I → P) =>
     @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@FMeasure.eval I (@FProb.toFMeasure I (@FProb.uniform I (@Finset.univ I
     (@Fintype.ofFinite I (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
     Type) PUnit.unit I) inst)))) (HDist.uniform._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) => ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i)
     (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) (@Finset.univ I (@Fintype.ofFinite I
     (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
     Type) PUnit.unit I) inst))))) capture_2)))) (@Function.comp I P Real u z)) (@FMeasure.eval P (@FProb.toFMeasure P (@FProb.uniform P (@Finset.univ P (@Fintype.ofFinite P (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit P) inst_1)))) (HDist.uniform._proof_1 (@Subtype.mk (@Sigma
     (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
     Type) => Finset ρ.2) => ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun
     (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit P) (@Finset.univ P (@Fintype.ofFinite P (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit P) inst_1))))) capture_3)))) u)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat
     (nat_lit 2)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Nat.cast Real Real.instNatCast (nat_lit 16)) (@Nat.cast Real Real.instNatCast (Nat.card I))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5
      let q4 := GermKit.U.standard Type
      let q6 := fixed ℝ
      let q12 := Arr P q6
      have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q52 := Arr I P
      have q57 := @HDist.unif._proof_1 _ (@instHFiniteArr _ _ qi1 qi3) qi5
      have q70 := @HFinset.univ._proof_2 _ (@instHFiniteArr _ _ qi1 qi3)
      let q73 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q52
      have q75 := @instHFiniteArr _ _ qi1 qi3
      let q93 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I
      let q114 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty P
      let q125 := HDist.unif q52
      have q126 := @HMeasure.eval._proof_1 q52 (HDist.measure q125) (error u)
      have q152 := HDist.uniform._proof_2 _ (@HDist.unif._proof_1 _ qi1 qi2)
      have q206 := @HMeasure.eval._proof_1 P (HDist.measure (HDist.unif P)) u
      have q208 := HDist.uniform._proof_2 _ (@HDist.unif._proof_1 _ qi3 qi4)
      have q228 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
      have q229 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 16 (hnatCast (hcard I))
      have q265 := fun (q1 : ShelfModel.Stage) => have q263 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 P q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ P _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q262 := (fun (q9 : Reidx q1)
        (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → ℝ) (q11 : Rep q9.stage u q10) => have q37 := (fun (q13 : Obj.El P) (q14 : Reidx q9.stage) (q15 : (i : ShelfModel.Sample) → q2 (q9.run (q14.run i))) (q16 : Rep q14.stage q13 q15) =>
        have q17 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup (ieval u q13) :); have q25 := (fun (q18 : ShelfModel.Stage) => have q23 := (fun (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q18 (ieval u q13) q19) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval u q13) _ q19 (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q6 _ q21 (@Transfer.tr_std q18 Type ℝ) :);
        (Transfer.doneBase q18 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℝ) q23 :) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ P _ (fun i => q2 (q9.run (q14.run i)))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q9) q14) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q26 (@Transfer.tr_std q14.stage Type ℝ) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ u _ (fun i => q10 (q14.run i)) q27 (Rep.reidx q11 q14) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P _ q13 _ q15 q28 q16 :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q6 u q13) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval u q13) _ (fun i => q10 (q14.run i) (q15 i))
        (@Transfer.Prog.models_empty q14.stage) q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (|ieval u q13|) _ (fun i => |q10
        (q14.run i) (q15 i)|) (@Transfer.Prog.models_empty q14.stage) (Transfer.rep_rewrite _ _ _ q17 _ _ q32) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 2 _ (fun i => Nat.cast 2) q33 (@Transfer.tr_std q14.stage ℝ
        (Nat.cast 2)) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q35 :) :); have q38 := (@Transfer.tr_all q9.stage P (fun i => q2 (q9.run i)) (fun p => |ieval u p| ≤ 2) (fun i p => |q10 i p| ≤ Nat.cast 2)
        (Rep.reidx q3 q9) q37 :); have q261 := (fun (q39 : Reidx q9.stage) (q40 : ∀ (i : ShelfModel.Sample) (p : q2 (q9.run (q39.run i))), |q10 (q39.run i) p| ≤ Nat.cast 2) => have q259 := (fun (q41 : ShelfModel.Sample → Type)
        (q42 : Rep q39.stage I q41) => have q257 := (fun (q43 : Reidx q39.stage) (q44 : ∀ (i : ShelfModel.Sample), Nonempty (q41 (q43.run i))) => have q45 := (Transfer.tr_nonempty _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q39) q43) :);
        have q256 := (fun (q46 : Reidx q43.stage) (q47 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q9.run (q39.run (q43.run (q46.run i)))))) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q41 (q43.run
        (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q42 q43) q46) :); have q49 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q39) q43) q46 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ P _ (fun i => q2 (q9.run (q39.run (q43.run (q46.run i))))) q48 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _
        (fun i => q41 (q43.run (q46.run i)) → q2 (q9.run (q39.run (q43.run (q46.run i))))) (@Transfer.Prog.models_empty q46.stage) q51 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q53 :); have q254 := (fun
        (q55 : Reidx q46.stage) (q56 : ∀ (i : ShelfModel.Sample), Finite (q41 (q43.run (q46.run (q55.run i))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run i))))))) => have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q42 q43) q46) q55 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q41 (q43.run (q46.run (q55.run i)))) (@Transfer.Prog.models_empty q55.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ P _
        (fun i => q2 (q9.run (q39.run (q43.run (q46.run (q55.run i)))))) q59 (@Rep.reidx _ q4 _ P _ q49 q55) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q79 := (fun (q62 : Obj.El q52)
        (q63 : Reidx q55.stage) (q64 : (i : ShelfModel.Sample) → q41 (q43.run (q46.run (q55.run (q63.run i)))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q63.run i))))))) (q65 : Rep q63.stage q62 q64) =>
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q41 (q43.run (q46.run (q55.run (q63.run i))))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx q58 q63) :); have q67 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ P _ (fun i => q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q63.run i))))))) q66 (Rep.reidx (@Rep.reidx _ q4 _ P _ q49 q55) q63) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => q41 (q43.run (q46.run (q55.run (q63.run i)))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q63.run i)))))))
        (@Transfer.Prog.models_empty q63.stage) q68 :); have q72 := (fun (q71 : ShelfModel.Sample) => q56 (q63.run q71) :); have q74 := (@Transfer.Prog.models_assumeProof q63.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q73
        (@instHFiniteArr _ _ qi1 qi3) (fun i => ⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q63.run i)))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q63.run i))))))⟩) q72 q69 :); have q76 := (@Transfer.Prog.models_push q63.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q52) q73 (HFinset.univ q52) (fun i => ⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q63.run i)))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q63.run i))))))⟩) (fun
        (i : ShelfModel.Sample) => @Finset.univ (q41 (q43.run (q46.run (q55.run (q63.run i)))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q63.run i))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q63.run i)))) → q2 (q9.run
        (q39.run (q43.run (q46.run (q55.run (q63.run i))))))))) q69 (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q74) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q52 _ q62 _ q64 q76 q65 :); (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q77 :) :); have q80 := (@Transfer.tr_ex q55.stage q52 (fun i => q41 (q43.run (q46.run (q55.run i))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run i)))))) (fun i => i ∈ HFinset.univ q52) (fun
        (i : ShelfModel.Sample) => fun (x56 : q41 (q43.run (q46.run (q55.run i))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run i)))))) => @Membership.mem (q41 (q43.run (q46.run (q55.run i))) → q2 (q9.run (q39.run (q43.run (q46.run
        (q55.run i)))))) (Finset (q41 (q43.run (q46.run (q55.run i))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run i))))))) _ (@Finset.univ (q41 (q43.run (q46.run (q55.run i))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run i))))))
        (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run i))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run i)))))))) x56) q61 q79 :); have q198 := (Rep.reidx (@Rep.reidx _ q12 _ u _ (@Rep.reidx _ q12 _ u _
        (@Rep.reidx _ q12 _ u q10 q11 q39) q43) q46) q55 :); have q252 := (fun (q81 : Reidx q55.stage) (q82 : ∀ (i : ShelfModel.Sample), @Exists (q41 (q43.run (q46.run (q55.run (q81.run i)))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run
        (q81.run i))))))) (fun (x58 : q41 (q43.run (q46.run (q55.run (q81.run i)))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run i))))))) => @Membership.mem (q41 (q43.run (q46.run (q55.run (q81.run i)))) → q2 (q9.run (q39.run
        (q43.run (q46.run (q55.run (q81.run i))))))) (Finset (q41 (q43.run (q46.run (q55.run (q81.run i)))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run i)))))))) _ (@Finset.univ (q41 (q43.run (q46.run (q55.run
        (q81.run i)))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run i))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run i)))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run i))))))))) x58)) =>
        have q83 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ I _ q58 q81))) :); have q251 := (fun
        (q84 : Reidx q81.stage) (q85 : ∀ (i : ShelfModel.Sample), Finite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run i))))))) => have q99 := (fun (q86 : Obj.El I) (q87 : Reidx q84.stage) (q88 : (i : ShelfModel.Sample) → q41 (q43.run
        (q46.run (q55.run (q81.run (q84.run (q87.run i))))))) (q89 : Rep q87.stage q86 q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q87.run i)))))))
        (@Transfer.Prog.models_empty q87.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q58 q81) q84) q87) :); have q92 := (fun (q91 : ShelfModel.Sample) => q85 (q87.run q91) :);
        have q94 := (@Transfer.Prog.models_assumeProof q87.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q93 qi1 (fun i => ⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q87.run i))))))⟩) q92 q90 :);
        have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q94 :); have q96 := (@Transfer.Prog.models_push q87.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) q93 (HFinset.univ I) (fun i =>
        ⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q87.run i))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q87.run i))))))) (Fintype.ofFinite (q41 (q43.run
        (q46.run (q55.run (q81.run (q84.run (q87.run i))))))))) q90 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q86 _ q88 q96 q89 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q97 :) :);
        have q100 := (@Transfer.tr_ex q84.stage I (fun i => q41 (q43.run (q46.run (q55.run (q81.run (q84.run i)))))) (fun i => i ∈ HFinset.univ I) (fun (i : ShelfModel.Sample) => fun (x64 : q41 (q43.run (q46.run (q55.run (q81.run
        (q84.run i)))))) => @Membership.mem (q41 (q43.run (q46.run (q55.run (q81.run (q84.run i)))))) (Finset (q41 (q43.run (q46.run (q55.run (q81.run (q84.run i))))))) _ (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run
        (q84.run i)))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run i)))))))) x64) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q58 q81) q84) q99 :); have q249 := (fun (q101 : Reidx q84.stage)
        (q102 : ∀ (i : ShelfModel.Sample), @Exists (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run i))))))) (fun (x66 : q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run i))))))) => @Membership.mem (q41 (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run i))))))) (Finset (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run i)))))))) _ (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run i)))))))
        (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run i))))))))) x66)) => have q103 := (Rep.reidx (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ q49 q55) q81) q84) q101 :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ P _ (fun i => q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run i))))))))) (@Transfer.Prog.models_empty q101.stage) q103 :);
        have q105 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q104 :); have q199 := (Rep.reidx (Rep.reidx (Rep.reidx q198 q81) q84) q101 :); have q247 := (fun (q106 : Reidx q101.stage) (q107 : ∀ (i : ShelfModel.Sample), Finite
        (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run i))))))))))) => have q121 := (fun (q108 : Obj.El P) (q109 : Reidx q106.stage) (q110 : (i : ShelfModel.Sample) → q2 (q9.run (q39.run (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q109.run i))))))))))) (q111 : Rep q109.stage q108 q110) => have q113 := (fun (q112 : ShelfModel.Sample) => q107 (q109.run q112) :);
        have q115 := (@Transfer.Prog.models_assumeProof q109.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q114 qi3 (fun i => ⟨PUnit.unit, q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q109.run i))))))))))⟩) q113 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ P _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ q103 q106) q109)) :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.univ._proof_2 _ qi3) _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ P _ (fun i => q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q109.run i)))))))))))
        (@Transfer.Prog.models_empty q109.stage) (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ q103 q106) q109) :); have q118 := (@Transfer.Prog.models_push q109.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset P) q114
        (HFinset.univ P) (fun i => ⟨PUnit.unit, q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q109.run i))))))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run
        (q55.run (q81.run (q84.run (q101.run (q106.run (q109.run i))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q109.run i))))))))))))) q117 q116 :);
        have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) P _ q108 _ q110 q118 q111 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q119 :) :); have q122 := (@Transfer.tr_ex q106.stage P (fun i => q2 (q9.run (q39.run
        (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run i)))))))))) (fun i => i ∈ HFinset.univ P) (fun (i : ShelfModel.Sample) => fun (x74 : q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run i)))))))))) => @Membership.mem (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run i)))))))))) (Finset (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run i))))))))))) _ (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run i)))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run i)))))))))))) x74) (@Rep.reidx _ q4 _ P _ q103 q106) q121 :); have q127 := (Rep.reidx (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q58 q81) q84) q101) q106 :); have q245 := (fun
        (q123 : Reidx q106.stage) (q124 : ∀ (i : ShelfModel.Sample), @Exists (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (fun (x76 : q2 (q9.run (q39.run (q43.run (q46.run
        (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) => @Membership.mem (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Finset (q2 (q9.run (q39.run
        (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))) _ (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite
        (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))))) x76)) => have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q41 (q43.run (q46.run (q55.run
        (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))) (@Transfer.Prog.models_empty q123.stage) (Rep.reidx q127 q123) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ P _ (fun i => q2 (q9.run (q39.run (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) q128 (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ q103 q106) q123) :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q129 :);
        have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run
        (q84.run (q101.run (q106.run (q123.run i))))))))))) (@Transfer.Prog.models_empty q123.stage) q130 :); have q134 := (fun (q132 : ShelfModel.Sample) => q82 (q84.run (q101.run (q106.run (q123.run q132)))) :); have q137 := (fun
        (q135 : ShelfModel.Sample) => q56 (q81.run (q84.run (q101.run (q106.run (q123.run q135))))) :); have q138 := (@Transfer.Prog.models_assumeProof q123.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q73 q75 (fun i =>
        ⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))⟩) q137 q131 :);
        have q139 := (@Transfer.Prog.models_push q123.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q52) q73 (HFinset.univ q52) (fun i => ⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))))) q131 (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q138) :);
        have q140 := (@Transfer.Prog.models_assumeProof q123.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ q52) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
        (HFinset q52) q73 (HFinset.univ q52)) q57 (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))⟩) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))))) q134 q139 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _
        (HDist.uniform._proof_2 _ q57) _ q140 :); have q142 := (@Transfer.Prog.models_push q123.stage ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist q52) q73 q125 (fun i => ⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (q41 (q43.run (q46.run (q55.run
        (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)
        (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run
        (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))⟩) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run
        (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run i)))))))))))))) (q82 (q84.run (q101.run (q106.run (q123.run i)))))))) q131 q141 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 q52 q125) _ q142 :);
        have q144 := (@Transfer.Prog.models_push q123.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q52) q73 (HDist.measure q125) (fun i => ⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (q41 (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@FProb.uniform (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
        ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run
        (q84.run (q101.run (q106.run (q123.run i))))))))))⟩) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run i)))))))))))))) (q82 (q84.run (q101.run (q106.run (q123.run i))))))))) q131 q143 :); have q224 := (fun (q145 : Obj.El q52) (q146 : Reidx q123.stage) (q147 : (i : ShelfModel.Sample) → q41 (q43.run (q46.run
        (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))
        (q148 : Rep q146.stage q145 q147) => let q149 := (mean (afterSample u q145) :); have q150 := (@instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (q149 - mean u) :); have q151 := (@HMeasure.eval._proof_1 I (HDist.measure (HDist.unif I))
        (afterSample u q145) :); have q154 := (fun (q153 : ShelfModel.Sample) => q102 (q106.run (q123.run (q146.run q153))) :); have q157 := (fun (q155 : ShelfModel.Sample) => q85 (q101.run (q106.run (q123.run (q146.run q155)))) :);
        have q158 := (@Transfer.Prog.models_assumeProof q146.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q93 qi1 (fun i => ⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run
        (q146.run i)))))))))⟩) q157 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q146.stage) (@Rep.reidx _ q4 _ I _ (Rep.reidx q127 q123) q146)) :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.univ._proof_2 _ qi1) _ q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))
        (@Transfer.Prog.models_empty q146.stage) (@Rep.reidx _ q4 _ I _ (Rep.reidx q127 q123) q146) :); have q161 := (@Transfer.Prog.models_push q146.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) q93 (HFinset.univ I)
        (fun i => ⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run (q146.run i)))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) q160 q159 :);
        have q162 := (@Transfer.Prog.models_assumeProof q146.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
        (HFinset I) q93 (HFinset.univ I)) (@HDist.unif._proof_1 _ qi1 qi2) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run (q146.run i)))))))))⟩) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run (q146.run i))))))))))))) q154 q161 :); have q163 := (@Transfer.Prog.models_push q146.stage ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist I) q93 (HDist.unif I) (fun i => ⟨PUnit.unit, q41 (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run
        (q146.run i)))))))))) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run (q146.run i)))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q41 (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))⟩) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (Fintype.ofFinite (q41
        (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))) (q102 (q106.run (q123.run (q146.run i))))))) q160 (Transfer.Prog.rep_read _ _ _ _ _ q152 _ q162) :);
        have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 I (HDist.unif I)) _ q163 :); have q165 := (@Transfer.Prog.models_push q146.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure I) q93
        (HDist.measure (HDist.unif I)) (fun i => ⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (q41 (q43.run (q46.run
        (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (@FProb.uniform (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (@Finset.univ (q41 (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))
        (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run (q146.run i)))))))))⟩) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run
        (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))) (q102 (q106.run (q123.run (q146.run i)))))))) q160 q164 :); have q196 := (fun (q166 : ShelfModel.Stage) => have q194 := (fun (q167 : ShelfModel.Sample → Type)
        (q168 : Rep q166 P q167) => have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ P _ q167 (@Transfer.Prog.models_empty q166) q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q169
        (@Transfer.tr_std q166 Type ℝ) :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q170 :); have q193 := (fun (q172 : Reidx q166) (q173 : (i : ShelfModel.Sample) → q167 (q172.run i) → ℝ)
        (q174 : Rep q172.stage u q173) => have q191 := (fun (q175 : ShelfModel.Sample → Type) (q176 : Rep q172.stage I q175) => have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q175
        (@Transfer.Prog.models_empty q172.stage) q176 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ P _ (fun i => q167 (q172.run i)) q177 (Rep.reidx q168 q172) :); have q179 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q178 :); have q190 := (fun (q180 : Reidx q172.stage) (q181 : (i : ShelfModel.Sample) → q175 (q180.run i) → q167 (q172.run (q180.run i))) (q182 : Rep q180.stage q145 q181) => have q183 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ I _ (fun i => q175 (q180.run i)) (@Transfer.Prog.models_empty q180.stage) (Rep.reidx q176 q180) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ P _ (fun i => q167 (q172.run (q180.run i))) q183
        (Rep.reidx (Rep.reidx q168 q172) q180) :); have q185 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q12 _ u _ (fun i => q173 (q180.run i)) q184 (Rep.reidx q174 q180) :); have q186 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → ρ.1.2) q52 _ q145 _ q181 q185 q182 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q183 (@Transfer.tr_std q180.stage Type ℝ) :); have q188 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q187 :); have q189 := (@Transfer.Prog.fits q180.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℝ)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ℝ) (fun ρ => ρ.1.2 ∘ ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.1.2 → ρ.1.2) q52 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ℝ) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 q93 P) u) q145) (Arr I q6) (fun i => ⟨⟨⟨⟨PUnit.unit, q175 (q180.run i)⟩, q167 (q172.run (q180.run i))⟩, q173 (q180.run i)⟩, q181 i⟩) q186 q188 :); (Transfer.doneBase q180.stage _ q189 :) :);
        (Transfer.discharge _ _ q52 _ _ q179 q190 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q172.stage (Type 1) Type) q191 :) :); (Transfer.discharge _ _ q12 _ _ q171 q193 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q166 (Type 1) Type) q194 :) :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ P _ (fun i => q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run
        (q146.run i)))))))))))) q160 (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ q103 q106) q123) q146) :); have q200 := (Rep.reidx (Rep.reidx (Rep.reidx q199 q106) q123) q146 :);
        have q201 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q12 _ u _ (fun i => q10 (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))) q197 q200 :);
        have q202 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q52 _ q145 _ q147 q201 q148 :); have q203 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q196) _ q202 :);
        have q204 := (@Transfer.Prog.models_push q146.stage ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) (fun ρ => ρ.1.2 → ℝ) (Arr I q6) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure I) q93 (HDist.measure
        (HDist.unif I))) (afterSample u q145) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run
        (q146.run i)))))))))⟩) (@FProb.toFMeasure (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (@FProb.uniform (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run (q146.run i)))))))))) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run (q146.run i)))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q41
        (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))⟩) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (Fintype.ofFinite
        (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))) (q102 (q106.run (q123.run (q146.run i))))))))) (fun i => q10 (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run (q146.run i)))))))))) ∘ q147 i) q165 q203 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q149 _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (q41 (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run (q146.run i)))))))))) (@FProb.toFMeasure (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (@FProb.uniform (q41 (q43.run (q46.run (q55.run (q81.run
        (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run
        (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ =>
        Finset ρ.2) (⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))⟩) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run
        (q146.run i)))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))) (q102 (q106.run (q123.run (q146.run i)))))))) (q10 (q39.run (q43.run (q46.run (q55.run
        (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) ∘ q147 i)) (@Transfer.Prog.models_empty q146.stage) (Transfer.Prog.rep_read _ _ _ _ _ q151 _ q204) :); have q207 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ P _ (fun i => q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (@Transfer.Prog.models_empty q146.stage) (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _
        (@Rep.reidx _ q4 _ P _ q103 q106) q123) q146) :); have q210 := (fun (q209 : ShelfModel.Sample) => q124 (q146.run q209) :); have q212 := (fun (q211 : ShelfModel.Sample) => q107 (q123.run (q146.run q211)) :);
        have q213 := (@Transfer.Prog.models_assumeProof q146.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q114 qi3 (fun i => ⟨PUnit.unit, q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run (q146.run i)))))))))))⟩) q212 q207 :); have q214 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi3) _ q213 :); have q215 := (@Transfer.Prog.models_push q146.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        Finset ρ.2) (HFinset P) q114 (HFinset.univ P) (fun i => ⟨PUnit.unit, q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))⟩) (fun (i : ShelfModel.Sample) =>
        @Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run (q146.run i)))))))))))))) q207 q214 :); have q216 := (@Transfer.Prog.models_assumeProof q146.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ P) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset P) q114 (HFinset.univ P)) (@HDist.unif._proof_1 _ qi3 qi4) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q9.run
        (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))⟩) (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run
        (q146.run i)))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))))) q210 q215 :); have q217 := (@Transfer.Prog.models_push q146.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist P) q114 (HDist.unif P) (fun i => ⟨PUnit.unit, q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))⟩) (fun
        (i : ShelfModel.Sample) => @FProb.uniform (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run
        (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))))) (@HDist.uniform._proof_1
        (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run (q146.run i)))))))))))⟩) (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))))) (q124 (q146.run i))))) q207 (Transfer.Prog.rep_read _ _ _ _ _ q208 _ q216) :); have q218 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HDist.measure._proof_1 P (HDist.unif P)) _ q217 :); have q219 := (@Transfer.Prog.models_push q146.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure P) q114 (HDist.measure (HDist.unif P)) (fun i => ⟨PUnit.unit, q2
        (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run (q146.run i)))))))))))) (@FProb.uniform (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (@Finset.univ (q2 (q9.run (q39.run
        (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run
        (q146.run i)))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q9.run (q39.run (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))⟩) (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))
        (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))))) (q124 (q146.run i)))))) q207 q218 :); have q220 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℝ) q12 _ u _ (fun i => q10 (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))) q219 q200 :); have q221 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (mean u) _ (fun
        (i : ShelfModel.Sample) => @FMeasure.eval (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (@FProb.toFMeasure (q2 (q9.run (q39.run (q43.run (q46.run (q55.run
        (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (@FProb.uniform (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (@Finset.univ (q2
        (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run
        (q146.run i)))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q9.run (q39.run (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))⟩) (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))
        (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))))) (q124 (q146.run i)))))) (q10 (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run (q146.run i)))))))))))) q205 (Transfer.Prog.rep_read _ _ _ _ _ q206 _ q220) :); have q222 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q149 (mean u)) _ q221 :);
        have q223 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q149 - mean u) _ (fun (i : ShelfModel.Sample) => @HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run
        (q146.run i)))))))))) (@FProb.toFMeasure (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (@FProb.uniform (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run (q146.run i)))))))))) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run (q146.run i)))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q41
        (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))⟩) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))) (Fintype.ofFinite
        (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))) (q102 (q106.run (q123.run (q146.run i)))))))) (q10 (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run (q146.run i)))))))))) ∘ q147 i)) (@FMeasure.eval (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (@FProb.toFMeasure (q2 (q9.run (q39.run (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (@FProb.uniform (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))
        (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run (q146.run i)))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2
        (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i)))))))))))⟩) (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run
        (q146.run i)))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))))) (q124 (q146.run i)))))) (q10 (q39.run (q43.run (q46.run (q55.run
        (q81.run (q84.run (q101.run (q106.run (q123.run (q146.run i))))))))))))) (@Transfer.Prog.models_empty q146.stage) q222 :); (Transfer.Prog.rep_read _ _ _ _ _ q150 _ q223 :) :); have q225 := (opack_rep q52 _ (fun z => (mean
        (afterSample u z) - mean u) ^ 2) _ _ (fun (i : ShelfModel.Sample) => fun (z : q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run
        (q84.run (q101.run (q106.run (q123.run i))))))))))) => @HPow.hPow ℝ ℕ ℝ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))) (@FProb.toFMeasure (q41
        (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))) (@FProb.uniform (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))) (@Finset.univ (q41 (q43.run (q46.run
        (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk
        ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))⟩)
        (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))) (q102 (q106.run
        (q123.run i))))))) (q10 (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))) ∘ z)) (@FMeasure.eval (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i))))))))))) (@FProb.toFMeasure (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@FProb.uniform (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run i))))))))))) (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run
        (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
        (⟨PUnit.unit, q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))⟩) (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))))) (q124 i))))) (q10 (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run i)))))))))))) 2) q130 (@Transfer.tr_std q123.stage Type ℝ) q224 :); have q226 := (@Transfer.Prog.models_push q123.stage ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) (fun ρ => ρ.1.2 → ℝ) (Arr q52 q6)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q52) q73 (HDist.measure q125)) (error u) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (⟨PUnit.unit, q41
        (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))⟩) (@FProb.toFMeasure (q41 (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@FProb.uniform (q41 (q43.run (q46.run
        (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run
        (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run
        (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk
        ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))⟩) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))))) (q82 (q84.run (q101.run (q106.run (q123.run i)))))))))) (fun (i : ShelfModel.Sample) => fun
        (z : q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) => @HPow.hPow ℝ ℕ ℝ _
        (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))) (@FProb.toFMeasure (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i))))))))) (@FProb.uniform (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))
        (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk
        ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))⟩) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run i))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))) (q102 (q106.run (q123.run i))))))) (q10 (q39.run (q43.run (q46.run (q55.run (q81.run
        (q84.run (q101.run (q106.run (q123.run i))))))))) ∘ z)) (@FMeasure.eval (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@FProb.toFMeasure (q2 (q9.run (q39.run (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@FProb.uniform (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@Finset.univ (q2 (q9.run
        (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))))
        (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q9.run (q39.run (q43.run (q46.run (q55.run
        (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))⟩) (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))))) (q124 i))))) (q10 (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))) 2) q144 q225 :);
        have q227 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (mean (I := q52) (error u)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2
        (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@FProb.toFMeasure (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run
        (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@FProb.uniform (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run
        (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run
        (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run
        (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
        (⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))⟩) (@Finset.univ (q41
        (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q41 (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))))) (q82 (q84.run (q101.run (q106.run
        (q123.run i))))))))) (fun (z : q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))) → q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) =>
        @HPow.hPow ℝ ℕ ℝ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))) (@FProb.toFMeasure (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run i))))))))) (@FProb.uniform (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
        ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))⟩) (@Finset.univ (q41 (q43.run (q46.run (q55.run (q81.run
        (q84.run (q101.run (q106.run (q123.run i))))))))) (Fintype.ofFinite (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))) (q102 (q106.run (q123.run i))))))) (q10 (q39.run (q43.run (q46.run
        (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))) ∘ z)) (@FMeasure.eval (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@FProb.toFMeasure (q2 (q9.run
        (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (@FProb.uniform (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))
        (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q9.run (q39.run (q43.run
        (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))⟩) (@Finset.univ (q2 (q9.run (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i))))))))))) (Fintype.ofFinite (q2 (q9.run
        (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))))) (q124 i))))) (q10 (q39.run (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))))) 2))
        (@Transfer.Prog.models_empty q123.stage) (Transfer.Prog.rep_read _ _ _ _ _ q126 _ q226) :); have q230 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 16 _ (fun i => Nat.cast 16) (@Transfer.Prog.models_empty q123.stage)
        (@Transfer.tr_std q123.stage ℝ (Nat.cast 16)) :); have q231 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q128 :); have q232 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q41
        (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run (q123.run i)))))))))) (@Transfer.Prog.models_empty q123.stage) q231 :); have q233 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast
        (hcard I)) _ q232 :); have q234 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run (q106.run
        (q123.run i))))))))))) q230 q233 :); have q235 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (16 / hnatCast (hcard I)) _ (fun i => Nat.cast 16 / Nat.cast (Nat.card (q41 (q43.run (q46.run (q55.run (q81.run (q84.run (q101.run
        (q106.run (q123.run i))))))))))) q227 (Transfer.Prog.rep_read _ _ _ _ _ q229 _ q234) :); have q236 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q235 :); have q243 := (fun (q237 : ShelfModel.Sample) =>
        let q238 := (q101.run (q106.run (q123.run q237)) :); let q239 := (q81.run (q84.run q238) :); let q240 := (q55.run q239 :); let q241 := (q46.run q240 :); (@q0 _ _ (q40 (q43.run q241)) _ (q44 q241) (q47 q240) (q56 q239) (q82
        (q84.run q238)) (q85 q238) (q102 (q106.run (q123.run q237))) (q107 (q123.run q237)) (q124 q237) :) :); (Transfer.doneBase q123.stage _ (Transfer.finish _ _ q236 q243) :) :); (Transfer.dischargeProof _ _ _ (id
        (@HDist.unif._proof_1 _ qi3 qi4)) _ q122 q245 :) :); (Transfer.dischargeProof _ _ _ qi3 _ (Transfer.tr_fact (IsHFinite P) _ q105) q247 :) :); (Transfer.dischargeProof _ _ _ (id (@HDist.unif._proof_1 _ qi1 qi2)) _ q100 q249 :) :);
        (Transfer.dischargeProof _ _ _ qi1 _ q83 q251 :) :); (Transfer.dischargeProof _ _ _ (id q57) _ q80 q252 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteArr _ _ qi1 qi3)) _ (Transfer.tr_fact (IsHFinite q52) _ q54) q254 :) :);
        (Transfer.dischargeProof _ _ _ np _ q45 q256 :) :); (Transfer.dischargeProof _ _ _ ni _ (Transfer.tr_nonempty _ _ q42) q257 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39.stage (Type 1) Type) q259 :) :);
        (Transfer.dischargeProof _ _ _ h _ q38 q261 :) :); (Transfer.discharge _ _ q12 _ _ q8 q262 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q263 :)
      exact Transfer.doneClose _ _ q265); rename_i qc4 qc3 qc2 qc1 qc0; clear I P qc4 qc3 qc2 qc1 mean_error qc0 u h ni np; intro P u h I ni np capture capture _ capture _ capture)
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite P
  have e : Fintype.ofFinite (I → P) = (inferInstance : Fintype (I → P)) :=
    Subsingleton.elim _ _
  simp only [FProb.eval_uniform]
  rw [e]
  simpa [Fintype.expect_eq_sum_div_card] using
    sample_variance I u (by simpa using h)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
private lemma pass_all (hc : hcard I ≤ tinyHorizon)
    (cost : (ℕ → ℕ) → (I ⟶ᵢ fixed ℝ)) (hc0 : ∀ k i, 0 ≤ cost k i)
    {ε : ℝˢ} (he : 0 < ε) (small : ∀ k, mean (cost k) ≺ ε) :
    ∃ i : I, ∀ k, cost k i ≤ ε := by
  classical
  let q k : IPred I := Transfer.Prog.read ((_ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) × ℝ) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ i => (delta% (delta% ρ.1).2) i ≤ (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ℝ) (Arr I (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) (cost k)) ε) (IPred I) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :);
                              have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q20 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℝ) (q9 : Rep q7.stage (cost k) q8) =>
                              have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                              have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) (Arr I (fixed ℝ)) _ (cost k) _ q8 q12 q9 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                              (fun i => Prop) q12 (@Transfer.tr_std q7.stage Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q18 := (fun (q10 : ShelfModel.Sample → ℝ)
                              (q11 : Rep q7.stage ε q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ε _ q10 q13 q11 :); have q17 := (@Transfer.Prog.fits q7.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × ℝ)
                              (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ≤ ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (Arr I
                              (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (cost k)) ε) (IPred I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩, q10 i⟩) q14 q16 :);
                              (Transfer.doneBase q7.stage _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q18 :) :); (Transfer.discharge _ _ (Arr I (fixed ℝ)) _ _ q6 q20 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
                            exact Transfer.doneClose _ _ q24))
  have win k i : i ∈ q k ↔ cost k i ≤ ε := by unfold q; (suffices qqq0 : ∀ {I : Type} (capture : I → ℝ) {ε : ℝ} (i : I), (fun i => capture i ≤ ε) i ↔ capture i ≤ ε from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            let qq4 := GermKit.U.standard Type
                                                            let qq6 := fixed ℝ
                                                            let qq12 := Arr I qq6
                                                            let qq18 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ℝ) qq6 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) qq12
                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty I) (cost k)) ε
                                                            have qq41 := fun (qq19 : ShelfModel.Stage) => have qq39 := (fun (qq20 : ShelfModel.Sample → Type) (qq21 : Rep qq19 I qq20) => have qq22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) qq4 _ I _ qq20 (@Transfer.Prog.models_empty qq19) qq21 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => ℝ) qq22
                                                              (@Transfer.tr_std qq19 Type ℝ) :); have qq24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq23 :); have qq38 := (fun (qq25 : Reidx qq19)
                                                              (qq26 : (i : ShelfModel.Sample) → qq20 (qq25.run i) → ℝ) (qq27 : Rep qq25.stage (cost k) qq26) => have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i =>
                                                              qq20 (qq25.run i)) (@Transfer.Prog.models_empty qq25.stage) (Rep.reidx qq21 qq25) :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) qq12 _
                                                              (cost k) _ qq26 qq30 qq27 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (fixed Prop) _ (fun i => Prop) qq30 (@Transfer.tr_std qq25.stage Type Prop) :);
                                                              have qq34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq33 :); have qq36 := (fun (qq28 : ShelfModel.Sample → ℝ) (qq29 : Rep qq25.stage ε qq28) =>
                                                              have qq32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq6 _ ε _ qq28 qq31 qq29 :); have qq35 := (@Transfer.Prog.fits qq25.stage
                                                              ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × ℝ) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ≤ ρ.2) qq18 (IPred I) (fun i => ⟨⟨⟨PUnit.unit, qq20
                                                              (qq25.run i)⟩, qq26 i⟩, qq28 i⟩) qq32 qq34 :); (Transfer.doneBase qq25.stage _ qq35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq25.stage Type ℝ) qq36 :) :);
                                                              (Transfer.discharge _ _ qq12 _ _ qq24 qq38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq19 (Type 1) Type) qq39 :)
                                                            have qq42 := Transfer.doneClose _ _ qq41
                                                            let qq43 := Transfer.Prog.read ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × ℝ) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ≤ ρ.2) qq18 (IPred I) qq42
                                                            have qq71 := fun (qq1 : ShelfModel.Stage) => have qq69 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) qq4 _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => ℝ) qq5
                                                              (@Transfer.tr_std qq1 Type ℝ) :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq7 :); have qq68 := (fun (qq9 : Reidx qq1)
                                                              (qq10 : (i : ShelfModel.Sample) → qq2 (qq9.run i) → ℝ) (qq11 : Rep qq9.stage (cost k) qq10) => have qq66 := (fun (qq13 : ShelfModel.Sample → ℝ) (qq14 : Rep qq9.stage ε qq13) =>
                                                              have qq64 := (fun (qq15 : Reidx qq9.stage) (qq16 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq15.run i))) (qq17 : Rep qq15.stage i qq16) =>
                                                              have qq44 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq9.run (qq15.run i))) (@Transfer.Prog.models_empty qq15.stage) (Rep.reidx
                                                              (Rep.reidx qq3 qq9) qq15) :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) qq12 _ (cost k) _ (fun i => qq10 (qq15.run i)) qq44 (Rep.reidx qq11 qq15) :);
                                                              have qq46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq6 _ ε _ (fun i => qq13 (qq15.run i)) qq45 (Rep.reidx qq14 qq15) :); have qq47 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) qq4 _ (fixed Prop) _ (fun i => Prop) qq44 (@Transfer.tr_std qq15.stage Type Prop) :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I
                                                              (fixed Prop)) _ qq43 _ (fun i i_1 => qq10 (qq15.run i) i_1 ≤ qq13 (qq15.run i)) qq47 (Transfer.Prog.rep_read _ _ _ _ _ qq42 _ qq46) :); have qq49 := (Transfer.Prog.models_push _
                                                              (fun ρ => ρ.1.1.2) I _ i _ qq16 qq48 qq17 :); have qq50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) qq43 i) _ qq49 :);
                                                              have qq51 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval qq43 i) _ (fun i => qq10 (qq15.run i) (qq16 i) ≤ qq13 (qq15.run i))
                                                              (@Transfer.Prog.models_empty qq15.stage) qq50 :); have qq52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq51 :); have qq53 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) qq4 _ qq6 _ (fun i => ℝ) qq44 (@Transfer.tr_std qq15.stage Type ℝ) :); have qq54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq12 _ (cost k) _ (fun i => qq10
                                                              (qq15.run i)) qq53 (Rep.reidx qq11 qq15) :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ qq16 qq54 qq17 :);
                                                              have qq56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6 (cost k) i) _ qq55 :); have qq57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq6 _ (ieval (cost k) i) _
                                                              (fun i => qq10 (qq15.run i) (qq16 i)) (@Transfer.Prog.models_empty qq15.stage) qq56 :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq6 _ ε _ (fun i => qq13
                                                              (qq15.run i)) qq57 (Rep.reidx qq14 qq15) :); have qq59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq58 :); have qq62 := (fun (qq60 : ShelfModel.Sample) => @qqq0
                                                              (qq2 (qq9.run (qq15.run qq60))) (qq10 (qq15.run qq60)) (qq13 (qq15.run qq60)) (qq16 qq60) :); have qq63 := (Transfer.finish _ _ (Transfer.tr_iff
                                                              (i ∈ qq43) _ _ _ qq52 qq59) qq62 :); (Transfer.doneBase qq15.stage _ qq63 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx qq3 qq9) qq64 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                              (@Transfer.tr_std qq9.stage Type ℝ) qq66 :) :); (Transfer.discharge _ _ qq12 _ _ qq8 qq68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq69 :)
                                                            exact Transfer.doneClose _ _ qq71); rename_i qqc1 qqc0; clear I qqc1 qqc0 pass_all hc cost hc0 ε he small q i; intro I capture ε i); rfl
  simp_rw [← win]
  refine strong_sat inferInstance hc q fun a => ?_
  obtain ⟨f,pos,b,tiny⟩ : ∃ f : I ⟶ᵢ fixed ℝ, (∀ i, 0 ≤ f i) ∧
      (∀ k ∈ a, ∀ i, cost k i ≤ f i) ∧ mean f ≺ ε := by
    induction a using Finset.induction_on with
    | empty =>
      let f : I ⟶ᵢ fixed ℝ := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ℝ) (fun ρ x => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Arr I (fixed ℝ)) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have qq10 := fun (qq1 : ShelfModel.Stage) => have qq8 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                     (GermKit.U.standard Type) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq4
                                     (@Transfer.tr_std qq1 Type ℝ) :); have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq7 := (@Transfer.Prog.fits qq1 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (fun ρ x =>
                                     0) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Arr I (fixed ℝ)) (fun i => ⟨PUnit.unit, qq2 i⟩) qq4 qq6 :); (Transfer.doneBase qq1 _ qq7 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq8 :)
                                   exact Transfer.doneClose _ _ qq10))
      refine ⟨f, by unfold f; (suffices qqq0 : ∀ {I : Type} (i : I), OfNat.ofNat (nat_lit 0) ≤ (fun (x : I) => OfNat.ofNat (α := ℝ) (nat_lit 0)) i from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let qq9 := Arr I (fixed ℝ)
                                  have qq19 := fun (qq10 : ShelfModel.Stage) => have qq17 := (fun (qq11 : ShelfModel.Sample → Type) (qq12 : Rep qq10 I qq11) => have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                    (GermKit.U.standard Type) _ I _ qq11 (@Transfer.Prog.models_empty qq10) qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq13
                                    (@Transfer.tr_std qq10 Type ℝ) :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq14 :); have qq16 := (@Transfer.Prog.fits qq10 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ)
                                    (fun ρ x => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) qq9 (fun i => ⟨PUnit.unit, qq11 i⟩) qq13 qq15 :); (Transfer.doneBase qq10 _ qq16 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq10 (Type 1) Type) qq17 :)
                                  have qq20 := Transfer.doneClose _ _ qq19
                                  let qq21 := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (fun ρ x => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) qq9 qq20
                                  have qq36 := fun (qq1 : ShelfModel.Stage) => have qq34 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq29 := (fun (qq4 : Obj.El I) (qq5 : Reidx qq1)
                                    (qq6 : (i : ShelfModel.Sample) → qq2 (qq5.run i)) (qq7 : Rep qq5.stage qq4 qq6) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
                                    (@Transfer.Prog.models_empty qq5.stage) (@Transfer.tr_std qq5.stage ℝ 0) :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq5.run i))
                                    (@Transfer.Prog.models_empty qq5.stage) (Rep.reidx qq3 qq5) :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq22
                                    (@Transfer.tr_std qq5.stage Type ℝ) :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq9 _ qq21 _ (fun i x => 0) qq23 (Transfer.Prog.rep_read _ _ _ _ _ qq20 _ qq22) :);
                                    have qq25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq4 _ qq6 qq24 qq7 :); have qq26 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) qq21 qq4) _ qq25 :);
                                    have qq27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval qq21 qq4) _ (fun i => 0) qq8 qq26 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq27 :) :);
                                    have qq30 := (@Transfer.tr_all qq1 I qq2 (fun i => 0 ≤ ieval qq21 i) (fun (i : ShelfModel.Sample) => fun (x23 : qq2 i) => @LE.le ℝ _ 0 0) qq3 qq29 :); have qq32 := (fun (qq31 : ShelfModel.Sample) => @qqq0
                                    (qq2 qq31) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq30 qq32) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq34 :)
                                  exact Transfer.doneClose _ _ qq36); rename_i qqc1 qqc0; clear I qqc1 qqc0 pass_all hc cost hc0 small q win f; intro I); simp, by simp, ?_⟩
      have : mean f = 0 := by unfold f; (suffices qqq0 : ∀ {I : Type} [inst : Finite I] (capture : ∃ (i : I), @Membership.mem I (Finset I) (@SetLike.instMembership (Finset I) I (@Finset.instSetLike I)) (@Finset.univ I (@Fintype.ofFinite I
                                           (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun
                                           (ρ : PUnit.{1}) => Type) PUnit.unit I) inst)))) i), @Eq Real (@FMeasure.eval I (@FProb.toFMeasure I (@FProb.uniform I (@Finset.univ I (@Fintype.ofFinite I (HFinset.univ._proof_1 (@Subtype.mk
                                           (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) inst))))
                                           (HDist.uniform._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma
                                           (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) => ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership
                                           (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2)
                                           (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) (@Finset.univ I (@Fintype.ofFinite I (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun
                                           (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) inst))))) capture)))) fun (x : I) => @OfNat.ofNat Real (nat_lit 0)
                                           (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            rename_i qqi1 qqi2
                                            let qq14 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I
                                            let qq24 := Arr I (fixed ℝ)
                                            have qq34 := fun (qq25 : ShelfModel.Stage) => have qq32 := (fun (qq26 : ShelfModel.Sample → Type) (qq27 : Rep qq25 I qq26) => have qq28 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                              (GermKit.U.standard Type) _ I _ qq26 (@Transfer.Prog.models_empty qq25) qq27 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i =>
                                              ℝ) qq28 (@Transfer.tr_std qq25 Type ℝ) :); have qq30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq29 :); have qq31 := (@Transfer.Prog.fits qq25 ((_ : PUnit.{1}) × Type)
                                              (fun ρ => ρ.2 → ℝ) (fun ρ x => 0) qq14 qq24 (fun i => ⟨PUnit.unit, qq26 i⟩) qq28 qq30 :); (Transfer.doneBase qq25 _ qq31 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq25 (Type 1) Type) qq32 :)
                                            have qq35 := Transfer.doneClose _ _ qq34
                                            let qq36 := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (fun ρ x => 0) qq14 qq24 qq35
                                            have qq37 := @HMeasure.eval._proof_1 I (HDist.measure (HDist.unif I)) qq36
                                            have qq40 := HDist.uniform._proof_2 _ (@HDist.unif._proof_1 _ qqi1 qqi2)
                                            have qq60 := fun (qq1 : ShelfModel.Stage) => have qq58 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.tr_fact (IsHFinite I) _
                                              (@Transfer.Prog.tr_readProp qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) :); have qq57 := (fun (qq5 : Reidx qq1)
                                              (qq6 : ∀ (i : ShelfModel.Sample), Finite (qq2 (qq5.run i))) => have qq20 := (fun (qq7 : Obj.El I) (qq8 : Reidx qq5.stage) (qq9 : (i : ShelfModel.Sample) → qq2 (qq5.run (qq8.run i)))
                                              (qq10 : Rep qq8.stage qq7 qq9) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq5.run (qq8.run i)))
                                              (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx (Rep.reidx qq3 qq5) qq8) :); have qq13 := (fun (qq12 : ShelfModel.Sample) => qq6 (qq8.run qq12) :);
                                              have qq15 := (@Transfer.Prog.models_assumeProof qq8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ qq14 qqi1 (fun i => ⟨PUnit.unit, qq2 (qq5.run (qq8.run i))⟩) qq13 qq11 :);
                                              have qq16 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qqi1) _ qq15 :); have qq17 := (@Transfer.Prog.models_push qq8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                                              (HFinset I) qq14 (HFinset.univ I) (fun i => ⟨PUnit.unit, qq2 (qq5.run (qq8.run i))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (qq2 (qq5.run (qq8.run i))) (Fintype.ofFinite (qq2 (qq5.run
                                              (qq8.run i))))) qq11 qq16 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ qq7 _ qq9 qq17 qq10 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq18 :) :);
                                              have qq21 := (@Transfer.tr_ex qq5.stage I (fun i => qq2 (qq5.run i)) (fun i => i ∈ HFinset.univ I) (fun (i : ShelfModel.Sample) => fun (x23 : qq2 (qq5.run i)) => @Membership.mem (qq2
                                              (qq5.run i)) (Finset (qq2 (qq5.run i))) _ (@Finset.univ (qq2 (qq5.run i)) (Fintype.ofFinite (qq2 (qq5.run i)))) x23) (Rep.reidx qq3 qq5) qq20 :); have qq55 := (fun (qq22 : Reidx qq5.stage)
                                              (qq23 : ∀ (i : ShelfModel.Sample), @Exists (qq2 (qq5.run (qq22.run i))) (fun (x25 : qq2 (qq5.run (qq22.run i))) => @Membership.mem (qq2 (qq5.run (qq22.run i))) (Finset (qq2 (qq5.run
                                              (qq22.run i)))) _ (@Finset.univ (qq2 (qq5.run (qq22.run i))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run i))))) x25)) => let qq38 := (qq22.stage :); have qq39 := (Transfer.Prog.models_push _
                                              (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq5.run (qq22.run i))) (@Transfer.Prog.models_empty qq38) (Rep.reidx (Rep.reidx qq3 qq5) qq22) :); have qq42 := (fun
                                              (qq41 : ShelfModel.Sample) => qq6 (qq22.run qq41) :); have qq43 := (@Transfer.Prog.models_assumeProof qq38 ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ qq14 qqi1 (fun i => ⟨PUnit.unit, qq2
                                              (qq5.run (qq22.run i))⟩) qq42 qq39 :); have qq44 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qqi1) _ qq43 :); have qq45 := (@Transfer.Prog.models_push qq38
                                              ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) qq14 (HFinset.univ I) (fun i => ⟨PUnit.unit, qq2 (qq5.run (qq22.run i))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (qq2 (qq5.run
                                              (qq22.run i))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run i))))) qq39 qq44 :); have qq46 := (@Transfer.Prog.models_assumeProof qq38 ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
                                              ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) qq14 (HFinset.univ I)) (@HDist.unif._proof_1 _ qqi1 qqi2) (fun
                                              (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, qq2 (qq5.run (qq22.run i))⟩) (@Finset.univ (qq2 (qq5.run (qq22.run i))) (Fintype.ofFinite (qq2
                                              (qq5.run (qq22.run i)))))) qq23 qq45 :); have qq47 := (@Transfer.Prog.models_push qq38 ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist I) qq14 (HDist.unif I) (fun i => ⟨PUnit.unit, qq2
                                              (qq5.run (qq22.run i))⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (qq2 (qq5.run (qq22.run i))) (@Finset.univ (qq2 (qq5.run (qq22.run i))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run i)))))
                                              (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, qq2 (qq5.run
                                              (qq22.run i))⟩) (@Finset.univ (qq2 (qq5.run (qq22.run i))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run i)))))) (qq23 i)))) qq39 (Transfer.Prog.rep_read _ _ _ _ _ qq40 _ qq46) :);
                                              have qq48 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 I (HDist.unif I)) _ qq47 :); have qq49 := (@Transfer.Prog.models_push qq38 ((_ : PUnit.{1}) × Type) (fun ρ =>
                                              FMeasure ρ.2) (HMeasure I) qq14 (HDist.measure (HDist.unif I)) (fun i => ⟨PUnit.unit, qq2 (qq5.run (qq22.run i))⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (qq2 (qq5.run (qq22.run i)))
                                              (@FProb.uniform (qq2 (qq5.run (qq22.run i))) (@Finset.univ (qq2 (qq5.run (qq22.run i))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run i))))) (@HDist.uniform._proof_1 (@Subtype.mk
                                              ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, qq2 (qq5.run (qq22.run i))⟩) (@Finset.univ (qq2
                                              (qq5.run (qq22.run i))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run i)))))) (qq23 i))))) qq39 qq48 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) qq24 _ qq36 _ (fun i x =>
                                              0) qq49 (@Transfer.Prog.rep_read qq38 _ _ _ qq14 qq24 qq35 _ qq39) :); have qq51 := (Transfer.tr_eq _ _ (mean qq36) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ qq37 _ qq50)
                                              (@Transfer.tr_std qq38 ℝ 0) :); have qq53 := (fun (qq52 : ShelfModel.Sample) => @qqq0 _ (qq6 (qq22.run qq52)) (qq23 qq52) :); (Transfer.doneBase qq38 _ (Transfer.finish _ _ qq51 qq53) :) :);
                                              (Transfer.dischargeProof _ _ _ (id (@HDist.unif._proof_1 _ qqi1 qqi2)) _ qq21 qq55 :) :); (Transfer.dischargeProof _ _ _ qqi1 _ qq4 qq57 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq58 :)
                                            exact Transfer.doneClose _ _ qq60); rename_i qqc1 qqc0; clear I qqc1 qqc0 pass_all hc cost hc0 small q win f; intro I _ capture); simp [FProb.eval_uniform]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qqi1 qqi2
       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let qq5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
       let qq6 := Tropic.Step.two qq5
       have qq9 := fun (qq7 : Tropic.Good qq5 false false ε) => @Iff.mp (0 < ε) (¬Tropic.Good qq5 true true ε) (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) ε) he (Tropic.Step.of_zero qq5 ε true qq7)
       have qq10 := fun (qq3 : Tropic.Cmp qq5 qq6 ε (mean f)) => Tropic.Step.cmp_link _ _ _ _ qq3 qq9 this
       have qq11 := @Iff.mpr _ (¬Tropic.Cmp qq5 qq6 ε (mean f)) (Iff.refl (¬Grow 2 ε (mean f))) qq10
       exact Classical.byContradiction (fun (qq1 : ¬Much 2 (mean f) ε) => qq1 qq11))
    | @insert k a _ ih =>
      obtain ⟨f,pos,b,tiny⟩ := ih
      let g : I ⟶ᵢ fixed ℝ := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) × ((delta% (delta% ρ.1).2) → ℝ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℝ) (fun ρ i =>
        (delta% (delta% ρ.1).2) i + (delta% ρ.2) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) (fun ρ => (delta% (delta% ρ.1).2) → ℝ) (Arr I (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        (delta% ρ.2) → ℝ) (Arr I (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) f) (cost k)) (Arr I (fixed ℝ)) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   let qq10 := Arr I (fixed ℝ)
                                   have qq27 := fun (qq1 : ShelfModel.Stage) => have qq25 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                     (GermKit.U.standard Type) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq4
                                     (@Transfer.tr_std qq1 Type ℝ) :); have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq24 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) → ℝ)
                                     (qq9 : Rep qq7.stage (cost k) qq8) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage)
                                     (Rep.reidx qq3 qq7) :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq11 (@Transfer.tr_std qq7.stage Type ℝ) :);
                                     have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq12 :); have qq23 := (fun (qq14 : Reidx qq7.stage) (qq15 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq14.run i)) → ℝ)
                                     (qq16 : Rep qq14.stage f qq15) => have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq7.run (qq14.run i))) (@Transfer.Prog.models_empty qq14.stage)
                                     (Rep.reidx (Rep.reidx qq3 qq7) qq14) :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) qq10 _ f _ qq15 qq17 qq16 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) qq10 _
                                     (cost k) _ (fun i => qq8 (qq14.run i)) qq18 (Rep.reidx qq9 qq14) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq17
                                     (@Transfer.tr_std qq14.stage Type ℝ) :); have qq21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq20 :); have qq22 := (@Transfer.Prog.fits qq14.stage
                                     ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ i => ρ.1.2 i + ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) qq10
                                     (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) f) (cost k)) qq10 (fun i =>
                                     ⟨⟨⟨PUnit.unit, qq2 (qq7.run (qq14.run i))⟩, qq15 i⟩, qq8 (qq14.run i)⟩) qq19 qq21 :); (Transfer.doneBase qq14.stage _ qq22 :) :); (Transfer.discharge _ _ qq10 _ _ qq13 qq23 :) :);
                                     (Transfer.discharge _ _ qq10 _ _ qq6 qq24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq25 :)
                                   exact Transfer.doneClose _ _ qq27))
      have e (i) : g i = f i + cost k i := by unfold g; (suffices qqq0 : ∀ {I : Type} (f capture : I → ℝ) (i : I), (fun i => f i + capture i) i = f i + capture i from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            let qq4 := GermKit.U.standard Type
                                                            let qq6 := fixed ℝ
                                                            let qq12 := Arr I qq6
                                                            let qq22 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) qq12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) qq12
                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty I) f) (cost k)
                                                            have qq48 := fun (qq23 : ShelfModel.Stage) => have qq46 := (fun (qq24 : ShelfModel.Sample → Type) (qq25 : Rep qq23 I qq24) => have qq26 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) qq4 _ I _ qq24 (@Transfer.Prog.models_empty qq23) qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => ℝ) qq26
                                                              (@Transfer.tr_std qq23 Type ℝ) :); have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq27 :); have qq45 := (fun (qq29 : Reidx qq23)
                                                              (qq30 : (i : ShelfModel.Sample) → qq24 (qq29.run i) → ℝ) (qq31 : Rep qq29.stage (cost k) qq30) => have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i =>
                                                              qq24 (qq29.run i)) (@Transfer.Prog.models_empty qq29.stage) (Rep.reidx qq25 qq29) :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => ℝ) qq32
                                                              (@Transfer.tr_std qq29.stage Type ℝ) :); have qq34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq33 :); have qq44 := (fun (qq35 : Reidx qq29.stage)
                                                              (qq36 : (i : ShelfModel.Sample) → qq24 (qq29.run (qq35.run i)) → ℝ) (qq37 : Rep qq35.stage f qq36) => have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _
                                                              (fun i => qq24 (qq29.run (qq35.run i))) (@Transfer.Prog.models_empty qq35.stage) (Rep.reidx (Rep.reidx qq25 qq29) qq35) :); have qq39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              ρ.2 → ℝ) qq12 _ f _ qq36 qq38 qq37 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) qq12 _ (cost k) _ (fun i => qq30 (qq35.run i)) qq39
                                                              (Rep.reidx qq31 qq35) :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => ℝ) qq38 (@Transfer.tr_std qq35.stage Type ℝ) :);
                                                              have qq42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq41 :); have qq43 := (@Transfer.Prog.fits qq35.stage
                                                              ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ i => ρ.1.2 i + ρ.2 i) qq22 qq12 (fun i => ⟨⟨⟨PUnit.unit, qq24 (qq29.run
                                                              (qq35.run i))⟩, qq36 i⟩, qq30 (qq35.run i)⟩) qq40 qq42 :); (Transfer.doneBase qq35.stage _ qq43 :) :); (Transfer.discharge _ _ qq12 _ _ qq34 qq44 :) :);
                                                              (Transfer.discharge _ _ qq12 _ _ qq28 qq45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq23 (Type 1) Type) qq46 :)
                                                            have qq49 := Transfer.doneClose _ _ qq48
                                                            let qq50 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ i => ρ.1.2 i + ρ.2 i) qq22 qq12 qq49
                                                            have qq59 := @instAddHy._proof_1 ℝ Real.instAdd (ieval f i) (ieval (cost k) i)
                                                            have qq79 := fun (qq1 : ShelfModel.Stage) => have qq77 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) qq4 _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => ℝ) qq5
                                                              (@Transfer.tr_std qq1 Type ℝ) :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq7 :); have qq76 := (fun (qq9 : Reidx qq1)
                                                              (qq10 : (i : ShelfModel.Sample) → qq2 (qq9.run i) → ℝ) (qq11 : Rep qq9.stage f qq10) => have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2
                                                              (qq9.run i)) (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq3 qq9) :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => ℝ) qq13
                                                              (@Transfer.tr_std qq9.stage Type ℝ) :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq14 :); have qq75 := (fun (qq16 : Reidx qq9.stage)
                                                              (qq17 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq16.run i)) → ℝ) (qq18 : Rep qq16.stage (cost k) qq17) => have qq73 := (fun (qq19 : Reidx qq16.stage)
                                                              (qq20 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq16.run (qq19.run i)))) (qq21 : Rep qq19.stage i qq20) => have qq51 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq9) qq16) qq19 :);
                                                              have qq52 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq9.run (qq16.run (qq19.run i)))) (@Transfer.Prog.models_empty qq19.stage) qq51 :);
                                                              have qq53 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) qq12 _ f _ (fun i => qq10 (qq16.run (qq19.run i))) qq52 (Rep.reidx (Rep.reidx qq11 qq16) qq19) :);
                                                              have qq54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) qq12 _ (cost k) _ (fun i => qq17 (qq19.run i)) qq53 (Rep.reidx qq18 qq19) :);
                                                              have qq55 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => ℝ) qq52 (@Transfer.tr_std qq19.stage Type ℝ) :); have qq56 := (Transfer.Prog.models_push _
                                                              (fun ρ => ρ.1.2 → ρ.2) qq12 _ qq50 _ (fun i i_1 => qq10 (qq16.run (qq19.run i)) i_1 + qq17 (qq19.run i) i_1) qq55 (Transfer.Prog.rep_read _ _ _ _ _ qq49 _ qq54) :);
                                                              have qq57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ qq20 qq56 qq21 :); have qq58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6 qq50 i) _ qq57 :);
                                                              have qq60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq12 _ f _ (fun i => qq10 (qq16.run (qq19.run i))) qq55 (Rep.reidx (Rep.reidx qq11 qq16) qq19) :);
                                                              have qq61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ qq20 qq60 qq21 :); have qq62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6 f i) _ qq61 :);
                                                              have qq63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq6 _ (ieval f i) _ (fun i => qq10 (qq16.run (qq19.run i)) (qq20 i)) (@Transfer.Prog.models_empty qq19.stage) qq62 :);
                                                              have qq64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq12 _ (cost k) _ (fun i => qq17 (qq19.run i)) qq55 (Rep.reidx qq18 qq19) :);
                                                              have qq65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ qq20 qq64 qq21 :); have qq66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6
                                                              (cost k) i) _ qq65 :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq6 _ (ieval (cost k) i) _ (fun i => qq17 (qq19.run i) (qq20 i)) qq63 qq66 :);
                                                              have qq68 := (Transfer.tr_eq _ _ (ieval qq50 i) _ _ _ qq58 (Transfer.Prog.rep_read _ _ _ _ _ qq59 _ qq67) :); have qq71 := (fun (qq69 : ShelfModel.Sample) => @qqq0 (qq2 (qq9.run
                                                              (qq16.run (qq19.run qq69)))) (qq10 (qq16.run (qq19.run qq69))) (qq17 (qq19.run qq69)) (qq20 qq69) :); (Transfer.doneBase qq19.stage _ (Transfer.finish _ _ qq68 qq71) :) :);
                                                              (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq9) qq16) qq73 :) :); (Transfer.discharge _ _ qq12 _ _ qq15 qq75 :) :); (Transfer.discharge _ _ qq12 _ _ qq8 qq76 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq77 :)
                                                            exact Transfer.doneClose _ _ qq79); rename_i qqc2 qqc1 _; clear I qqc2 qqc1 pass_all hc cost hc0 small q win f pos b tiny g i; intro I f capture i); rfl
      refine ⟨g, fun i => (e i).symm ▸ add_nonneg (pos _) (hc0 _ _), ?_, ?_⟩
      · intro l hl i; rw [e]
        rcases Finset.mem_insert.mp hl with rfl|h
        · exact le_add_of_nonneg_left (pos _)
        · exact (b _ h _).trans (le_add_of_nonneg_right (hc0 _ _))
      · have : mean g = mean f + mean (cost k) := by
          unfold g; (suffices qqq0 : ∀ {I : Type} [inst : Finite I] (capture : ∃ (i : I), @Membership.mem I (Finset I) (@SetLike.instMembership (Finset I) I (@Finset.instSetLike I)) (@Finset.univ I (@Fintype.ofFinite I
                       (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                       Type) PUnit.unit I) inst)))) i) (f capture_1 : I → Real), @Eq Real (@FMeasure.eval I (@FProb.toFMeasure I (@FProb.uniform I (@Finset.univ I (@Fintype.ofFinite I (HFinset.univ._proof_1 (@Subtype.mk
                       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) inst)))) (HDist.uniform._proof_1
                       (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
                       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) => ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk
                       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) (@Finset.univ I
                       (@Fintype.ofFinite I (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun
                       (ρ : PUnit.{1}) => Type) PUnit.unit I) inst))))) capture)))) fun (i : I) => @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (f i) (capture_1 i)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)
                       (@FMeasure.eval I (@FProb.toFMeasure I (@FProb.uniform I (@Finset.univ I (@Fintype.ofFinite I (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun
                       (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) inst)))) (HDist.uniform._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
                       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) =>
                       ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun
                       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) (@Finset.univ I (@Fintype.ofFinite I (HFinset.univ._proof_1 (@Subtype.mk
                       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) inst))))) capture)))) f)
                       (@FMeasure.eval I (@FProb.toFMeasure I (@FProb.uniform I (@Finset.univ I (@Fintype.ofFinite I (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun
                       (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) inst)))) (HDist.uniform._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
                       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) =>
                       ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun
                       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) (@Finset.univ I (@Fintype.ofFinite I (HFinset.univ._proof_1 (@Subtype.mk
                       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                       Type) PUnit.unit I) inst))))) capture)))) capture_1)) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qqi1 qqi2 _
                        let qq14 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I
                        let qq30 := Arr I (fixed ℝ)
                        let qq38 := HDist.measure (HDist.unif I)
                        let qq39 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) qq30 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) qq30 qq14 f) (cost k)
                        have qq65 := fun (qq40 : ShelfModel.Stage) => have qq63 := (fun (qq41 : ShelfModel.Sample → Type) (qq42 : Rep qq40 I qq41) => have qq43 := (Transfer.Prog.models_push _ (fun ρ => Type)
                          (GermKit.U.standard Type) _ I _ qq41 (@Transfer.Prog.models_empty qq40) qq42 :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq43
                          (@Transfer.tr_std qq40 Type ℝ) :); have qq45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq44 :); have qq62 := (fun (qq46 : Reidx qq40) (qq47 : (i : ShelfModel.Sample) → qq41 (qq46.run i) → ℝ)
                          (qq48 : Rep qq46.stage (cost k) qq47) => have qq49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq41 (qq46.run i)) (@Transfer.Prog.models_empty qq46.stage)
                          (Rep.reidx qq42 qq46) :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq49 (@Transfer.tr_std qq46.stage Type ℝ) :);
                          have qq51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq50 :); have qq61 := (fun (qq52 : Reidx qq46.stage) (qq53 : (i : ShelfModel.Sample) → qq41 (qq46.run (qq52.run i)) → ℝ)
                          (qq54 : Rep qq52.stage f qq53) => have qq55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq41 (qq46.run (qq52.run i))) (@Transfer.Prog.models_empty qq52.stage)
                          (Rep.reidx (Rep.reidx qq42 qq46) qq52) :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) qq30 _ f _ qq53 qq55 qq54 :); have qq57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) qq30 _ (cost k) _
                          (fun i => qq47 (qq52.run i)) qq56 (Rep.reidx qq48 qq52) :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq55
                          (@Transfer.tr_std qq52.stage Type ℝ) :); have qq59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq58 :); have qq60 := (@Transfer.Prog.fits qq52.stage
                          ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ i => ρ.1.2 i + ρ.2 i) qq39 qq30 (fun i => ⟨⟨⟨PUnit.unit, qq41 (qq46.run (qq52.run i))⟩, qq53 i⟩, qq47
                          (qq52.run i)⟩) qq57 qq59 :); (Transfer.doneBase qq52.stage _ qq60 :) :); (Transfer.discharge _ _ qq30 _ _ qq51 qq61 :) :); (Transfer.discharge _ _ qq30 _ _ qq45 qq62 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq40 (Type 1) Type) qq63 :)
                        have qq66 := Transfer.doneClose _ _ qq65
                        let qq67 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ i => ρ.1.2 i + ρ.2 i) qq39 qq30 qq66
                        have qq68 := HDist.uniform._proof_2 _ (@HDist.unif._proof_1 _ qqi1 qqi2)
                        have qq84 := @instAddHy._proof_1 ℝ Real.instAdd (mean f) (mean (cost k))
                        have qq101 := fun (qq1 : ShelfModel.Stage) => have qq99 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp qq1 _ _ _ _
                          (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) :); have qq98 := (fun (qq5 : Reidx qq1) (qq6 : ∀ (i : ShelfModel.Sample), Finite (qq2 (qq5.run i))) =>
                          have qq20 := (fun (qq7 : Obj.El I) (qq8 : Reidx qq5.stage) (qq9 : (i : ShelfModel.Sample) → qq2 (qq5.run (qq8.run i))) (qq10 : Rep qq8.stage qq7 qq9) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                          (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq5.run (qq8.run i))) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx (Rep.reidx qq3 qq5) qq8) :); have qq13 := (fun (qq12 : ShelfModel.Sample) => qq6
                          (qq8.run qq12) :); have qq15 := (@Transfer.Prog.models_assumeProof qq8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ qq14 qqi1 (fun i => ⟨PUnit.unit, qq2 (qq5.run (qq8.run i))⟩) qq13 qq11 :);
                          have qq16 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qqi1) _ qq15 :); have qq17 := (@Transfer.Prog.models_push qq8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) qq14
                          (HFinset.univ I) (fun i => ⟨PUnit.unit, qq2 (qq5.run (qq8.run i))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (qq2 (qq5.run (qq8.run i))) (Fintype.ofFinite (qq2 (qq5.run (qq8.run i))))) qq11 qq16 :);
                          have qq18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ qq7 _ qq9 qq17 qq10 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq18 :) :); have qq21 := (@Transfer.tr_ex qq5.stage I (fun i => qq2
                          (qq5.run i)) (fun i => i ∈ HFinset.univ I) (fun (i : ShelfModel.Sample) => fun (x32 : qq2 (qq5.run i)) => @Membership.mem (qq2 (qq5.run i)) (Finset (qq2 (qq5.run i))) _ (@Finset.univ (qq2 (qq5.run i))
                          (Fintype.ofFinite (qq2 (qq5.run i)))) x32) (Rep.reidx qq3 qq5) qq20 :); have qq96 := (fun (qq22 : Reidx qq5.stage) (qq23 : ∀ (i : ShelfModel.Sample), @Exists (qq2 (qq5.run (qq22.run i))) (fun (x34 : qq2 (qq5.run
                          (qq22.run i))) => @Membership.mem (qq2 (qq5.run (qq22.run i))) (Finset (qq2 (qq5.run (qq22.run i)))) _ (@Finset.univ (qq2 (qq5.run (qq22.run i))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run i))))) x34)) =>
                          have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq5.run (qq22.run i))) (@Transfer.Prog.models_empty qq22.stage) (Rep.reidx (Rep.reidx qq3 qq5) qq22) :);
                          have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq24 (@Transfer.tr_std qq22.stage Type ℝ) :); have qq26 := (Transfer.Prog.rep_readType _ (fun ρ =>
                          ρ.1.2 → ρ.2) _ _ qq25 :); have qq95 := (fun (qq27 : Reidx qq22.stage) (qq28 : (i : ShelfModel.Sample) → qq2 (qq5.run (qq22.run (qq27.run i))) → ℝ) (qq29 : Rep qq27.stage f qq28) => have qq31 := (Rep.reidx
                          (Rep.reidx (Rep.reidx qq3 qq5) qq22) qq27 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq5.run (qq22.run (qq27.run i))))
                          (@Transfer.Prog.models_empty qq27.stage) qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq32 (@Transfer.tr_std qq27.stage Type ℝ) :);
                          have qq34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq33 :); have qq94 := (fun (qq35 : Reidx qq27.stage) (qq36 : (i : ShelfModel.Sample) → qq2 (qq5.run (qq22.run (qq27.run (qq35.run i)))) → ℝ)
                          (qq37 : Rep qq35.stage (cost k) qq36) => have qq70 := (fun (qq69 : ShelfModel.Sample) => qq23 (qq27.run (qq35.run qq69)) :); have qq72 := (fun (qq71 : ShelfModel.Sample) => qq6 (qq22.run (qq27.run
                          (qq35.run qq71))) :); have qq73 := (@Transfer.Prog.models_assumeProof qq35.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ qq14 qqi1 (fun i => ⟨PUnit.unit, qq2 (qq5.run (qq22.run (qq27.run
                          (qq35.run i))))⟩) qq72 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ qq31 qq35)) :); have qq74 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@HFinset.univ._proof_2 _ qqi1) _ qq73 :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq5.run (qq22.run (qq27.run (qq35.run i)))))
                          (@Transfer.Prog.models_empty qq35.stage) (Rep.reidx qq31 qq35) :); have qq76 := (@Transfer.Prog.models_push qq35.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) qq14 (HFinset.univ I) (fun i =>
                          ⟨PUnit.unit, qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run (qq27.run
                          (qq35.run i))))))) qq75 qq74 :); have qq77 := (@Transfer.Prog.models_assumeProof qq35.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ I) (Transfer.Prog.push
                          ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) qq14 (HFinset.univ I)) (@HDist.unif._proof_1 _ qqi1 qqi2) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                          (⟨PUnit.unit, qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))⟩) (@Finset.univ (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run (qq27.run
                          (qq35.run i)))))))) qq70 qq76 :); have qq78 := (@Transfer.Prog.models_push qq35.stage ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist I) qq14 (HDist.unif I) (fun i => ⟨PUnit.unit, qq2 (qq5.run (qq22.run
                          (qq27.run (qq35.run i))))⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (@Finset.univ (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (Fintype.ofFinite (qq2
                          (qq5.run (qq22.run (qq27.run (qq35.run i))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                          (⟨PUnit.unit, qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))⟩) (@Finset.univ (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i)))))))) (qq23
                          (qq27.run (qq35.run i)))))) qq75 (Transfer.Prog.rep_read _ _ _ _ _ qq68 _ qq77) :); have qq79 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 I (HDist.unif I)) _ qq78 :);
                          have qq80 := (@Transfer.Prog.models_push qq35.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure I) qq14 qq38 (fun i => ⟨PUnit.unit, qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))⟩) (fun
                          (i : ShelfModel.Sample) => @FProb.toFMeasure (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (@FProb.uniform (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (@Finset.univ (qq2 (qq5.run (qq22.run (qq27.run
                          (qq35.run i))))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk
                          ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))⟩) (@Finset.univ (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (Fintype.ofFinite (qq2 (qq5.run
                          (qq22.run (qq27.run (qq35.run i)))))))) (qq23 (qq27.run (qq35.run i))))))) qq75 qq79 :); have qq81 := (Transfer.Prog.rep_read _ _ _ _ _ qq66 _ (@Transfer.Prog.models_push _ _ _ qq30 _ _ _ qq36
                          (@Transfer.Prog.models_push _ _ _ qq30 qq14 f _ _ qq75 (@Rep.reidx _ qq30 _ f qq28 qq29 qq35)) qq37) :); have qq82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) qq30 _ qq67 _ (fun i i_1 => qq28
                          (qq35.run i) i_1 + qq36 i i_1) qq80 qq81 :); have qq83 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I qq38 qq67) _ qq82 :); have qq85 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@HMeasure.eval._proof_1 I qq38 f) _ (@Transfer.Prog.models_push _ _ _ qq30 _ f _ _ qq80 (@Rep.reidx _ qq30 _ f qq28 qq29 qq35)) :); have qq86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (mean f) _
                          (fun (i : ShelfModel.Sample) => @FMeasure.eval (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (@FProb.toFMeasure (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (@FProb.uniform (qq2 (qq5.run (qq22.run
                          (qq27.run (qq35.run i))))) (@Finset.univ (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))))) (@HDist.uniform._proof_1 (@Subtype.mk
                          ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))⟩) (@Finset.univ (qq2
                          (qq5.run (qq22.run (qq27.run (qq35.run i))))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i)))))))) (qq23 (qq27.run (qq35.run i))))))) (qq28 (qq35.run i)))
                          (@Transfer.Prog.models_empty qq35.stage) qq85 :); have qq87 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I qq38 (cost k)) _ (@Transfer.Prog.models_push _ _ _ qq30 _ _ _ qq36 qq80 qq37) :);
                          have qq88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (mean (cost k)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (@FProb.toFMeasure (qq2
                          (qq5.run (qq22.run (qq27.run (qq35.run i))))) (@FProb.uniform (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (@Finset.univ (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (Fintype.ofFinite (qq2 (qq5.run
                          (qq22.run (qq27.run (qq35.run i))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                          (⟨PUnit.unit, qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))⟩) (@Finset.univ (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i))))) (Fintype.ofFinite (qq2 (qq5.run (qq22.run (qq27.run (qq35.run i)))))))) (qq23
                          (qq27.run (qq35.run i))))))) (qq36 i)) qq86 qq87 :); have qq89 := (Transfer.tr_eq _ _ (mean qq67) _ _ _ qq83 (Transfer.Prog.rep_read _ _ _ _ _ qq84 _ qq88) :); have qq92 := (fun (qq90 : ShelfModel.Sample) =>
                          @qqq0 _ (qq6 (qq22.run (qq27.run (qq35.run qq90)))) (qq23 (qq27.run (qq35.run qq90))) (qq28 (qq35.run qq90)) (qq36 qq90) :); (Transfer.doneBase qq35.stage _ (Transfer.finish _ _ qq89 qq92) :) :);
                          (Transfer.discharge _ _ qq30 _ _ qq34 qq94 :) :); (Transfer.discharge _ _ qq30 _ _ qq26 qq95 :) :); (Transfer.dischargeProof _ _ _ (id (@HDist.unif._proof_1 _ qqi1 qqi2)) _ qq21 qq96 :) :);
                          (Transfer.dischargeProof _ _ _ qqi1 _ qq4 qq98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq99 :)
                        exact Transfer.doneClose _ _ qq101); rename_i qqc2 qqc1 _; clear I qqc2 qqc1 pass_all hc cost hc0 small q win f pos b tiny g e; intro I _ capture f capture); simp [FProb.eval_uniform,Finset.sum_add_distrib,add_div]
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qqi1 qqi2 _
         have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let qq5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
         let qq6 := Tropic.Step.two qq5
         let qq7 := mean f + mean (cost k)
         let qq8 := Tropic.Op.sub qq5 (mean g) qq7
         let qq9 : (Tropic.Basis qq5) := { base := 11, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => mean f) (Tropic.fork qq5 1 (fun h => ε) fun h => mean g)) (Tropic.fork qq5 3 (fun h => mean (cost k)) (Tropic.fork qq5 4 (fun h =>
           qq7) fun h => qq8)) }
         have qq10 := Tropic.spot_intro qq5 qq9 3 (mean (cost k)) 11 rfl rfl
         have qq11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq9 0 (mean f) 11 rfl rfl) _ _ qq10 _ _ (Tropic.spot_intro qq5 qq9 4 qq7 11 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) qq7)
         have qq12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq9 5 qq8 11 rfl rfl) _ _ (Tropic.spot_intro qq5 qq9 4 qq7 11 rfl rfl) _ _ (Tropic.spot_intro qq5 qq9 2 (mean g) 11 rfl rfl) (Tropic.Op.subRow qq5 (mean g) qq7)
         have qq13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq11) _ (Tropic.Lin.rzNeg _ _ _ qq12)
         have qq15 := @Iff.mp _ (¬Tropic.Cmp qq5 qq6 ε (mean (cost k))) (Iff.refl (¬Grow 2 ε (mean (cost k)))) (small k)
         have qq18 := @Iff.mp _ (¬Tropic.Cmp qq5 qq6 ε (mean f)) (Iff.refl (¬Grow 2 ε (mean f))) tiny
         have qq22 := Tropic.checked qq5 qq9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
         have qq28 := @Iff.mp _ (Tropic.Good qq5 false false qq8) (Tropic.Op.eqSub qq5 (mean g) qq7) this
         have qq29 := Tropic.Lin.ofGood _ _ _ (mean g) _ _ _ (Tropic.spot_intro qq5 qq9 5 qq8 11 rfl rfl) qq28
         have qq35 := Tropic.checked qq5 qq9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
         have qq37 := fun (qq1 : ¬Much 2 (mean g) ε) => have qq17 := (fun (qq16 : ¬Tropic.Cmp qq5 qq6 ε (mean g)) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq16) :); have qq19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq17)
           (Tropic.Step.cmp_z _ _ _ _ qq18) :); have qq20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq9 1 ε 11 rfl rfl) _ _ (Tropic.spot_intro qq5 qq9 2 (mean g) 11 rfl rfl) (Classical.byContradiction qq17)
           (Tropic.Step.cmp_z _ _ _ _ qq18) (Tropic.Mag.rootMark qq5 qq6) :); have qq24 := (fun (qq14 : Tropic.Cmp qq5 qq6 (mean g) (mean (cost k))) => have qq21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq9 2
           (mean g) 11 rfl rfl) _ _ qq10 qq14 qq19 (Tropic.Mag.rootMark qq5 qq6) :); have qq23 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq10 _ _ (Tropic.spot_intro qq5 qq9 1 ε 11 rfl rfl) qq15 (Tropic.Step.cmp_link _ _ _ _ qq14 qq19) _
           (Tropic.Mag.plus _ _ _ _ qq20 _ qq21) qq22 :); (Tropic.Mag.finish _ _ qq23 :) :); have qq25 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq10 qq24 :); have qq26 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false
           (mean g) _ qq13) (Tropic.Pack.spot (Nat.pow 11 3)) qq25 :); have qq32 := (fun (qq3 : ¬Tropic.Cmp qq5 qq6 (mean g) (mean f)) => have qq27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq9 0
           (mean f) 11 rfl rfl) qq3 :); have qq30 := (Tropic.Lin.plus qq5 qq9 false (mean g) (Tropic.Pack.spot (Nat.pow 11 0)) qq27 (Tropic.Pack.spot (Nat.pow 11 5)) qq29 :); (Tropic.Lin.finish qq5 qq9 false (mean g) false (Tropic.Pack.spot
           (Nat.pow 11 2)) (@Tropic.spot_intro qq5 _ 2 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
           (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Lin.plus _ _ _ _ _ qq26 _ qq30) 0
           (@Tropic.checked qq5 qq9 _ 11 rfl rfl) qq19 :) :); have qq33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq32) qq19 :); have qq34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq9 2
           (mean g) 11 rfl rfl) _ _ (Tropic.spot_intro qq5 qq9 0 (mean f) 11 rfl rfl) (Classical.byContradiction qq32) qq19 (Tropic.Mag.rootMark qq5 qq6) :); have qq36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq9 0
           (mean f) 11 rfl rfl) _ _ (Tropic.spot_intro qq5 qq9 1 ε 11 rfl rfl) qq18 qq33 _ (Tropic.Mag.plus _ _ _ _ qq20 _ qq34) qq35 :); (Tropic.Mag.finish _ _ qq36 :)
         exact Classical.byContradiction qq37)
  have ne : Nonempty I := inferInstance
  obtain ⟨i,hi⟩ : ∃ i, f i ≤ mean f := by
    (suffices qqq0 : ∀ {I : Type}, Nonempty I → ∀ (f : I → Real) [inst : Finite I] (capture : ∃ (i : I), @Membership.mem I (Finset I) (@SetLike.instMembership (Finset I) I (@Finset.instSetLike I)) (@Finset.univ I (@Fintype.ofFinite I
       (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
       Type) PUnit.unit I) inst)))) i), ∃ (i : I), @LE.le Real Real.instLE (f i) (@FMeasure.eval I (@FProb.toFMeasure I (@FProb.uniform I (@Finset.univ I (@Fintype.ofFinite I (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) inst)))) (HDist.uniform._proof_1 (@Subtype.mk (@Sigma
       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Finset ρ.2) => ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun
       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) (@Finset.univ I (@Fintype.ofFinite I (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit I) inst))))) capture)))) f) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 _
        let qq22 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I
        have qq44 := @HMeasure.eval._proof_1 I (HDist.measure (HDist.unif I)) f
        have qq45 := HDist.uniform._proof_2 _ (@HDist.unif._proof_1 _ qqi1 ne)
        have qq75 := fun (qq1 : ShelfModel.Stage) => have qq73 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq71 := (fun (qq4 : Reidx qq1) (qq5 : ∀ (i : ShelfModel.Sample), Nonempty (qq2 (qq4.run i))) =>
          have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq4.run i)) (@Transfer.Prog.models_empty qq4.stage) (Rep.reidx qq3 qq4) :); have qq7 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq6 (@Transfer.tr_std qq4.stage Type ℝ) :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq7 :); have qq69 := (fun (qq9 : Reidx qq4.stage)
          (qq10 : (i : ShelfModel.Sample) → qq2 (qq4.run (qq9.run i)) → ℝ) (qq11 : Rep qq9.stage f qq10) => have qq12 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx qq3 qq4) qq9))) :); have qq68 := (fun (qq13 : Reidx qq9.stage) (qq14 : ∀ (i : ShelfModel.Sample), Finite (qq2 (qq4.run (qq9.run
          (qq13.run i))))) => have qq15 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq4) qq9) qq13 :); have qq29 := (fun (qq16 : Obj.El I) (qq17 : Reidx qq13.stage) (qq18 : (i : ShelfModel.Sample) → qq2 (qq4.run (qq9.run (qq13.run
          (qq17.run i))))) (qq19 : Rep qq17.stage qq16 qq18) => have qq21 := (fun (qq20 : ShelfModel.Sample) => qq14 (qq17.run qq20) :); have qq23 := (@Transfer.Prog.models_assumeProof qq17.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
          Finite ρ.2) _ qq22 qqi1 (fun i => ⟨PUnit.unit, qq2 (qq4.run (qq9.run (qq13.run (qq17.run i))))⟩) qq21 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ qq15 qq17)) :);
          have qq24 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qqi1) _ qq23 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq4.run (qq9.run (qq13.run
          (qq17.run i))))) (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx qq15 qq17) :); have qq26 := (@Transfer.Prog.models_push qq17.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) qq22 (HFinset.univ I) (fun i =>
          ⟨PUnit.unit, qq2 (qq4.run (qq9.run (qq13.run (qq17.run i))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (qq2 (qq4.run (qq9.run (qq13.run (qq17.run i))))) (Fintype.ofFinite (qq2 (qq4.run (qq9.run (qq13.run
          (qq17.run i))))))) qq25 qq24 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ qq16 _ qq18 qq26 qq19 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq27 :) :);
          have qq30 := (@Transfer.tr_ex qq13.stage I (fun i => qq2 (qq4.run (qq9.run (qq13.run i)))) (fun i => i ∈ HFinset.univ I) (fun (i : ShelfModel.Sample) => fun (x37 : qq2 (qq4.run (qq9.run (qq13.run i)))) => @Membership.mem (qq2
          (qq4.run (qq9.run (qq13.run i)))) (Finset (qq2 (qq4.run (qq9.run (qq13.run i))))) _ (@Finset.univ (qq2 (qq4.run (qq9.run (qq13.run i)))) (Fintype.ofFinite (qq2 (qq4.run (qq9.run (qq13.run i)))))) x37) qq15 qq29 :);
          have qq66 := (fun (qq31 : Reidx qq13.stage) (qq32 : ∀ (i : ShelfModel.Sample), @Exists (qq2 (qq4.run (qq9.run (qq13.run (qq31.run i))))) (fun (x39 : qq2 (qq4.run (qq9.run (qq13.run (qq31.run i))))) => @Membership.mem (qq2 (qq4.run
          (qq9.run (qq13.run (qq31.run i))))) (Finset (qq2 (qq4.run (qq9.run (qq13.run (qq31.run i)))))) _ (@Finset.univ (qq2 (qq4.run (qq9.run (qq13.run (qq31.run i))))) (Fintype.ofFinite (qq2 (qq4.run (qq9.run (qq13.run
          (qq31.run i))))))) x39)) => have qq60 := (fun (qq33 : Obj.El I) (qq34 : Reidx qq31.stage) (qq35 : (i : ShelfModel.Sample) → qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))) (qq36 : Rep qq34.stage qq33 qq35) =>
          have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))) (@Transfer.Prog.models_empty qq34.stage) (@Rep.reidx _ _ _ I _
          (Rep.reidx qq15 qq31) qq34) :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq37 (@Transfer.tr_std qq34.stage Type ℝ) :); have qq39 := (Rep.reidx
          (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f qq10 qq11 qq13) qq31) qq34 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) _ f _ (fun i => qq10 (qq13.run (qq31.run (qq34.run i)))) qq38 qq39 :);
          have qq41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq33 _ qq35 qq40 qq36 :); have qq42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) f qq33) _ qq41 :); have qq43 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (ieval f qq33) _ (fun i => qq10 (qq13.run (qq31.run (qq34.run i))) (qq35 i)) (@Transfer.Prog.models_empty qq34.stage) qq42 :); have qq47 := (fun (qq46 : ShelfModel.Sample) => qq32 (qq34.run qq46) :);
          have qq49 := (fun (qq48 : ShelfModel.Sample) => qq14 (qq31.run (qq34.run qq48)) :); have qq50 := (@Transfer.Prog.models_assumeProof qq34.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ qq22 qqi1 (fun i => ⟨PUnit.unit, qq2
          (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))⟩) qq49 qq37 :); have qq51 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qqi1) _ qq50 :); have qq52 := (@Transfer.Prog.models_push qq34.stage
          ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) qq22 (HFinset.univ I) (fun i => ⟨PUnit.unit, qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (qq2 (qq4.run
          (qq9.run (qq13.run (qq31.run (qq34.run i)))))) (Fintype.ofFinite (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))))) qq37 qq51 :); have qq53 := (@Transfer.Prog.models_assumeProof qq34.stage
          ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) qq22 (HFinset.univ I)) (@HDist.unif._proof_1 _ qqi1 ne)
          (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))⟩) (@Finset.univ (qq2 (qq4.run (qq9.run (qq13.run (qq31.run
          (qq34.run i)))))) (Fintype.ofFinite (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i))))))))) qq47 qq52 :); have qq54 := (@Transfer.Prog.models_push qq34.stage ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist I) qq22
          (HDist.unif I) (fun i => ⟨PUnit.unit, qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))) (@Finset.univ (qq2
          (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))) (Fintype.ofFinite (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
          ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))⟩) (@Finset.univ (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i))))))
          (Fintype.ofFinite (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i))))))))) (qq32 (qq34.run i))))) qq37 (Transfer.Prog.rep_read _ _ _ _ _ qq45 _ qq53) :); have qq55 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HDist.measure._proof_1 I (HDist.unif I)) _ qq54 :); have qq56 := (@Transfer.Prog.models_push qq34.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure I) qq22 (HDist.measure (HDist.unif I)) (fun i => ⟨PUnit.unit, qq2
          (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))) (@FProb.uniform (qq2 (qq4.run (qq9.run (qq13.run (qq31.run
          (qq34.run i)))))) (@Finset.univ (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))) (Fintype.ofFinite (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))))) (@HDist.uniform._proof_1 (@Subtype.mk
          ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))⟩) (@Finset.univ (qq2 (qq4.run
          (qq9.run (qq13.run (qq31.run (qq34.run i)))))) (Fintype.ofFinite (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i))))))))) (qq32 (qq34.run i)))))) qq37 qq55 :); have qq57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
          (Arr I (fixed ℝ)) _ f _ (fun i => qq10 (qq13.run (qq31.run (qq34.run i)))) qq56 qq39 :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (mean f) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (qq2 (qq4.run
          (qq9.run (qq13.run (qq31.run (qq34.run i)))))) (@FProb.toFMeasure (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))) (@FProb.uniform (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))) (@Finset.univ (qq2
          (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))) (Fintype.ofFinite (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
          ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i)))))⟩) (@Finset.univ (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i))))))
          (Fintype.ofFinite (qq2 (qq4.run (qq9.run (qq13.run (qq31.run (qq34.run i))))))))) (qq32 (qq34.run i)))))) (qq10 (qq13.run (qq31.run (qq34.run i))))) qq43 (Transfer.Prog.rep_read _ _ _ _ _ qq44 _ qq57) :);
          (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq58 :) :); have qq61 := (@Transfer.tr_ex qq31.stage I (fun i => qq2 (qq4.run (qq9.run (qq13.run (qq31.run i))))) (fun i => ieval f i ≤ mean f) (fun
          (i : ShelfModel.Sample) => fun (x43 : qq2 (qq4.run (qq9.run (qq13.run (qq31.run i))))) => @LE.le ℝ _ (qq10 (qq13.run (qq31.run i)) x43) (@FMeasure.eval (qq2 (qq4.run (qq9.run (qq13.run (qq31.run i))))) (@FProb.toFMeasure (qq2
          (qq4.run (qq9.run (qq13.run (qq31.run i))))) (@FProb.uniform (qq2 (qq4.run (qq9.run (qq13.run (qq31.run i))))) (@Finset.univ (qq2 (qq4.run (qq9.run (qq13.run (qq31.run i))))) (Fintype.ofFinite (qq2 (qq4.run (qq9.run (qq13.run
          (qq31.run i))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, qq2 (qq4.run (qq9.run (qq13.run
          (qq31.run i))))⟩) (@Finset.univ (qq2 (qq4.run (qq9.run (qq13.run (qq31.run i))))) (Fintype.ofFinite (qq2 (qq4.run (qq9.run (qq13.run (qq31.run i)))))))) (qq32 i))))) (qq10 (qq13.run (qq31.run i))))) (Rep.reidx qq15 qq31) qq60 :);
          have qq64 := (fun (qq62 : ShelfModel.Sample) => @qqq0 _ (qq5 (qq9.run (qq13.run (qq31.run qq62)))) (qq10 (qq13.run (qq31.run qq62))) (qq14 (qq31.run qq62)) (qq32 qq62) :); (Transfer.doneBase qq31.stage _
          (Transfer.finish _ _ qq61 qq64) :) :); (Transfer.dischargeProof _ _ _ (id (@HDist.unif._proof_1 _ qqi1 ne)) _ qq30 qq66 :) :); (Transfer.dischargeProof _ _ _ qqi1 _ qq12 qq68 :) :); (Transfer.discharge _ _ (Arr I
          (fixed ℝ)) _ _ qq8 qq69 :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_nonempty _ _ qq3) qq71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq73 :)
        exact Transfer.doneClose _ _ qq75); rename_i qqc1 qqc0; clear I qqc1 qqc0 pass_all hc cost hc0 small q win f pos b tiny ne; intro I ne f _ capture)
    let := Fintype.ofFinite I
    simp [FProb.eval_uniform, ← Fintype.expect_eq_sum_div_card]
    simpa using Finset.exists_le_of_expect_le (f := f) Finset.univ_nonempty le_rfl
  exact ⟨i,fun k hk => (win k i).mpr ((b k hk i).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qqi1 qqi2
                                                            let qq2 := ieval f i
                                                            have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                            have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let qq6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                                            let qq7 := Tropic.Op.sub qq6 qq2 ε
                                                            let qq8 := Tropic.Op.sub qq6 qq2 (mean f)
                                                            let qq9 : (Tropic.Basis qq6) := { base := 11, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq7) fun h => ε) (Tropic.fork qq6 2 (fun h => qq2) (Tropic.fork qq6 3 (fun h =>
                                                              qq8) fun h => mean f)) }
                                                            have qq10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq9 0 qq7 11 rfl rfl) _ _ (Tropic.spot_intro qq6 qq9 1 ε 11 rfl rfl) _ _ (Tropic.spot_intro qq6 qq9 2 qq2 11 rfl rfl)
                                                              (Tropic.Op.subRow qq6 qq2 ε)
                                                            have qq11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq9 3 qq8 11 rfl rfl) _ _ (Tropic.spot_intro qq6 qq9 4 (mean f) 11 rfl rfl) _ _
                                                              (Tropic.spot_intro qq6 qq9 2 qq2 11 rfl rfl) (Tropic.Op.subRow qq6 qq2 (mean f))
                                                            have qq12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq10) _ qq11
                                                            have qq19 := @Iff.mp _ (Tropic.Good qq6 true true qq8) (Tropic.Op.leSub qq6 qq2 (mean f)) hi
                                                            have qq20 := Tropic.Lin.ofGood _ _ _ ε _ _ _ (Tropic.spot_intro qq6 qq9 3 qq8 11 rfl rfl) qq19
                                                            have qq26 := fun (qq1 : ¬qq2 ≤ ε) => have qq15 := (fun (qq13 : ¬Tropic.Good qq6 true false qq7) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq6 qq2 ε)
                                                              (@Tropic.Step.sign_cover qq6 qq7 qq13)) :); have qq16 := (Tropic.Lin.ofGood _ _ _ ε _ _ _ (Tropic.spot_intro qq6 qq9 0 qq7 11 rfl rfl) (Classical.byContradiction qq15) :);
                                                              have qq17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ qq12) (Tropic.Pack.spot (Nat.pow 11 0)) qq16 :); have qq23 := (fun (qq4 : ¬Tropic.Promo qq6 true ε
                                                              (mean f)) => have qq18 := (Tropic.Lin.ofNotPromo qq6 qq9 ε true (mean f) (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro qq6 qq9 4 (mean f) 11 rfl rfl) qq4 :);
                                                              have qq21 := (Tropic.Lin.plus qq6 qq9 true ε (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) qq18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) qq20 :);
                                                              (Tropic.Lin.finish qq6 qq9 true ε true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro qq6 _ 1 ε 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.spot
                                                              (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
                                                              (Tropic.Lin.plus _ _ _ _ _ qq17 _ qq21) 0 (@Tropic.checked qq6 qq9 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot qq6 _ ε) he) :) :); have qq24 := (Tropic.Step.promo_cmp _ _ _ _
                                                              (Classical.byContradiction qq23) :); (@Iff.mp _ (¬Tropic.Cmp qq6 (Tropic.Step.two qq6) ε (mean f)) (Iff.refl (¬Grow 2 ε (mean f))) tiny qq24 :)
                                                            exact Classical.byContradiction qq26)))⟩

instance : Nonempty Samples := by
  have h : Nonempty Path := inferInstance
  (suffices q0 : ∀ (capture : ℕ) (capture_1 : Window), Nonempty (Fin capture → (↥capture_1 → Bool) × Bool) → Nonempty (↥capture_1 → Fin capture → (↥capture_1 → Bool) × Bool) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard Type
      have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (SlackN 690000000) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin lanes) _ (fun i => Fin (q2 i))
        (@Transfer.Prog.models_empty q1) q8 :); have q36 := (fun (q4 : ShelfModel.Sample → Window) (q5 : Rep q1 payload q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q4
        (@Transfer.Prog.models_empty q1) q5 :); have q11 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i =>
        ⟨PUnit.unit, q4 i⟩) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Keys _ (fun i => ↥(q4 i)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _
        (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Packet Keys) _ (fun i =>
        ↥(q4 i) → Bool) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q15 (@Transfer.tr_std q1 Type Bool) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj (Packet Keys) Bit) _ (fun i => (↥(q4 i) → Bool) × Bool) q9 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q18 :); have q34 := (fun (q20 : Reidx q1) (q21 : ∀ (i : ShelfModel.Sample), Nonempty (Fin (q2 (q20.run i)) → (↥(q4 (q20.run i)) → Bool) × Bool)) => have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ Keys _ (fun i => ↥(q4 (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q20.stage)
        (@Rep.reidx q1 _ _ _ q4 q5 q20))) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin lanes) _ (fun i => Fin (q2 (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx q1 _ _ _ q2 q3 q20))) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Packet Keys) _ (fun i => ↥(q4
        (q20.run i)) → Bool) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q22 (@Transfer.tr_std _ Type Bool))) :); have q25 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q24 (@Transfer.tr_std q20.stage Type Bool) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
        (ProdObj (Packet Keys) Bit) _ (fun i => (↥(q4 (q20.run i)) → Bool) × Bool) q23 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
        (Lane Keys lanes) _ (fun i => Fin (q2 (q20.run i)) → (↥(q4 (q20.run i)) → Bool) × Bool) q22 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 _ _
        (q21 q31) :); have q33 := (Transfer.finish _ _ (Transfer.tr_nonempty Samples _ q30) q32 :); (Transfer.doneBase q20.stage _ q33 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_nonempty Path _ q19) q34 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :)
      exact Transfer.doneClose _ _ q40); clear h; intro capture capture h); infer_instance

variable {G : Scale}

private lemma mean_approx [Testable I] {f : I → G.R} {g : I ⟶ᵢ fixed ℝ}
    (h : ∀ i, g i =ₐ[G.v] (f i).val) :
    mean g =ₐ[G.v] (ravg f).val := by
  rw [mean, ←heval_eq_eval _ g (f := fun i => g i) (by intros; rfl)]
  exact reval_approx _ (by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_ieval_const g J) ‹Plot x›) h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
lemma sample_stats (f : (ℕ → ℕ) → Path → G.R) (lf : ∀ k, Legal (f k))
    (b : ∀ k i, 0 ≤ f k i ∧ f k i ≤ 1) :
    ∃ z : Samples, ∀ k,
      sts (ravg fun i => f k (z i)) = sts (ravg (f k)) := by
  choose g close using fun k => (lf k).approxRes
  let n : ℝˢ := hcard Keys
  have inf : 0 < n ∧ 1 ≺ n := by
    have big (m : ℕ) : 2^m < n := by
      have := big_keys (2^m+1)
      unfold n; (suffices q0 : ∀ (capture : Window), OfNat.ofNat (nat_lit 2) ^ m + OfNat.ofNat (nat_lit 1) ≤ Nat.card ↥capture → HPow.hPow (α := ℝ) (Nat.cast (nat_lit 2)) m < Nat.cast (Nat.card ↥capture) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    have q14 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow m 2
                    have q17 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Keys)
                    have q28 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (2 ^ m + 1)) _ (fun i => 2 ^ m + 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                      (2 ^ m + 1)) :); have q26 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q6 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload)
                      (fun i => ⟨PUnit.unit, q2 i⟩) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
                      have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Keys) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Keys) _ (fun i => Nat.card ↥(q2 i)) q4 q8 :);
                      have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q25 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), 2 ^ m + 1 ≤ Nat.card ↥(q2 (q11.run i))) =>
                      have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℝ (Nat.cast 2)) :);
                      have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (2 ^ m) _ (fun i => Nat.cast 2 ^ m) (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q15) :);
                      have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ _ q2 q3 q11))) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Keys) _ q18 :);
                      have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Keys) _ (fun i => Nat.card ↥(q2 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                      ℝ) (fixed ℝ) _ (hnatCast (hcard Keys)) _ (fun i => Nat.cast (Nat.card ↥(q2 (q11.run i)))) q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q20) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :);
                      have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0 _ (q12 q23)) :); (Transfer.doneBase q11.stage _ q24 :) :); (Transfer.dischargeProof _ _ _ this _ q10 q25 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q26 :)
                    exact Transfer.doneClose _ _ q28); clear this; intro capture this)
      exact_mod_cast (Nat.succ_le_iff.mp this)
    refine ⟨by (set_option backward.isDefEq.respectTransparency false in
                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                let q3 : (Obj.El (fixed ℝ)) := 2 ^ 0
                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                have q6 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 n q3) (Tropic.fork q5 1 (fun h => q3) fun h => n) }) 0 (Tropic.Op.sub q5 n q3) 7 rfl rfl
                have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 n q3) (Tropic.fork q5 1 (fun h => q3) fun h => n) }) 1 q3 7 rfl rfl
                have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 n q3) (Tropic.fork q5 1 (fun h => q3) fun h => n) }) 2 n 7 rfl rfl
                have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q5 n q3)
                have q10 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q9)
                have q16 := fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 n q3)) => Iff.mp (Tropic.Op.ltNot q5 q3 n) (big 0) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 n q3) (@Tropic.Step.sign_cover q5 _ q14))
                have q17 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ q6 (Classical.byContradiction q16)
                have q19 := Tropic.Op.aliasEq _ _ (Tropic.Step.one q5) (Tropic.Op.powZero q5 2)
                have q21 := fun (q1 : ¬0 < n) => have q12 := (fun (q11 : ¬Tropic.Good q5 true true n) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ n) q11) :); have q13 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q8
                  (Classical.byContradiction q12) :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q13 (Tropic.Pack.spot (Nat.pow 7 0)) q17 :);
                  (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q10 _ q18) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q19) :)
                exact Classical.byContradiction q21), ?_⟩
    rintro ⟨m,h⟩
    exact (big m).not_ge ((le_abs_self _).trans (by simpa using h))
  have err (k) (z : Samples) :
      error (g k) z = (mean (afterSample (g k) z) - mean (g k))^2 := by (suffices q0 : ∀ (capture : Window) (capture_1 : Nat) (capture_2 : Finite ↥capture) (capture_3 : ∃ (i : ↥capture), @Membership.mem (↥capture) (Finset ↥capture)
                                                                           (@SetLike.instMembership (Finset ↥capture) (↥capture) (@Finset.instSetLike ↥capture)) (@Finset.univ (↥capture) (@Fintype.ofFinite (↥capture) (HFinset.univ._proof_1
                                                                           (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun
                                                                           (ρ : PUnit.{1}) => Type) PUnit.unit ↥capture) capture_2)))) i) (capture_4 : (Fin capture_1 → Prod (↥capture → Bool) Bool) → Real) (capture_5 : Finite
                                                                           (Fin capture_1 → Prod (↥capture → Bool) Bool)) (capture_6 : ∃ (i : Fin capture_1 → Prod (↥capture → Bool) Bool), @Membership.mem (Fin capture_1 → Prod
                                                                           (↥capture → Bool) Bool) (Finset (Fin capture_1 → Prod (↥capture → Bool) Bool)) (@SetLike.instMembership (Finset (Fin capture_1 → Prod (↥capture → Bool) Bool))
                                                                           (Fin capture_1 → Prod (↥capture → Bool) Bool) (@Finset.instSetLike (Fin capture_1 → Prod (↥capture → Bool) Bool))) (@Finset.univ (Fin capture_1 → Prod
                                                                           (↥capture → Bool) Bool) (@Fintype.ofFinite (Fin capture_1 → Prod (↥capture → Bool) Bool) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                           Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin capture_1 → Prod
                                                                           (↥capture → Bool) Bool)) capture_5)))) i) (z : ↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool), @Eq Real ((fun (z : ↥capture → Fin capture_1 → Prod
                                                                           (↥capture → Bool) Bool) => @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HSub.hSub Real Real Real
                                                                           (@instHSub Real Real.instSub) (@FMeasure.eval (↥capture) (@FProb.toFMeasure (↥capture) (@FProb.uniform (↥capture) (@Finset.univ (↥capture) (@Fintype.ofFinite
                                                                           (↥capture) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2)
                                                                           (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit ↥capture) capture_2)))) (HDist.uniform._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun
                                                                           (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
                                                                           (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) => ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership
                                                                           (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                           Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit ↥capture) (@Finset.univ (↥capture) (@Fintype.ofFinite (↥capture)
                                                                           (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2)
                                                                           (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit ↥capture) capture_2))))) capture_3)))) (@Function.comp (↥capture) (Fin capture_1 → Prod
                                                                           (↥capture → Bool) Bool) Real capture_4 z)) (@FMeasure.eval (Fin capture_1 → Prod (↥capture → Bool) Bool) (@FProb.toFMeasure (Fin capture_1 → Prod
                                                                           (↥capture → Bool) Bool) (@FProb.uniform (Fin capture_1 → Prod (↥capture → Bool) Bool) (@Finset.univ (Fin capture_1 → Prod (↥capture → Bool) Bool) (@Fintype.ofFinite
                                                                           (Fin capture_1 → Prod (↥capture → Bool) Bool) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun
                                                                           (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin capture_1 → Prod (↥capture → Bool) Bool)) capture_5))))
                                                                           (HDist.uniform._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2)
                                                                           (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) =>
                                                                           ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk
                                                                           (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                           Type) PUnit.unit (Fin capture_1 → Prod (↥capture → Bool) Bool)) (@Finset.univ (Fin capture_1 → Prod (↥capture → Bool) Bool) (@Fintype.ofFinite (Fin capture_1 → Prod
                                                                           (↥capture → Bool) Bool) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) =>
                                                                           Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin capture_1 → Prod (↥capture → Bool) Bool)) capture_5))))) capture_6)))) capture_4))
                                                                           (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) z) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
                                                                           (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@FMeasure.eval (↥capture) (@FProb.toFMeasure (↥capture) (@FProb.uniform (↥capture) (@Finset.univ (↥capture)
                                                                           (@Fintype.ofFinite (↥capture) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                           Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit ↥capture) capture_2)))) (HDist.uniform._proof_1 (@Subtype.mk (@Sigma
                                                                           (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                                           (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) => ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2)
                                                                           (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun
                                                                           (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit ↥capture) (@Finset.univ (↥capture)
                                                                           (@Fintype.ofFinite (↥capture) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                           Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit ↥capture) capture_2))))) capture_3)))) (@Function.comp (↥capture)
                                                                           (Fin capture_1 → Prod (↥capture → Bool) Bool) Real capture_4 z)) (@FMeasure.eval (Fin capture_1 → Prod (↥capture → Bool) Bool) (@FProb.toFMeasure
                                                                           (Fin capture_1 → Prod (↥capture → Bool) Bool) (@FProb.uniform (Fin capture_1 → Prod (↥capture → Bool) Bool) (@Finset.univ (Fin capture_1 → Prod
                                                                           (↥capture → Bool) Bool) (@Fintype.ofFinite (Fin capture_1 → Prod (↥capture → Bool) Bool) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                           Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin capture_1 → Prod
                                                                           (↥capture → Bool) Bool)) capture_5)))) (HDist.uniform._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun
                                                                           (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) =>
                                                                           Finset ρ.2) => ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk
                                                                           (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                           Type) PUnit.unit (Fin capture_1 → Prod (↥capture → Bool) Bool)) (@Finset.univ (Fin capture_1 → Prod (↥capture → Bool) Bool) (@Fintype.ofFinite (Fin capture_1 → Prod
                                                                           (↥capture → Bool) Bool) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) =>
                                                                           Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin capture_1 → Prod (↥capture → Bool) Bool)) capture_5))))) capture_6)))) capture_4))
                                                                           (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            have q12 := @HDist.unif._proof_1 _ instHFiniteKeys instNonemptyElKeys
                                                                            have q48 := @instHFiniteArr _ _ instHFiniteKeys (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                                            have q49 := @instHFiniteProdObj _ _ q48 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                                            have q50 := id (@instHFiniteArr _ _ (instHFiniteHFin lanes) q49)
                                                                            have q66 := @HDist.unif._proof_1 _ (@instHFiniteArr _ _ (instHFiniteHFin lanes) q49) (@lane_nonempty Keys lanes)
                                                                            have q95 := @HFinset.univ._proof_2 _ (@instHFiniteArr _ _ (instHFiniteHFin lanes) q49)
                                                                            have q99 := @instHFiniteArr _ _ (instHFiniteHFin lanes) q49
                                                                            have q121 := @lane_nonempty Keys lanes
                                                                            have q122 := @ieval._proof_1 (Arr Keys Path) (fixed ℝ) (error (g k)) z
                                                                            have q211 := @HMeasure.eval._proof_1 Path (HDist.measure (HDist.unif Path)) (g k)
                                                                            have q231 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (mean (afterSample (g k) z) - mean (g k))
                                                                            have q232 := @instSubHy._proof_1 ℝ Real.instSub (mean (afterSample (g k) z)) (mean (g k))
                                                                            have q233 := @HMeasure.eval._proof_1 Keys (HDist.measure (HDist.unif Keys)) (afterSample (g k) z)
                                                                            have q280 := fun (q248 : ShelfModel.Stage) => have q278 := (fun (q249 : ShelfModel.Sample → Type) (q250 : Rep q248 Path q249) =>
                                                                              have q251 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Path _ q249 (@Transfer.Prog.models_empty q248) q250 :);
                                                                              have q252 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q251 (@Transfer.tr_std q248 Type ℝ) :);
                                                                              have q253 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q252 :); have q276 := (fun (q254 : Reidx q248) (q255 : (i : ShelfModel.Sample) → q249
                                                                              (q254.run i) → ℝ) (q256 : Rep q254.stage (g k) q255) => have q274 := (fun (q257 : ShelfModel.Sample → Type) (q258 : Rep q254.stage Keys q257) =>
                                                                              have q259 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ q257 (@Transfer.Prog.models_empty q254.stage) q258 :);
                                                                              have q260 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Path _ (fun i => q249 (q254.run i)) q259 (Rep.reidx q250 q254) :);
                                                                              have q261 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q260 :); have q272 := (fun (q262 : Reidx q254.stage) (q263 : (i : ShelfModel.Sample) → q257
                                                                              (q262.run i) → q249 (q254.run (q262.run i))) (q264 : Rep q262.stage z q263) => have q265 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ Keys _ (fun i => q257 (q262.run i)) (@Transfer.Prog.models_empty q262.stage) (Rep.reidx q258 q262) :);
                                                                              have q266 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Path _ (fun i => q249 (q254.run (q262.run i))) q265 (Rep.reidx
                                                                              (Rep.reidx q250 q254) q262) :); have q267 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) (Arr Path (fixed ℝ)) _ (g k) _ (fun i => q255 (q262.run i)) q266
                                                                              (Rep.reidx q256 q262) :); have q268 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr Keys Path) _ z _ q263 q267 q264 :);
                                                                              have q269 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q265 (@Transfer.tr_std q262.stage Type ℝ) :);
                                                                              have q270 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q269 :); have q271 := (@Transfer.Prog.fits q262.stage
                                                                              ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℝ)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ℝ) (fun ρ => ρ.1.2 ∘ ρ.2) (Transfer.Prog.push
                                                                              ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr Keys Path) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                              (fun ρ => ρ.2 → ℝ) (Arr Path (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) Path) (g k)) z) (Arr Keys (fixed ℝ)) (fun i =>
                                                                              ⟨⟨⟨⟨PUnit.unit, q257 (q262.run i)⟩, q249 (q254.run (q262.run i))⟩, q255 (q262.run i)⟩, q263 i⟩) q268 q270 :); (Transfer.doneBase q262.stage _ q271 :) :);
                                                                              (Transfer.discharge _ _ (Arr Keys Path) _ _ q261 q272 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q254.stage (Type 1) Type) q274 :) :);
                                                                              (Transfer.discharge _ _ (Arr Path (fixed ℝ)) _ _ q253 q276 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q248 (Type 1) Type) q278 :)
                                                                            have q323 := fun (q1 : ShelfModel.Stage) => have q321 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q6 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Window) (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window)
                                                                              (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 i⟩) q6 :);
                                                                              have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) q7 :);
                                                                              have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q8 :); have q319 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (SlackN 690000000) q4) =>
                                                                              have q317 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), Finite ↥(q2 (q10.run i))) => have q27 := (fun (q13 : Obj.El Keys) (q14 : Reidx q10.stage)
                                                                              (q15 : (i : ShelfModel.Sample) → ↥(q2 (q10.run (q14.run i)))) (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Window)
                                                                              (fixed Window) _ payload _ (fun i => q2 (q10.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q10) q14) :);
                                                                              have q18 := (@Transfer.Prog.rep_readType q14.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window)
                                                                              (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 (q10.run (q14.run i))⟩) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 (q10.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q18 :); have q21 := (fun
                                                                              (q20 : ShelfModel.Sample) => q11 (q14.run q20) :); have q22 := (@Transfer.Prog.models_assumeProof q14.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _
                                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) instHFiniteKeys (fun i => ⟨PUnit.unit, ↥(q2 (q10.run
                                                                              (q14.run i)))⟩) q21 q19 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ instHFiniteKeys) _ q22 :);
                                                                              have q24 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                              (GermKit.U.standard Type) Transfer.Prog.empty Keys) (HFinset.univ Keys) (fun i => ⟨PUnit.unit, ↥(q2 (q10.run (q14.run i)))⟩) (fun (i : ShelfModel.Sample) =>
                                                                              @Finset.univ (↥(q2 (q10.run (q14.run i)))) (Fintype.ofFinite ↥(q2 (q10.run (q14.run i))))) q19 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              ρ.1.2) Keys _ q13 _ q15 q24 q16 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q25 :) :); have q28 := (@Transfer.tr_ex q10.stage Keys (fun i => ↥(q2
                                                                              (q10.run i))) (fun i => i ∈ HFinset.univ Keys) (fun (i : ShelfModel.Sample) => fun (x26 : ↥(q2 (q10.run i))) => @Membership.mem (↥(q2 (q10.run i))) (Finset ↥(q2
                                                                              (q10.run i))) _ (@Finset.univ (↥(q2 (q10.run i))) (Fintype.ofFinite ↥(q2 (q10.run i)))) x26) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                              (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q10))) q27 :); have q315 := (fun (q29 : Reidx q10.stage)
                                                                              (q30 : ∀ (i : ShelfModel.Sample), @Exists (↥(q2 (q10.run (q29.run i)))) (fun (x28 : ↥(q2 (q10.run (q29.run i)))) => @Membership.mem (↥(q2 (q10.run (q29.run i))))
                                                                              (Finset ↥(q2 (q10.run (q29.run i)))) _ (@Finset.univ (↥(q2 (q10.run (q29.run i)))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run i))))) x28)) =>
                                                                              have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q4 (q10.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx
                                                                              (Rep.reidx q5 q10) q29) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ (HFin lanes) _ (fun i => Fin (q4 (q10.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) q32 :);
                                                                              have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 (q10.run (q29.run i))))
                                                                              (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                              (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q10) q29))) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q34 (@Transfer.tr_std q29.stage Type Bool) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                              ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet Keys) _ (fun i => ↥(q2 (q10.run
                                                                              (q29.run i))) → Bool) (@Transfer.Prog.models_empty q29.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _
                                                                              (fun i => Bool) q37 (@Transfer.tr_std q29.stage Type Bool) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :);
                                                                              have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (Packet Keys) Bit) _ (fun i => (↥(q2 (q10.run
                                                                              (q29.run i))) → Bool) × Bool) q33 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Type) (GermKit.U.standard Type) _ Path _ (fun i => Fin (q4 (q10.run (q29.run i))) → (↥(q2 (q10.run (q29.run i))) → Bool) × Bool)
                                                                              (@Transfer.Prog.models_empty q29.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q42
                                                                              (@Transfer.tr_std q29.stage Type ℝ) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q313 := (fun (q45 : Reidx q29.stage)
                                                                              (q46 : (i : ShelfModel.Sample) → (Fin (q4 (q10.run (q29.run (q45.run i)))) → (↥(q2 (q10.run (q29.run (q45.run i)))) → Bool) × Bool) → ℝ) (q47 : Rep q45.stage
                                                                              (g k) q46) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin lanes) _ (fun i => Fin (q4 (q10.run (q29.run
                                                                              (q45.run i))))) (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                              (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q10) q29) q45))) :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              Window) (fixed Window) _ payload _ (fun i => q2 (q10.run (q29.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx
                                                                              (Rep.reidx q3 q10) q29) q45) :); have q53 := (@Transfer.Prog.rep_readType q45.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2)
                                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 (q10.run (q29.run (q45.run i)))⟩) q52 :);
                                                                              have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 (q10.run (q29.run (q45.run i)))))
                                                                              (@Transfer.Prog.models_empty q45.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q54
                                                                              (@Transfer.tr_std q45.stage Type Bool) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Type) (GermKit.U.standard Type) _ (Packet Keys) _ (fun i => ↥(q2 (q10.run (q29.run (q45.run i)))) → Bool)
                                                                              (@Transfer.Prog.models_empty q45.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q57
                                                                              (@Transfer.tr_std q45.stage Type Bool) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (Packet Keys) Bit) _ (fun i => (↥(q2 (q10.run (q29.run (q45.run i)))) → Bool) × Bool) q51 q59 :);
                                                                              have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ Path _ (fun i => Fin (q4 (q10.run (q29.run (q45.run i)))) → (↥(q2 (q10.run (q29.run (q45.run i)))) → Bool) × Bool)
                                                                              (@Transfer.Prog.models_empty q45.stage) q61 :); have q63 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q62 :); have q311 := (fun
                                                                              (q64 : Reidx q45.stage) (q65 : ∀ (i : ShelfModel.Sample), Finite (Fin (q4 (q10.run (q29.run (q45.run (q64.run i))))) → (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run i))))) → Bool) × Bool)) => have q67 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q29) q45) q64 :); have q68 := (Transfer.Prog.models_push _
                                                                              (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q4 (q10.run (q29.run (q45.run (q64.run i))))) (@Transfer.Prog.models_empty q64.stage) q67 :);
                                                                              have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                              (HFin lanes) _ (fun i => Fin (q4 (q10.run (q29.run (q45.run (q64.run i)))))) (@Transfer.Prog.models_empty q64.stage) q69 :);
                                                                              have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 (q10.run (q29.run (q45.run (q64.run i))))))
                                                                              (@Transfer.Prog.models_empty q64.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                              (@Transfer.Prog.models_empty q64.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q29) q45) q64))) :);
                                                                              have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q71 (@Transfer.tr_std q64.stage Type Bool) :);
                                                                              have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                              (Packet Keys) _ (fun i => ↥(q2 (q10.run (q29.run (q45.run (q64.run i))))) → Bool) (@Transfer.Prog.models_empty q64.stage) q73 :);
                                                                              have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q74 (@Transfer.tr_std q64.stage Type Bool) :);
                                                                              have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                              (ProdObj (Packet Keys) Bit) _ (fun i => (↥(q2 (q10.run (q29.run (q45.run (q64.run i))))) → Bool) × Bool) q70 q76 :); have q78 := (Transfer.Prog.rep_readType _
                                                                              (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q103 := (fun (q79 : Obj.El Path) (q80 : Reidx q64.stage) (q81 : (i : ShelfModel.Sample) → Fin (q4 (q10.run (q29.run
                                                                              (q45.run (q64.run (q80.run i)))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q80.run i)))))) → Bool) × Bool) (q82 : Rep q80.stage q79 q81) =>
                                                                              have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin lanes) _ (fun i => Fin (q4 (q10.run (q29.run (q45.run (q64.run
                                                                              (q80.run i))))))) (@Transfer.Prog.models_empty q80.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                              (@Transfer.Prog.models_empty q80.stage) (@Rep.reidx _ _ _ _ _ q67 q80))) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _
                                                                              (fun i => q2 (q10.run (q29.run (q45.run (q64.run (q80.run i)))))) (@Transfer.Prog.models_empty q80.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
                                                                              (Rep.reidx (Rep.reidx q3 q10) q29) q45) q64) q80) :); have q85 := (@Transfer.Prog.rep_readType q80.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2)
                                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 (q10.run (q29.run (q45.run (q64.run
                                                                              (q80.run i)))))⟩) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q80.run i))))))) (@Transfer.Prog.models_empty q80.stage) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q86 (@Transfer.tr_std q80.stage Type Bool) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                              ρ.1.2 → ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet Keys) _ (fun i => ↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q80.run i)))))) → Bool) (@Transfer.Prog.models_empty q80.stage) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q89 (@Transfer.tr_std q80.stage Type Bool) :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                              ρ.1.2 × ρ.2) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (Packet Keys) Bit) _ (fun i => (↥(q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q80.run i)))))) → Bool) × Bool) q83 q91 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q92 :);
                                                                              have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Path _ (fun i => Fin (q4 (q10.run (q29.run (q45.run (q64.run
                                                                              (q80.run i)))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q80.run i)))))) → Bool) × Bool) (@Transfer.Prog.models_empty q80.stage) q93 :); have q97 := (fun
                                                                              (q96 : ShelfModel.Sample) => q65 (q80.run q96) :); have q98 := (@Transfer.Prog.models_assumeProof q80.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _
                                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Path) (@instHFiniteArr _ _ (instHFiniteHFin lanes) q49) (fun i =>
                                                                              ⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q80.run i)))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run
                                                                              (q80.run i)))))) → Bool) × Bool⟩) q97 q94 :); have q100 := (@Transfer.Prog.models_push q80.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Path)
                                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Path) (HFinset.univ Path) (fun i => ⟨PUnit.unit, Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q80.run i)))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q80.run i)))))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) =>
                                                                              @Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q80.run i)))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q80.run i)))))) → Bool) × Bool)
                                                                              (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q80.run i)))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q80.run i)))))) → Bool) × Bool))) q94
                                                                              (Transfer.Prog.rep_read _ _ _ _ _ q95 _ q98) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Path _ q79 _ q81 q100 q82 :);
                                                                              (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q101 :) :); have q104 := (@Transfer.tr_ex q64.stage Path (fun i => Fin (q4 (q10.run (q29.run (q45.run
                                                                              (q64.run i))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run i))))) → Bool) × Bool) (fun i => i ∈ HFinset.univ Path) (fun (i : ShelfModel.Sample) => fun (x80 : Fin
                                                                              (q4 (q10.run (q29.run (q45.run (q64.run i))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run i))))) → Bool) × Bool) => @Membership.mem (Fin (q4 (q10.run (q29.run
                                                                              (q45.run (q64.run i))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run i))))) → Bool) × Bool) (Finset (Fin (q4 (q10.run (q29.run (q45.run (q64.run i))))) → (↥(q2
                                                                              (q10.run (q29.run (q45.run (q64.run i))))) → Bool) × Bool)) _ (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run i))))) → (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run i))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run i))))) → (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run i))))) → Bool) × Bool))) x80) q78 q103 :); have q309 := (fun (q105 : Reidx q64.stage) (q106 : ∀ (i : ShelfModel.Sample), @Exists (Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run i)))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run i)))))) → Bool) × Bool) (fun (x82 : Fin (q4 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run i)))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run i)))))) → Bool) × Bool) => @Membership.mem (Fin (q4 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run i)))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run i)))))) → Bool) × Bool) (Finset (Fin (q4 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run i)))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run i)))))) → Bool) × Bool)) _ (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run i)))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run i)))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run i)))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run i)))))) → Bool) × Bool))) x82)) => have q107 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q10.run (q29.run (q45.run (q64.run (q105.run i)))))) (@Transfer.Prog.models_empty q105.stage)
                                                                              (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q29) q45) q64) q105) :); have q108 := (@Transfer.Prog.rep_readType q105.stage
                                                                              ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run i)))))⟩) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _
                                                                              (fun i => ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run i))))))) (@Transfer.Prog.models_empty q105.stage) q108 :); have q110 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Type) (GermKit.U.standard Type) _ (HFin lanes) _ (fun i => Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run i)))))))
                                                                              (@Transfer.Prog.models_empty q105.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                              (@Transfer.Prog.models_empty q105.stage) (@Rep.reidx _ _ _ _ _ q67 q105))) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ (Packet Keys) _ (fun i => ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run i)))))) → Bool) (@Transfer.Prog.models_empty q105.stage)
                                                                              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q109 (@Transfer.tr_std _ Type Bool))) :);
                                                                              have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q111 (@Transfer.tr_std q105.stage Type Bool) :);
                                                                              have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ (ProdObj (Packet Keys) Bit) _ (fun i => (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run i)))))) → Bool) × Bool) q110 q113 :);
                                                                              have q115 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ (Lane Keys lanes) _ (fun i => Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run i)))))) → (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run i)))))) → Bool) × Bool) q109 q115 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q116 :); have q308 := (fun
                                                                              (q118 : Reidx q105.stage) (q119 : (i : ShelfModel.Sample) → ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Fin (q4 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool)
                                                                              (q120 : Rep q118.stage z q119) => have q123 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))) (@Transfer.Prog.models_empty q118.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
                                                                              (Rep.reidx (Rep.reidx q3 q10) q29) q45) q64) q105) q118) :); have q124 := (@Transfer.Prog.rep_readType q118.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2)
                                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run i))))))⟩) q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (@Transfer.Prog.models_empty q118.stage) q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                              (fixed ℕ) _ lanes _ (fun i => q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) (@Transfer.Prog.models_empty q118.stage) (@Rep.reidx _ _ _ _ _
                                                                              (@Rep.reidx _ _ _ _ _ q67 q105) q118) :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q126 :); have q128 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Type) (GermKit.U.standard Type) _ (HFin lanes) _ (fun i => Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))))
                                                                              (@Transfer.Prog.models_empty q118.stage) q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet Keys) _ (fun i =>
                                                                              ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) (@Transfer.Prog.models_empty q118.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                              (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q125 (@Transfer.tr_std _ Type Bool))) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q129 (@Transfer.tr_std q118.stage Type Bool) :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                              ρ.1.2 × ρ.2) _ _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (Packet Keys) Bit) _ (fun i => (↥(q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) q128 q131 :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                              ρ.1.2 → ρ.2) _ _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Path _ (fun i => Fin (q4 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) q125 q133 :);
                                                                              have q135 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ (Arr Keys Path) _ (fun i => ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Fin (q4 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool)
                                                                              (@Transfer.Prog.models_empty q118.stage) q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i =>
                                                                              ℝ) q136 (@Transfer.tr_std q118.stage Type ℝ) :); have q227 := (fun (q138 : Obj.El (Arr Keys Path)) (q139 : Reidx q118.stage)
                                                                              (q140 : (i : ShelfModel.Sample) → ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Fin (q4 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool)
                                                                              (q141 : Rep q139.stage q138 q140) => have q142 := (@instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (mean (afterSample (g k) q138) - mean (g k)) :);
                                                                              have q143 := (@instSubHy._proof_1 ℝ Real.instSub (mean (afterSample (g k) q138)) (mean (g k)) :); have q144 := (@HMeasure.eval._proof_1 Keys (HDist.measure
                                                                              (HDist.unif Keys)) (afterSample (g k) q138) :); have q145 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
                                                                              (Rep.reidx q3 q10) q29) q45) q64) q105) q118) q139 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) (@Transfer.Prog.models_empty q139.stage) q145 :);
                                                                              have q147 := (@Transfer.Prog.rep_readType q139.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window)
                                                                              (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))⟩) q146 :);
                                                                              have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run (q139.run i))))))))) (@Transfer.Prog.models_empty q139.stage) q147 :); have q151 := (fun (q149 : ShelfModel.Sample) => q30 (q45.run (q64.run (q105.run
                                                                              (q118.run (q139.run q149))))) :); have q154 := (fun (q152 : ShelfModel.Sample) => q11 (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run q152)))))) :);
                                                                              have q155 := (@Transfer.Prog.models_assumeProof q139.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                              (GermKit.U.standard Type) Transfer.Prog.empty Keys) instHFiniteKeys (fun i => ⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i))))))))⟩) q154 q148 :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ instHFiniteKeys) _ q155 :);
                                                                              have q157 := (@Transfer.Prog.models_push q139.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                              (GermKit.U.standard Type) Transfer.Prog.empty Keys) (HFinset.univ Keys) (fun i => ⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i))))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))))
                                                                              (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))))) q148 q156 :);
                                                                              have q158 := (@Transfer.Prog.models_assumeProof q139.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ Keys)
                                                                              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                              (GermKit.U.standard Type) Transfer.Prog.empty Keys) (HFinset.univ Keys)) q12 (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                              Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))⟩) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run (q139.run i))))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i))))))))))) q151 q157 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (HDist.uniform._proof_2 _ q12) _ q158 :);
                                                                              have q160 := (@Transfer.Prog.models_push q139.stage ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                              (GermKit.U.standard Type) Transfer.Prog.empty Keys) (HDist.unif Keys) (fun i => ⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i))))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))))
                                                                              (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run (q139.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk
                                                                              ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))⟩) (@Finset.univ
                                                                              (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i))))))))))) (q30 (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))) q148 q159 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                              (@HDist.measure._proof_1 Keys (HDist.unif Keys)) _ q160 :); have q162 := (@Transfer.Prog.models_push q139.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2)
                                                                              (HMeasure Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) (HDist.measure (HDist.unif Keys)) (fun i =>
                                                                              ⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))) (@FProb.uniform (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i))))))))) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
                                                                              ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i))))))))⟩) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))))) (q30 (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))))) q148 q161 :); have q195 := (fun
                                                                              (q163 : ShelfModel.Stage) => have q193 := (fun (q164 : ShelfModel.Sample → Type) (q165 : Rep q163 Path q164) => have q166 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Type) (GermKit.U.standard Type) _ Path _ q164 (@Transfer.Prog.models_empty q163) q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q166 (@Transfer.tr_std q163 Type ℝ) :); have q168 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                              ρ.1.2 → ρ.2) _ _ q167 :); have q191 := (fun (q169 : Reidx q163) (q170 : (i : ShelfModel.Sample) → q164 (q169.run i) → ℝ) (q171 : Rep q169.stage (g k) q170) =>
                                                                              have q189 := (fun (q172 : ShelfModel.Sample → Type) (q173 : Rep q169.stage Keys q172) => have q174 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ Keys _ q172 (@Transfer.Prog.models_empty q169.stage) q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ Path _ (fun i => q164 (q169.run i)) q174 (Rep.reidx q165 q169) :); have q176 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                              ρ.1.2 → ρ.2) _ _ q175 :); have q187 := (fun (q177 : Reidx q169.stage) (q178 : (i : ShelfModel.Sample) → q172 (q177.run i) → q164 (q169.run (q177.run i)))
                                                                              (q179 : Rep q177.stage q138 q178) => have q180 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => q172 (q177.run i))
                                                                              (@Transfer.Prog.models_empty q177.stage) (Rep.reidx q173 q177) :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Path _
                                                                              (fun i => q164 (q169.run (q177.run i))) q180 (Rep.reidx (Rep.reidx q165 q169) q177) :); have q182 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) (Arr Path
                                                                              (fixed ℝ)) _ (g k) _ (fun i => q170 (q177.run i)) q181 (Rep.reidx q171 q177) :); have q183 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2)
                                                                              (Arr Keys Path) _ q138 _ q178 q182 q179 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q180
                                                                              (@Transfer.tr_std q177.stage Type ℝ) :); have q185 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q184 :);
                                                                              have q186 := (@Transfer.Prog.fits q177.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℝ)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ℝ) (fun ρ =>
                                                                              ρ.1.2 ∘ ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr Keys Path) (Transfer.Prog.push
                                                                              ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ℝ) (Arr Path (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                                              (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) Path) (g k)) q138) (Arr Keys
                                                                              (fixed ℝ)) (fun i => ⟨⟨⟨⟨PUnit.unit, q172 (q177.run i)⟩, q164 (q169.run (q177.run i))⟩, q170 (q177.run i)⟩, q178 i⟩) q183 q185 :);
                                                                              (Transfer.doneBase q177.stage _ q186 :) :); (Transfer.discharge _ _ (Arr Keys Path) _ _ q176 q187 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                              (@Transfer.tr_std q169.stage (Type 1) Type) q189 :) :); (Transfer.discharge _ _ (Arr Path (fixed ℝ)) _ _ q168 q191 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                              (@Transfer.tr_std q163 (Type 1) Type) q193 :) :); have q196 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q4 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) (@Transfer.Prog.models_empty q139.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
                                                                              (@Rep.reidx _ _ _ _ _ q67 q105) q118) q139) :); have q197 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q196 :);
                                                                              have q198 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin lanes) _ (fun i => Fin (q4 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run (q139.run i))))))))) (@Transfer.Prog.models_empty q139.stage) q197 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ (Packet Keys) _ (fun i => ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool)
                                                                              (@Transfer.Prog.models_empty q139.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q148
                                                                              (@Transfer.tr_std _ Type Bool))) :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q199
                                                                              (@Transfer.tr_std q139.stage Type Bool) :); have q201 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q200 :);
                                                                              have q202 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (Packet Keys) Bit) _ (fun i => (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) q198 q201 :); have q203 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q202 :);
                                                                              have q204 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Path _ (fun i => Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) q148 q203 :);
                                                                              have q205 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q46 q47 q64) q105) q118) q139 :);
                                                                              have q206 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) (Arr Path (fixed ℝ)) _ (g k) _ (fun i => q46 (q64.run (q105.run (q118.run
                                                                              (q139.run i))))) q204 q205 :); have q207 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr Keys Path) _ q138 _ q140 q206 q141 :);
                                                                              have q208 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q195) _ q207 :); have q209 := (@Transfer.Prog.models_push q139.stage
                                                                              ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) (fun ρ => ρ.1.2 → ℝ) (Arr Keys (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2)
                                                                              (HMeasure Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) (HDist.measure (HDist.unif Keys))) (afterSample
                                                                              (g k) q138) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run (q139.run i))))))))⟩) (@FProb.toFMeasure (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))) (@FProb.uniform
                                                                              (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i))))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk
                                                                              ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))⟩) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))))
                                                                              (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))))) (q30 (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i))))))))))) (fun i => q46 (q64.run (q105.run (q118.run (q139.run i)))) ∘ q140 i) q162 q208 :); have q210 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                              (fixed ℝ) _ (mean (afterSample (g k) q138)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i))))))))) (@FProb.toFMeasure (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))) (@FProb.uniform (↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))))
                                                                              (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk
                                                                              ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))⟩) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))))
                                                                              (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))))) (q30 (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))))) (q46 (q64.run (q105.run (q118.run (q139.run i)))) ∘ q140 i)) (@Transfer.Prog.models_empty q139.stage)
                                                                              (Transfer.Prog.rep_read _ _ _ _ _ q144 _ q209) :); have q213 := (fun (q212 : ShelfModel.Sample) => q106 (q118.run (q139.run q212)) :); have q215 := (fun
                                                                              (q214 : ShelfModel.Sample) => q65 (q105.run (q118.run (q139.run q214))) :); have q216 := (@Transfer.Prog.models_assumeProof q139.stage ((_ : PUnit.{1}) × Type)
                                                                              (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Path) q99 (fun i => ⟨PUnit.unit, Fin (q4
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → Bool) × Bool⟩) q215 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q139.stage) q203) :);
                                                                              have q217 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Path _ (fun i => Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool)
                                                                              (@Transfer.Prog.models_empty q139.stage) q203 :); have q218 := (@Transfer.Prog.models_push q139.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                                                                              (HFinset Path) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Path) (HFinset.univ Path) (fun i => ⟨PUnit.unit, Fin
                                                                              (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → Bool) × Bool))) q217 (Transfer.Prog.rep_read _ _ _ _ _ q95 _ q216) :); have q219 := (@Transfer.Prog.models_assumeProof q139.stage
                                                                              ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ Path) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                              Finset ρ.2) (HFinset Path) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Path) (HFinset.univ Path)) q66 (fun
                                                                              (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool)
                                                                              (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run (q139.run i)))))))) → Bool) × Bool)))) q213 q218 :); have q220 := (Transfer.Prog.rep_read _ _ _ _ _ (HDist.uniform._proof_2 _ q66) _ q219 :);
                                                                              have q221 := (@Transfer.Prog.models_push q139.stage ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist Path) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                              (GermKit.U.standard Type) Transfer.Prog.empty Path) (HDist.unif Path) (fun i => ⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) =>
                                                                              @FProb.uniform (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run (q139.run i)))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool))) (@HDist.uniform._proof_1
                                                                              (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool)))) (q106 (q118.run
                                                                              (q139.run i)))))) q217 q220 :); have q222 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 Path (HDist.unif Path)) _ q221 :);
                                                                              have q223 := (@Transfer.Prog.models_push q139.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure Path) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                              (GermKit.U.standard Type) Transfer.Prog.empty Path) (HDist.measure (HDist.unif Path)) (fun i => ⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) =>
                                                                              @FProb.toFMeasure (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run (q139.run i)))))))) → Bool) × Bool) (@FProb.uniform (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk
                                                                              ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → Bool) × Bool)))) (q106 (q118.run (q139.run i))))))) q217 q222 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr Path
                                                                              (fixed ℝ)) _ (g k) _ (fun i => q46 (q64.run (q105.run (q118.run (q139.run i))))) q223 q205 :); have q225 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                                              (mean (g k)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) (@FProb.toFMeasure (Fin (q4 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) (@FProb.uniform (Fin
                                                                              (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk
                                                                              ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool)))) (q106 (q118.run (q139.run i))))))) (q46
                                                                              (q64.run (q105.run (q118.run (q139.run i)))))) q210 (Transfer.Prog.rep_read _ _ _ _ _ q211 _ q224) :); have q226 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                              (fixed ℝ) _ (mean (afterSample (g k) q138) - mean (g k)) _ (fun (i : ShelfModel.Sample) => @HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run (q139.run i))))))))) (@FProb.toFMeasure (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))))
                                                                              (@FProb.uniform (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run (q139.run i))))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))))
                                                                              (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                              Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))⟩) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run (q139.run i))))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i))))))))))) (q30
                                                                              (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))))) (q46 (q64.run (q105.run (q118.run (q139.run i)))) ∘ q140 i)) (@FMeasure.eval (Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → Bool) × Bool) (@FProb.toFMeasure (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) (@FProb.uniform (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk
                                                                              ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → (↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run
                                                                              (q139.run i)))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run (q139.run i)))))))) → Bool) × Bool)))) (q106 (q118.run (q139.run i))))))) (q46
                                                                              (q64.run (q105.run (q118.run (q139.run i))))))) (@Transfer.Prog.models_empty q139.stage) (Transfer.Prog.rep_read _ _ _ _ _ q143 _ q225) :);
                                                                              (Transfer.Prog.rep_read _ _ _ _ _ q142 _ q226 :) :); have q228 := (opack_rep (Arr Keys Path) _ (fun z => (mean (afterSample (g k) z) - mean (g k)) ^ 2) _ _ (fun
                                                                              (i : ShelfModel.Sample) => fun (x116 : ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Fin (q4 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) => @HPow.hPow ℝ ℕ ℝ _ (@HSub.hSub ℝ ℝ ℝ _
                                                                              (@FMeasure.eval (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (@FProb.toFMeasure (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i)))))))) (@FProb.uniform (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))))) (@HDist.uniform._proof_1
                                                                              (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))⟩) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))))
                                                                              (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))))) (q30 (q45.run (q64.run (q105.run (q118.run i))))))))) (q46 (q64.run
                                                                              (q105.run (q118.run i))) ∘ x116)) (@FMeasure.eval (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (@FProb.toFMeasure (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (@FProb.uniform (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool)))
                                                                              (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                              Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool)))) (q106 (q118.run i)))))) (q46 (q64.run (q105.run (q118.run i)))))) 2) q135
                                                                              (@Transfer.tr_std q118.stage Type ℝ) q227 :); have q229 := (@Transfer.Prog.models_push q118.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                                                                              (Arr (Arr Keys Path) (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                              Type) (GermKit.U.standard Type) Transfer.Prog.empty (Arr Keys Path)) (fixed ℝ)) (error (g k)) (fun i => ⟨⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run i))))))) → Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → Bool) × Bool⟩, ℝ⟩) (fun (i : ShelfModel.Sample) => fun (x116 : ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Fin
                                                                              (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) =>
                                                                              @HPow.hPow ℝ ℕ ℝ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (@FProb.toFMeasure (↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (@FProb.uniform (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (@Finset.univ
                                                                              (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))))
                                                                              (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                              Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))⟩) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))))) (q30 (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))))) (q46 (q64.run (q105.run (q118.run i))) ∘ x116)) (@FMeasure.eval (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (@FProb.toFMeasure (Fin (q4 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (@FProb.uniform (Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (@Finset.univ
                                                                              (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool)
                                                                              (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk
                                                                              ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool)))) (q106 (q118.run i)))))) (q46 (q64.run (q105.run
                                                                              (q118.run i)))))) 2) q137 q228 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Arr Keys Path) _ z _ q119 q229 q120 :); have q236 := (fun
                                                                              (q234 : ShelfModel.Sample) => q30 (q45.run (q64.run (q105.run (q118.run q234)))) :); have q239 := (fun (q237 : ShelfModel.Sample) => q11 (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run q237))))) :); have q240 := (@Transfer.Prog.models_assumeProof q118.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _
                                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) instHFiniteKeys (fun i => ⟨PUnit.unit, ↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run i)))))))⟩) q239 q125 :); have q241 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                              (@HFinset.univ._proof_2 _ instHFiniteKeys) _ q240 :); have q242 := (@Transfer.Prog.models_push q118.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                                                                              (HFinset Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) (HFinset.univ Keys) (fun i => ⟨PUnit.unit, ↥(q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))))) q125 q241 :);
                                                                              have q243 := (@Transfer.Prog.models_assumeProof q118.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ Keys)
                                                                              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                              (GermKit.U.standard Type) Transfer.Prog.empty Keys) (HFinset.univ Keys)) q12 (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                              Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))⟩) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))))) q236 q242 :);
                                                                              have q244 := (Transfer.Prog.rep_read _ _ _ _ _ (HDist.uniform._proof_2 _ q12) _ q243 :); have q245 := (@Transfer.Prog.models_push q118.stage
                                                                              ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys)
                                                                              (HDist.unif Keys) (fun i => ⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform
                                                                              (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))))
                                                                              (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))))) (@HDist.uniform._proof_1 (@Subtype.mk
                                                                              ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run i)))))))⟩) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))))) (q30 (q45.run (q64.run (q105.run (q118.run i)))))))) q125 q244 :);
                                                                              have q246 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 Keys (HDist.unif Keys)) _ q245 :); have q247 := (@Transfer.Prog.models_push q118.stage
                                                                              ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys)
                                                                              (HDist.measure (HDist.unif Keys)) (fun i => ⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))⟩) (fun (i : ShelfModel.Sample) =>
                                                                              @FProb.toFMeasure (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (@FProb.uniform (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i)))))))) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk
                                                                              ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))⟩) (@Finset.univ (↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))))) (q30 (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))))) q125 q246 :); have q281 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) (Arr Path (fixed ℝ)) _ (g k) _ (fun i => q46
                                                                              (q64.run (q105.run (q118.run i)))) q134 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q46 q47 q64) q105) q118) :);
                                                                              have q282 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr Keys Path) _ z _ q119 q281 q120 :); have q283 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                              (Transfer.doneClose _ _ q280) _ q282 :); have q284 := (@Transfer.Prog.models_push q118.stage ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) (fun ρ => ρ.1.2 → ℝ)
                                                                              (Arr Keys (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                              (GermKit.U.standard Type) Transfer.Prog.empty Keys) (HDist.measure (HDist.unif Keys))) (afterSample (g k) z) (fun (i : ShelfModel.Sample) => @Sigma.mk
                                                                              ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))⟩) (@FProb.toFMeasure (↥(q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (@FProb.uniform (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))))
                                                                              (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type)
                                                                              (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))⟩) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))))) (q30 (q45.run (q64.run (q105.run
                                                                              (q118.run i)))))))))) (fun i => q46 (q64.run (q105.run (q118.run i))) ∘ q119 i) q247 q283 :); have q285 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                                              (mean (afterSample (g k) z)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))))
                                                                              (@FProb.toFMeasure (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (@FProb.uniform (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i)))))))) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk
                                                                              ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))⟩) (@Finset.univ (↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))))) (q30 (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))))) (q46 (q64.run (q105.run (q118.run i))) ∘ q119 i)) (@Transfer.Prog.models_empty q118.stage)
                                                                              (Transfer.Prog.rep_read _ _ _ _ _ q233 _ q284) :); have q287 := (fun (q286 : ShelfModel.Sample) => q106 (q118.run q286) :); have q289 := (fun
                                                                              (q288 : ShelfModel.Sample) => q65 (q105.run (q118.run q288)) :); have q290 := (@Transfer.Prog.models_assumeProof q118.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                              Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Path) q99 (fun i => ⟨PUnit.unit, Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool⟩) q289
                                                                              (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q118.stage) q133) :); have q291 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                              (GermKit.U.standard Type) _ Path _ (fun i => Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run i))))))) → Bool) × Bool) (@Transfer.Prog.models_empty q118.stage) q133 :); have q292 := (@Transfer.Prog.models_push q118.stage
                                                                              ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Path) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Path)
                                                                              (HFinset.univ Path) (fun i => ⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run i))))))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool))) q291
                                                                              (Transfer.Prog.rep_read _ _ _ _ _ q95 _ q290) :); have q293 := (@Transfer.Prog.models_assumeProof q118.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
                                                                              ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ Path) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Path)
                                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Path) (HFinset.univ Path)) q66 (fun (i : ShelfModel.Sample) =>
                                                                              @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool)))) q287 q292 :);
                                                                              have q294 := (Transfer.Prog.rep_read _ _ _ _ _ (HDist.uniform._proof_2 _ q66) _ q293 :); have q295 := (@Transfer.Prog.models_push q118.stage
                                                                              ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist Path) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Path)
                                                                              (HDist.unif Path) (fun i => ⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run
                                                                              (q105.run (q118.run i))))))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool)))
                                                                              (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                              Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool)))) (q106 (q118.run i))))) q291 q294 :); have q296 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                              (@HDist.measure._proof_1 Path (HDist.unif Path)) _ q295 :); have q297 := (@Transfer.Prog.models_push q118.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2)
                                                                              (HMeasure Path) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Path) (HDist.measure (HDist.unif Path)) (fun i =>
                                                                              ⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (@FProb.uniform (Fin (q4 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (Fintype.ofFinite
                                                                              (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk
                                                                              ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool)))) (q106 (q118.run i)))))) q291 q296 :);
                                                                              have q298 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr Path (fixed ℝ)) _ (g k) _ (fun i => q46 (q64.run (q105.run (q118.run i)))) q297
                                                                              (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q46 q47 q64) q105) q118) :); have q299 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                                              (mean (g k)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (@FProb.toFMeasure (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (@FProb.uniform (Fin (q4 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (Fintype.ofFinite
                                                                              (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk
                                                                              ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run
                                                                              (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2
                                                                              (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool)))) (q106 (q118.run i)))))) (q46 (q64.run (q105.run
                                                                              (q118.run i))))) q285 (Transfer.Prog.rep_read _ _ _ _ _ q211 _ q298) :); have q300 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (mean (afterSample
                                                                              (g k) z) - mean (g k)) _ (fun (i : ShelfModel.Sample) => @HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i)))))))) (@FProb.toFMeasure (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (@FProb.uniform (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i)))))))) (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
                                                                              ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))⟩)
                                                                              (@Finset.univ (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i)))))))) (Fintype.ofFinite ↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i)))))))))) (q30 (q45.run (q64.run (q105.run (q118.run i))))))))) (q46 (q64.run (q105.run (q118.run i))) ∘ q119 i)) (@FMeasure.eval (Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool)
                                                                              (@FProb.toFMeasure (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → Bool) × Bool) (@FProb.uniform (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run
                                                                              (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk
                                                                              ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q10.run
                                                                              (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool⟩) (@Finset.univ
                                                                              (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → Bool) × Bool)
                                                                              (Fintype.ofFinite (Fin (q4 (q10.run (q29.run (q45.run (q64.run (q105.run (q118.run i))))))) → (↥(q2 (q10.run (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run i))))))) → Bool) × Bool)))) (q106 (q118.run i)))))) (q46 (q64.run (q105.run (q118.run i)))))) (@Transfer.Prog.models_empty q118.stage)
                                                                              (Transfer.Prog.rep_read _ _ _ _ _ q232 _ q299) :); have q301 := (Transfer.tr_eq _ _ (ieval (error (g k)) z) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q122 _ q230)
                                                                              (Transfer.Prog.rep_read _ _ _ _ _ q231 _ q300) :); have q306 := (fun (q302 : ShelfModel.Sample) => have q303 := (q11 (q29.run (q45.run (q64.run (q105.run
                                                                              (q118.run q302))))) :); have q304 := (q30 (q45.run (q64.run (q105.run (q118.run q302)))) :); (q0 _ _ q303 q304 (q46 (q64.run (q105.run (q118.run q302)))) (q65
                                                                              (q105.run (q118.run q302))) (q106 (q118.run q302)) (q119 q302) :) :); (Transfer.doneBase q118.stage _ (Transfer.finish _ _ q301 q306) :) :);
                                                                              (Transfer.discharge _ _ Samples _ _ q117 q308 :) :); (Transfer.dischargeProof _ _ _ (id q66) _ q104 q309 :) :); (Transfer.dischargeProof _ _ _ q50 _
                                                                              (Transfer.tr_fact (IsHFinite Path) _ q63) q311 :) :); (Transfer.discharge _ _ (Arr Path (fixed ℝ)) _ _ q44 q313 :) :); (Transfer.dischargeProof _ _ _
                                                                              (id q12) _ q28 q315 :) :); (Transfer.dischargeProof _ _ _ (id instHFiniteKeys) _ (Transfer.tr_fact (IsHFinite Keys) _ q9) q317 :) :);
                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q319 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q321 :)
                                                                            exact Transfer.doneClose _ _ q323); clear z; intro capture capture capture capture capture capture capture z); rfl
  obtain ⟨z,hz⟩ := pass_all samples_tiny (fun k => error (g k))
    (by intro k z; rw [err]; positivity)
    (show 0 < (hsqrt n)⁻¹ by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              let q4 := hsqrt n ^ 2
                              let q5 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max n 0) n) fun h => n) (Tropic.fork q3 2 (fun h => max n 0) (Tropic.fork q3 3 (fun h =>
                                Tropic.Op.sub q3 q4 (max n 0)) fun h => q4)) }
                              have q6 := Tropic.spot_intro q3 q5 0 (Tropic.Op.sub q3 (max n 0) n) 11 rfl rfl
                              have q7 := Tropic.Lin.radd _ _ _ _ q6 _ _ (Tropic.spot_intro q3 q5 1 n 11 rfl rfl) _ _ (Tropic.spot_intro q3 q5 2 (max n 0) 11 rfl rfl) (Tropic.Op.subRow q3 (max n 0) n)
                              have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 q5 _ _ (@Tropic.spot_intro q3 q5 3 _ 11 rfl rfl) _ _ (Tropic.spot_intro q3 q5 2 (max n 0) 11 rfl rfl) q4 _ (@Tropic.spot_intro q3 q5 4 q4 11 rfl rfl)
                                (@Tropic.Op.subRow q3 q4 _))
                              have q9 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q8
                              have q10 := Tropic.Step.inv_good q3 (hsqrt n) ((hsqrt n)⁻¹) rfl true true
                              have q17 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q4 _) (@And.right _ _ (@trop_hsqrt n)))
                              have q18 := Tropic.spot_intro q3 q5 3 (Tropic.Op.sub q3 q4 (max n 0)) 11 rfl rfl
                              let q19 := Tropic.Step.zero q3
                              have q20 := Tropic.Lin.ofGood _ _ true n false _ _ q6 (Tropic.Op.maxX q3 n q19)
                              have q21 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 0)) q20 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofGood _ _ _ n _ _ _ q18 q17)
                              have q22 := Tropic.checked q3 q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))))
                                (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 1))) 11 rfl rfl
                              have q23 := @Iff.mp (0 < n) (¬Tropic.Good q3 true true n) (Tropic.Op.ltNot q3 q19 n) (And.left inf)
                              have q25 := fun (q1 : ¬0 < (hsqrt n)⁻¹) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (hsqrt n)⁻¹) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q11) :); have q13 := (Tropic.Step.sign_zero q3 (hsqrt n)
                                (@And.left _ _ (@trop_hsqrt n)) (Iff.mp q10 (Classical.byContradiction q12)) :); have q14 := (@Iff.mpr (Tropic.Good q3 false false q4) (Tropic.Good q3 false false (hsqrt n)) (Tropic.Step.pow_zero_link q3
                                (hsqrt n) q4 1 rfl) q13 :); have q15 := (Tropic.Lin.ofGood q3 q5 true n true q4 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q3 q5 4 q4 11 rfl rfl) (Tropic.Step.of_zero q3 q4 true q14) :);
                                have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true n _ q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q15 :);
                                (Tropic.Lin.finish q3 q5 true n true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q3 q5 1 n 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q21) 0 q22 q23 :)
                              exact Classical.byContradiction q25))
    (fun k => by
      have hi := mean_error (I := Keys) (g k) (fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 := ieval (g k) i
                                                            let q3 := |q2|
                                                            have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                            let q7 := Tropic.Step.one q6
                                                            let q8 := Scale.R.val (f k i)
                                                            let q9 := q2 - q8
                                                            have q10 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q9) (@Iff.refl _) (close k i)
                                                            let q12 := Tropic.Op.neg q6 q2
                                                            let q13 := Tropic.Step.zero q6
                                                            let q14 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q2) fun h => q13))
                                                                                               (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q3 q12) (Tropic.fork q6 4 (fun h => q3) fun h => 2))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h =>
                                                              q7) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q3 2) fun h => q9)) (Tropic.fork q6 9 (fun h => q8) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q3 q2) fun h =>
                                                              Tropic.Op.sub q6 q8 q7))) }
                                                            have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q13 23 rfl rfl)
                                                              (Tropic.Op.negRow q6 q2)
                                                            have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q14 3 _ 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q3 23 rfl rfl)
                                                              (Tropic.Op.subRow q6 q3 q12)
                                                            have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                            have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q14 5 2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 6 q7 23 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                                            have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 7 _ 23 rfl rfl) _ _
                                                              (Tropic.spot_intro q6 q14 5 2 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 4 q3 23 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ (@Tropic.Lin.rzNeg q6 q14 _
                                                              (@Tropic.Lin.radd q6 q14 q9 _ (@Tropic.spot_intro q6 q14 8 q9 23 rfl rfl) q8 _ (@Tropic.spot_intro q6 q14 9 q8 23 rfl rfl) q2 _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl)
                                                              (@Tropic.Op.subRow q6 q2 q8)))
                                                            have q20 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
                                                            have q21 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q13)
                                                            have q22 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q14 2 q13 23 rfl rfl) q21
                                                            let q24 := Tropic.Step.two q6
                                                            have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 7 _ 23 rfl rfl) _ _
                                                              (Tropic.spot_intro q6 q14 5 2 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 4 q3 23 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ (@Tropic.Lin.rzPlus q6 q14 _
                                                              (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 11 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q6 q14 6 q7 23 rfl rfl) q8 _ (@Tropic.spot_intro q6 q14 9 q8 23 rfl rfl)
                                                              (@Tropic.Op.subRow q6 q8 q7)) _ (@Tropic.Lin.radd q6 q14 q9 _ (@Tropic.spot_intro q6 q14 8 q9 23 rfl rfl) q8 _ (@Tropic.spot_intro q6 q14 9 q8 23 rfl rfl) q2 _
                                                              (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) (@Tropic.Op.subRow q6 q2 q8)))
                                                            have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 10 _ 23 rfl rfl) q2 _
                                                              (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 4 q3 23 rfl rfl) (@Tropic.Op.subRow q6 q3 q2)) _ q18) _ q25
                                                            have q33 := Iff.mp (@RTrop.le G (f k i) 1) (And.right (b k i))
                                                            have q34 := @Iff.mp (@LE.le (Obj.El (fixed ℝ)) _ q8 (@Scale.R.val G 1)) (Tropic.Good q6 true true (Tropic.Op.sub q6 q8 q7)) (Tropic.Op.leSub q6 q8 q7) q33
                                                            have q35 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q6 q14 11 _ 23 rfl rfl) q34
                                                            have q38 := fun (q36 : Tropic.Promo q6 true q7 q9) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q14 _ _ q9 _ (Tropic.spot_intro q6 q14 8 q9 23 rfl rfl) q7 _
                                                              (Tropic.spot_intro q6 q14 6 q7 23 rfl rfl) q10 (@Tropic.Step.cmp_link q6 q24 q7 q9 (@Tropic.Step.promo_cmp q6 q7 q9 _ q36) (@Tropic.Step.cmp_z q6 _ q7 q9 q10)) _
                                                              (@Tropic.Mag.weak q6 q14 _ q24 q7 _ (Tropic.spot_intro q6 q14 6 q7 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q14 8 q9 23 rfl rfl) (@Tropic.Step.promo_cmp q6 q7 q9 _ q36)
                                                              (@Tropic.Step.cmp_z q6 _ q7 q9 q10) (@Tropic.Mag.twoMark q6 _)) (@Tropic.checked q6 q14 _ 23 rfl rfl))
                                                            have q39 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 8 q9 23 rfl rfl) q38
                                                            have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q39
                                                            have q49 := @Iff.mp _ (Tropic.Good q6 true false q8) (@RTrop.le G 0 (f k i)) (And.left (b k i))
                                                            have q50 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q14 9 q8 23 rfl rfl) q49
                                                            have q60 := fun (q1 : ¬q3 ≤ 2) => have q31 := (fun (q29 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 _)
                                                              (@Tropic.Step.sign_cover q6 _ q29)) :); have q32 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q6 q14 7 _ 23 rfl rfl) (Classical.byContradiction q31) :);
                                                              have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q32 _ q40 :); have q43 := (fun (q23 : ¬Tropic.Cmp q6 q24 q7 (Tropic.Op.sub q6 q3 q2)) =>
                                                              have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q14 10 _ 23 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _ _
                                                              (Tropic.Lin.ofZero _ _ true q7 _ q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q27 :); (Tropic.Lin.finish q6 q14 true q7 true (Tropic.Pack.spot (Nat.pow 23 6))
                                                              (Tropic.spot_intro q6 q14 6 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                              (Nat.pow 23 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 6)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 23 8)))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q41) 0 (@Tropic.checked q6 q14 _ 23 rfl rfl) (Tropic.Step.pos_one q6) :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _
                                                              (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q10) :); have q45 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q3 q12) true (Tropic.Op.maxComp q6 q2 q12 q44) :);
                                                              have q46 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q6 q14 3 _ 23 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 23 2))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q20) _ q47 :);
                                                              have q55 := (fun (q11 : ¬Tropic.Promo q6 false q7 q9) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 8 q9 23 rfl rfl) q11 :);
                                                              have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q50 (Tropic.Pack.spot (Nat.pow 23 8)) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                              (Nat.pow 23 7)) q32 _ q52 :); (Tropic.Lin.finish q6 q14 true q7 true (Tropic.Pack.spot (Nat.pow 23 6)) (@Tropic.spot_intro q6 _ 6 q7 23 rfl rfl) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                              (Tropic.Pack.spot (Nat.pow 23 6)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
                                                              (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
                                                              (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8)))))
                                                              (Tropic.Lin.plus _ _ _ _ _ q48 _ q53) 1 (@Tropic.checked q6 q14 _ 23 rfl rfl) (Tropic.Step.pos_one q6) :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _
                                                              (Classical.byContradiction q55) :); have q57 := (Tropic.Step.cmp_link _ q24 _ _ q56 (Tropic.Step.cmp_z _ _ _ _ q10) :); have q58 := (Tropic.Mag.weak _ _ _ q24 _ _
                                                              (Tropic.spot_intro q6 q14 6 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 8 q9 23 rfl rfl) q56 (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                              have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 23 rfl rfl) q10 q57 _ q58
                                                              (@Tropic.checked q6 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :)
                                                            exact Classical.byContradiction q60))
      have lo : 0 ≤ mean (error (I := Keys) (g k)) := by
        (suffices q0 : ∀ (capture : Window) (capture_1 : Nat) (capture_2 : Finite (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool)) (capture_3 : ∃ (i : ↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool), @Membership.mem
           (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool) (Finset (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool)) (@SetLike.instMembership (Finset (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool))
           (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool) (@Finset.instSetLike (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool))) (@Finset.univ (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool) (@Fintype.ofFinite
           (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2)
           (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool)) capture_2)))) i) (capture_4 : Finite ↥capture) (capture_5 : ∃ (i : ↥capture), @Membership.mem (↥capture)
           (Finset ↥capture) (@SetLike.instMembership (Finset ↥capture) (↥capture) (@Finset.instSetLike ↥capture)) (@Finset.univ (↥capture) (@Fintype.ofFinite (↥capture) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun
           (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit ↥capture) capture_4)))) i) (capture_6 : (Fin capture_1 → Prod
           (↥capture → Bool) Bool) → Real) (capture_7 : Finite (Fin capture_1 → Prod (↥capture → Bool) Bool)) (capture_8 : ∃ (i : Fin capture_1 → Prod (↥capture → Bool) Bool), @Membership.mem (Fin capture_1 → Prod (↥capture → Bool) Bool)
           (Finset (Fin capture_1 → Prod (↥capture → Bool) Bool)) (@SetLike.instMembership (Finset (Fin capture_1 → Prod (↥capture → Bool) Bool)) (Fin capture_1 → Prod (↥capture → Bool) Bool) (@Finset.instSetLike (Fin capture_1 → Prod
           (↥capture → Bool) Bool))) (@Finset.univ (Fin capture_1 → Prod (↥capture → Bool) Bool) (@Fintype.ofFinite (Fin capture_1 → Prod (↥capture → Bool) Bool) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
           Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin capture_1 → Prod (↥capture → Bool) Bool)) capture_7)))) i), @LE.le Real Real.instLE
           (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@FMeasure.eval (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool) (@FProb.toFMeasure (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool)
           (@FProb.uniform (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool) (@Finset.univ (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool) (@Fintype.ofFinite (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool)
           (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit
           (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool)) capture_2)))) (HDist.uniform._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) =>
           Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) => ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership
           (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun
           (ρ : PUnit.{1}) => Type) PUnit.unit (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool)) (@Finset.univ (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool) (@Fintype.ofFinite (↥capture → Fin capture_1 → Prod
           (↥capture → Bool) Bool) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
           Type) PUnit.unit (↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool)) capture_2))))) capture_3)))) fun (z : ↥capture → Fin capture_1 → Prod (↥capture → Bool) Bool) => @HPow.hPow Real Nat Real (@instHPow Real Nat
           (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@FMeasure.eval (↥capture) (@FProb.toFMeasure (↥capture) (@FProb.uniform (↥capture) (@Finset.univ (↥capture)
           (@Fintype.ofFinite (↥capture) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
           Type) PUnit.unit ↥capture) capture_4)))) (HDist.uniform._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma
           (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) => ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2
           (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
           Type) PUnit.unit ↥capture) (@Finset.univ (↥capture) (@Fintype.ofFinite (↥capture) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) =>
           Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit ↥capture) capture_4))))) capture_5)))) (@Function.comp (↥capture) (Fin capture_1 → Prod (↥capture → Bool) Bool) Real capture_6 z)) (@FMeasure.eval
           (Fin capture_1 → Prod (↥capture → Bool) Bool) (@FProb.toFMeasure (Fin capture_1 → Prod (↥capture → Bool) Bool) (@FProb.uniform (Fin capture_1 → Prod (↥capture → Bool) Bool) (@Finset.univ (Fin capture_1 → Prod
           (↥capture → Bool) Bool) (@Fintype.ofFinite (Fin capture_1 → Prod (↥capture → Bool) Bool) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
           Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin capture_1 → Prod (↥capture → Bool) Bool)) capture_7)))) (HDist.uniform._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
           Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) =>
           ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun
           (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin capture_1 → Prod (↥capture → Bool) Bool)) (@Finset.univ (Fin capture_1 → Prod (↥capture → Bool) Bool) (@Fintype.ofFinite
           (Fin capture_1 → Prod (↥capture → Bool) Bool) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun
           (ρ : PUnit.{1}) => Type) PUnit.unit (Fin capture_1 → Prod (↥capture → Bool) Bool)) capture_7))))) capture_8)))) capture_6)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) from (by
            set_option backward.isDefEq.respectTransparency false in
            have q6 := @instHFiniteArr _ _ instHFiniteKeys (@instHFiniteFixedOfFinite _ Bool.instFinite)
            have q7 := @instHFiniteProdObj _ _ q6 (@instHFiniteFixedOfFinite _ Bool.instFinite)
            have q8 := @instHFiniteArr _ _ instHFiniteKeys (@instHFiniteArr _ _ (instHFiniteHFin lanes) q7)
            let q9 := GermKit.U.standard Type
            let q13 := HFin lanes
            let q17 := Packet Keys
            let q21 := ProdObj q17 Bit
            let q26 := Arr Keys Path
            have q31 := id (@HDist.unif._proof_1 _ q8 instNonemptyElSamples)
            let q61 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q9 Transfer.Prog.empty q26
            let q64 := HFinset q26
            let q65 := HFinset.univ q26
            have q77 := @HDist.unif._proof_1 _ instHFiniteKeys instNonemptyElKeys
            let q87 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q9 Transfer.Prog.empty Keys
            let q110 := fixed ℝ
            let q116 := Arr Path q110
            have q117 := id (@instHFiniteArr _ _ (instHFiniteHFin lanes) q7)
            have q133 := @HDist.unif._proof_1 _ (@instHFiniteArr _ _ (instHFiniteHFin lanes) q7) (@lane_nonempty Keys lanes)
            have q166 := @HFinset.univ._proof_2 _ (@instHFiniteArr _ _ (instHFiniteHFin lanes) q7)
            let q169 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q9 Transfer.Prog.empty Path
            have q171 := @instHFiniteArr _ _ (instHFiniteHFin lanes) q7
            let q181 := HDist.unif q26
            have q182 := @lane_nonempty Keys lanes
            have q183 := @HMeasure.eval._proof_1 q26 (HDist.measure q181) (error (g k))
            have q199 := HDist.uniform._proof_2 _ (@HDist.unif._proof_1 _ q8 instNonemptyElSamples)
            have q282 := @HMeasure.eval._proof_1 Path (HDist.measure (HDist.unif Path)) (g k)
            have q325 := fun (q1 : ShelfModel.Stage) => have q323 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q2
              (@Transfer.Prog.models_empty q1) q3 :); have q11 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload)
              (fun i => ⟨PUnit.unit, q2 i⟩) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) q11 :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q9 _ q17 _ (fun i => ↥(q2 i) → Bool) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ q9 _ _ _ _ q12 (@Transfer.tr_std q1 Type Bool))) :);
              have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bit _ (fun i => Bool) q18 (@Transfer.tr_std q1 Type Bool) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q321 := (fun
              (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (SlackN 690000000) q4) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q15 := (Transfer.Prog.rep_readType _
              (fun ρ => Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q13 _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q9 _ q21 _ (fun i => (↥(q2 i) → Bool) × Bool) q16 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Path _ (fun i => Fin
              (q4 i) → (↥(q2 i) → Bool) × Bool) q12 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q26 _ (fun i => ↥(q2 i) → Fin
              (q4 i) → (↥(q2 i) → Bool) × Bool) (@Transfer.Prog.models_empty q1) q25 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q27 :); have q319 := (fun (q29 : Reidx q1) (q30 : ∀ (i : ShelfModel.Sample), Finite
              (↥(q2 (q29.run i)) → Fin (q4 (q29.run i)) → (↥(q2 (q29.run i)) → Bool) × Bool)) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Keys _ (fun i => ↥(q2 (q29.run i))) (@Transfer.Prog.models_empty q29.stage)
              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx q1 _ _ _ q2 q3 q29))) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q9 _ q13 _ (fun i => Fin (q4 (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q29.stage)
              (@Rep.reidx q1 _ _ _ q4 q5 q29))) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q17 _ (fun i => ↥(q2 (q29.run i)) → Bool) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
              (@Transfer.Prog.models_push _ _ _ q9 _ _ _ _ q32 (@Transfer.tr_std _ Type Bool))) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bit _ (fun i => Bool) q34 (@Transfer.tr_std q29.stage Type Bool) :);
              have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q21 _ (fun i => (↥(q2 (q29.run i)) → Bool) × Bool) q33 q36 :);
              have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Path _ (fun i => Fin (q4 (q29.run i)) → (↥(q2 (q29.run i)) → Bool) × Bool) q32 q38 :);
              have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q69 := (fun (q41 : Obj.El q26) (q42 : Reidx q29.stage) (q43 : (i : ShelfModel.Sample) → ↥(q2 (q29.run (q42.run i))) → Fin (q4 (q29.run
              (q42.run i))) → (↥(q2 (q29.run (q42.run i))) → Bool) × Bool) (q44 : Rep q42.stage q41 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q29.run (q42.run i)))
              (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q3 q29) q42) :); have q46 := (@Transfer.Prog.rep_readType q42.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window)
              (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 (q29.run (q42.run i))⟩) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Keys _ (fun i => ↥(q2 (q29.run (q42.run i))))
              (@Transfer.Prog.models_empty q42.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q4 (q29.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx
              (Rep.reidx q5 q29) q42) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q13 _ (fun i => Fin (q4 (q29.run (q42.run i))))
              (@Transfer.Prog.models_empty q42.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q17 _ (fun i => ↥(q2 (q29.run (q42.run i))) → Bool) (@Transfer.Prog.models_empty q42.stage)
              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q9 _ _ _ _ q47 (@Transfer.tr_std _ Type Bool))) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bit _ (fun i => Bool) q51
              (@Transfer.tr_std q42.stage Type Bool) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q21 _ (fun i => (↥(q2 (q29.run
              (q42.run i))) → Bool) × Bool) q50 q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Path _ (fun i => Fin (q4 (q29.run
              (q42.run i))) → (↥(q2 (q29.run (q42.run i))) → Bool) × Bool) q47 q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q26 _
              (fun i => ↥(q2 (q29.run (q42.run i))) → Fin (q4 (q29.run (q42.run i))) → (↥(q2 (q29.run (q42.run i))) → Bool) × Bool) (@Transfer.Prog.models_empty q42.stage) q57 :); have q60 := (fun (q59 : ShelfModel.Sample) => q30
              (q42.run q59) :); have q62 := (@Transfer.Prog.models_assumeProof q42.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q61 q8 (fun i => ⟨PUnit.unit, ↥(q2 (q29.run (q42.run i))) → Fin (q4 (q29.run (q42.run i))) → (↥(q2
              (q29.run (q42.run i))) → Bool) × Bool⟩) q60 q58 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q8) _ q62 :); have q66 := (@Transfer.Prog.models_push q42.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
              Finset ρ.2) q64 q61 q65 (fun i => ⟨PUnit.unit, ↥(q2 (q29.run (q42.run i))) → Fin (q4 (q29.run (q42.run i))) → (↥(q2 (q29.run (q42.run i))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (↥(q2 (q29.run
              (q42.run i))) → Fin (q4 (q29.run (q42.run i))) → (↥(q2 (q29.run (q42.run i))) → Bool) × Bool) (Fintype.ofFinite (↥(q2 (q29.run (q42.run i))) → Fin (q4 (q29.run (q42.run i))) → (↥(q2 (q29.run
              (q42.run i))) → Bool) × Bool))) q58 q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q26 _ q41 _ q43 q66 q44 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q67 :) :);
              have q70 := (@Transfer.tr_ex q29.stage q26 (fun i => ↥(q2 (q29.run i)) → Fin (q4 (q29.run i)) → (↥(q2 (q29.run i)) → Bool) × Bool) (fun i => i ∈ q65) (fun (i : ShelfModel.Sample) => fun (x58 : ↥(q2 (q29.run i)) → Fin (q4
              (q29.run i)) → (↥(q2 (q29.run i)) → Bool) × Bool) => @Membership.mem (↥(q2 (q29.run i)) → Fin (q4 (q29.run i)) → (↥(q2 (q29.run i)) → Bool) × Bool) (Finset (↥(q2 (q29.run i)) → Fin (q4 (q29.run i)) → (↥(q2
              (q29.run i)) → Bool) × Bool)) _ (@Finset.univ (↥(q2 (q29.run i)) → Fin (q4 (q29.run i)) → (↥(q2 (q29.run i)) → Bool) × Bool) (Fintype.ofFinite (↥(q2 (q29.run i)) → Fin (q4 (q29.run i)) → (↥(q2
              (q29.run i)) → Bool) × Bool))) x58) q40 q69 :); have q318 := (fun (q71 : Reidx q29.stage) (q72 : ∀ (i : ShelfModel.Sample), @Exists (↥(q2 (q29.run (q71.run i))) → Fin (q4 (q29.run (q71.run i))) → (↥(q2 (q29.run
              (q71.run i))) → Bool) × Bool) (fun (x60 : ↥(q2 (q29.run (q71.run i))) → Fin (q4 (q29.run (q71.run i))) → (↥(q2 (q29.run (q71.run i))) → Bool) × Bool) => @Membership.mem (↥(q2 (q29.run (q71.run i))) → Fin (q4 (q29.run
              (q71.run i))) → (↥(q2 (q29.run (q71.run i))) → Bool) × Bool) (Finset (↥(q2 (q29.run (q71.run i))) → Fin (q4 (q29.run (q71.run i))) → (↥(q2 (q29.run (q71.run i))) → Bool) × Bool)) _ (@Finset.univ (↥(q2 (q29.run
              (q71.run i))) → Fin (q4 (q29.run (q71.run i))) → (↥(q2 (q29.run (q71.run i))) → Bool) × Bool) (Fintype.ofFinite (↥(q2 (q29.run (q71.run i))) → Fin (q4 (q29.run (q71.run i))) → (↥(q2 (q29.run
              (q71.run i))) → Bool) × Bool))) x60)) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Keys _ (fun i => ↥(q2 (q29.run (q71.run i)))) (@Transfer.Prog.models_empty q71.stage)
              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q71.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q29) q71))) :); have q74 := (Transfer.Prog.tr_readProp _
              (fun ρ => Finite ρ.2) _ _ q73 :); have q316 := (fun (q75 : Reidx q71.stage) (q76 : ∀ (i : ShelfModel.Sample), Finite ↥(q2 (q29.run (q71.run (q75.run i))))) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Window)
              (fixed Window) _ payload _ (fun i => q2 (q29.run (q71.run (q75.run i)))) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q29) q71) q75) :); have q79 := (@Transfer.Prog.rep_readType q75.stage
              ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 (q29.run (q71.run (q75.run i)))⟩) q78 :); have q93 := (fun
              (q80 : Obj.El Keys) (q81 : Reidx q75.stage) (q82 : (i : ShelfModel.Sample) → ↥(q2 (q29.run (q71.run (q75.run (q81.run i)))))) (q83 : Rep q81.stage q80 q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q9 _ Keys _ (fun i => ↥(q2 (q29.run (q71.run (q75.run (q81.run i)))))) (@Transfer.Prog.models_empty q81.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
              (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q29) q71) q75) q81))) :); have q86 := (fun (q85 : ShelfModel.Sample) => q76 (q81.run q85) :);
              have q88 := (@Transfer.Prog.models_assumeProof q81.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q87 instHFiniteKeys (fun i => ⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q81.run i)))))⟩) q86 q84 :);
              have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ instHFiniteKeys) _ q88 :); have q90 := (@Transfer.Prog.models_push q81.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Keys) q87
              (HFinset.univ Keys) (fun i => ⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q81.run i)))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q81.run i)))))) (Fintype.ofFinite ↥(q2 (q29.run
              (q71.run (q75.run (q81.run i))))))) q84 q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Keys _ q80 _ q82 q90 q83 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q91 :) :);
              have q94 := (@Transfer.tr_ex q75.stage Keys (fun i => ↥(q2 (q29.run (q71.run (q75.run i))))) (fun i => i ∈ HFinset.univ Keys) (fun (i : ShelfModel.Sample) => fun (x70 : ↥(q2 (q29.run (q71.run (q75.run i))))) => @Membership.mem
              (↥(q2 (q29.run (q71.run (q75.run i))))) (Finset ↥(q2 (q29.run (q71.run (q75.run i))))) _ (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run i))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run i)))))) x70) q79 q93 :);
              have q314 := (fun (q95 : Reidx q75.stage) (q96 : ∀ (i : ShelfModel.Sample), @Exists (↥(q2 (q29.run (q71.run (q75.run (q95.run i)))))) (fun (x72 : ↥(q2 (q29.run (q71.run (q75.run (q95.run i)))))) => @Membership.mem (↥(q2
              (q29.run (q71.run (q75.run (q95.run i)))))) (Finset ↥(q2 (q29.run (q71.run (q75.run (q95.run i)))))) _ (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run i)))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run
              (q95.run i))))))) x72)) => have q97 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q29) q71) q75) q95 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q4 (q29.run (q71.run (q75.run
              (q95.run i))))) (@Transfer.Prog.models_empty q95.stage) q97 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q13 _ (fun i => Fin (q4
              (q29.run (q71.run (q75.run (q95.run i)))))) (@Transfer.Prog.models_empty q95.stage) q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Keys _ (fun i => ↥(q2 (q29.run (q71.run (q75.run (q95.run i))))))
              (@Transfer.Prog.models_empty q95.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
              (Rep.reidx q3 q29) q71) q75) q95))) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bit _ (fun i => Bool) q101 (@Transfer.tr_std q95.stage Type Bool) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ =>
              ρ.1.2 → ρ.2) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q17 _ (fun i => ↥(q2 (q29.run (q71.run (q75.run (q95.run i))))) → Bool) (@Transfer.Prog.models_empty q95.stage) q103 :);
              have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bit _ (fun i => Bool) q104 (@Transfer.tr_std q95.stage Type Bool) :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q105 :);
              have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q21 _ (fun i => (↥(q2 (q29.run (q71.run (q75.run (q95.run i))))) → Bool) × Bool) q100 q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ =>
              ρ.1.2 → ρ.2) _ _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Path _ (fun i => Fin (q4 (q29.run (q71.run (q75.run (q95.run i))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run i))))) → Bool) × Bool)
              (@Transfer.Prog.models_empty q95.stage) q108 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q110 _ (fun i => ℝ) q109 (@Transfer.tr_std q95.stage Type ℝ) :); have q112 := (Transfer.Prog.rep_readType _
              (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :); have q313 := (fun (q113 : Reidx q95.stage) (q114 : (i : ShelfModel.Sample) → (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run i)))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run i)))))) → Bool) × Bool) → ℝ) (q115 : Rep q113.stage (g k) q114) => have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q13 _ (fun i => Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run i)))))))
              (@Transfer.Prog.models_empty q113.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q113.stage) (@Rep.reidx _ _ _ _ _ q97 q113))) :);
              have q119 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q29.run (q71.run (q75.run (q95.run (q113.run i)))))) (@Transfer.Prog.models_empty q113.stage) (@Rep.reidx _ _ _ _ _
              (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q29) q71) q75) q95) q113) :); have q120 := (@Transfer.Prog.rep_readType q113.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
              Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 (q29.run (q71.run (q75.run (q95.run (q113.run i)))))⟩) q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Keys _ (fun i => ↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run i))))))) (@Transfer.Prog.models_empty q113.stage) q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bit _ (fun i => Bool) q121
              (@Transfer.tr_std q113.stage Type Bool) :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q17 _ (fun i => ↥(q2 (q29.run (q71.run
              (q75.run (q95.run (q113.run i)))))) → Bool) (@Transfer.Prog.models_empty q113.stage) q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bit _ (fun i => Bool) q124
              (@Transfer.tr_std q113.stage Type Bool) :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q21 _ (fun i => (↥(q2 (q29.run (q71.run
              (q75.run (q95.run (q113.run i)))))) → Bool) × Bool) q118 q126 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Path _ (fun i =>
              Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run i)))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run i)))))) → Bool) × Bool) (@Transfer.Prog.models_empty q113.stage) q128 :);
              have q130 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q129 :); have q311 := (fun (q131 : Reidx q113.stage) (q132 : ∀ (i : ShelfModel.Sample), Finite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run i))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) → Bool) × Bool)) => have q134 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q4 (q29.run (q71.run (q75.run
              (q95.run (q113.run (q131.run i))))))) (@Transfer.Prog.models_empty q131.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q97 q113) q131) :); have q135 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q134 :);
              have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q13 _ (fun i => Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i)))))))) (@Transfer.Prog.models_empty q131.stage) q135 :);
              have q137 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) (@Transfer.Prog.models_empty q131.stage)
              (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q29) q71) q75) q95) q113) q131) :); have q138 := (@Transfer.Prog.rep_readType q131.stage ((_ : PUnit.{1}) × Window)
              (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))⟩) q137 :);
              have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Keys _ (fun i => ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i)))))))) (@Transfer.Prog.models_empty q131.stage) q138 :);
              have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bit _ (fun i => Bool) q139 (@Transfer.tr_std q131.stage Type Bool) :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q140 :);
              have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q17 _ (fun i => ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) → Bool) (@Transfer.Prog.models_empty q131.stage) q141 :);
              have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bit _ (fun i => Bool) q142 (@Transfer.tr_std q131.stage Type Bool) :); have q144 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q143 :);
              have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q21 _ (fun i => (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) → Bool) × Bool) q136 q144 :); have q146 := (Transfer.Prog.rep_readType _
              (fun ρ => ρ.1.2 → ρ.2) _ _ q145 :); have q175 := (fun (q147 : Obj.El Path) (q148 : Reidx q131.stage) (q149 : (i : ShelfModel.Sample) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) → (↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) → Bool) × Bool) (q150 : Rep q148.stage q147 q149) => have q151 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q4 (q29.run
              (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) (@Transfer.Prog.models_empty q148.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q97 q113) q131) q148) :);
              have q152 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q13 _ (fun i => Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q148.run i))))))))) (@Transfer.Prog.models_empty q148.stage) q152 :); have q154 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
              (Rep.reidx q3 q29) q71) q75) q95) q113) q131) q148 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q148.run i)))))))) (@Transfer.Prog.models_empty q148.stage) q154 :); have q156 := (@Transfer.Prog.rep_readType q148.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window)
              (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))⟩) q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Keys _
              (fun i => ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i))))))))) (@Transfer.Prog.models_empty q148.stage) q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bit _ (fun i =>
              Bool) q157 (@Transfer.tr_std q148.stage Type Bool) :); have q159 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q17 _ (fun i => ↥(q2 (q29.run
              (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) → Bool) (@Transfer.Prog.models_empty q148.stage) q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bit _ (fun i => Bool) q160
              (@Transfer.tr_std q148.stage Type Bool) :); have q162 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q21 _ (fun i => (↥(q2 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) → Bool) × Bool) q153 q162 :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q9 _ Path _ (fun i => Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) → Bool) × Bool)
              (@Transfer.Prog.models_empty q148.stage) q164 :); have q168 := (fun (q167 : ShelfModel.Sample) => q132 (q148.run q167) :); have q170 := (@Transfer.Prog.models_assumeProof q148.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
              Finite ρ.2) _ q169 (@instHFiniteArr _ _ (instHFiniteHFin lanes) q7) (fun i => ⟨PUnit.unit, Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q148.run i)))))))) → Bool) × Bool⟩) q168 q165 :); have q172 := (@Transfer.Prog.models_push q148.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Path) q169 (HFinset.univ Path) (fun i =>
              ⟨PUnit.unit, Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) → Bool) × Bool⟩) (fun
              (i : ShelfModel.Sample) => @Finset.univ (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) → Bool) × Bool)
              (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q148.run i)))))))) → Bool) × Bool))) q165
              (Transfer.Prog.rep_read _ _ _ _ _ q166 _ q170) :); have q173 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Path _ q147 _ q149 q172 q150 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q173 :) :);
              have q176 := (@Transfer.tr_ex q131.stage Path (fun i => Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) → Bool) × Bool)
              (fun i => i ∈ HFinset.univ Path) (fun (i : ShelfModel.Sample) => fun (x127 : Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run i))))))) → Bool) × Bool) => @Membership.mem (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) → Bool) × Bool) (Finset
              (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) → Bool) × Bool)) _ (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run i))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) → (↥(q2 (q29.run
              (q71.run (q75.run (q95.run (q113.run (q131.run i))))))) → Bool) × Bool))) x127) q146 q175 :); have q309 := (fun (q177 : Reidx q131.stage) (q178 : ∀ (i : ShelfModel.Sample), @Exists (Fin (q4 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (fun (x129 : Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) => @Membership.mem (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Finset (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool)) _ (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool))) x129)) => let q179 := (q177.stage :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q110 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q179)
              (@Transfer.tr_std q179 ℝ 0) :); have q184 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q29) q71) q75) q95) q113) q131) q177 :);
              have q185 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) (@Transfer.Prog.models_empty q179) q184 :);
              have q186 := (@Transfer.Prog.rep_readType q179 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))⟩) q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Keys _ (fun i => ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i))))))))) (@Transfer.Prog.models_empty q179) q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) (@Transfer.Prog.models_empty q179) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q97 q113) q131) q177) :); have q189 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q188 :);
              have q190 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q13 _ (fun i => Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))) (@Transfer.Prog.models_empty q179) q189 :);
              have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q17 _ (fun i => ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) (@Transfer.Prog.models_empty q179)
              (@Transfer.Prog.rep_readType q179 _ _ _ _ (@Transfer.Prog.models_push q179 _ _ q9 q87 _ _ _ q187 (@Transfer.tr_std q179 Type Bool))) :); have q192 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bit _ (fun i => Bool) q191
              (@Transfer.tr_std q179 Type Bool) :); have q193 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q21 _ (fun i => (↥(q2 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) q190 q193 :); have q195 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q194 :); have q196 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q9 _ Path _ (fun i => Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) q187 q195 :);
              have q197 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q26 _ (fun i => ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool)
              (@Transfer.Prog.models_empty q179) q197 :); have q202 := (fun (q200 : ShelfModel.Sample) => q72 (q75.run (q95.run (q113.run (q131.run (q177.run q200))))) :); have q205 := (fun (q203 : ShelfModel.Sample) => q30 (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run q203)))))) :); have q206 := (@Transfer.Prog.models_assumeProof q179 ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q61 q8 (fun i => ⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run
              (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool⟩) q205 q198 :); have q207 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q8) _ q206 :); have q208 := (@Transfer.Prog.models_push q179 ((_ : PUnit.{1}) × Type) (fun ρ =>
              Finset ρ.2) q64 q61 q65 (fun i => ⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin
              (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (↥(q2 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool))) q198 q207 :); have q209 := (@Transfer.Prog.models_assumeProof q179 ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ q65) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q64 q61 q65) (@HDist.unif._proof_1 _ q8 instNonemptyElSamples) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run
              (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool⟩) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool)))) q202 q208 :); have q210 := (@Transfer.Prog.models_push q179
              ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist q26) q61 q181 (fun i => ⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool)
              (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
              ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool⟩) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite
              (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run (q177.run i)))))))) → Bool) × Bool)))) (q72 (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))) q198 (Transfer.Prog.rep_read _ _ _ _ _ q199 _ q209) :); have q211 := (Transfer.Prog.rep_read _ _ _ _ _
              (@HDist.measure._proof_1 q26 q181) _ q210 :); have q212 := (@Transfer.Prog.models_push q179 ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q26) q61 (HDist.measure q181) (fun i => ⟨PUnit.unit, ↥(q2 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (@FProb.uniform (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (@Finset.univ (↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
              ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool⟩) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite
              (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run (q177.run i)))))))) → Bool) × Bool)))) (q72 (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))))) q198 q211 :); have q298 := (fun (q213 : Obj.El q26) (q214 : Reidx q179) (q215 : (i : ShelfModel.Sample) → ↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run
              (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (q216 : Rep q214.stage q213 q215) => let q217 := (mean (afterSample (g k) q213) :); have q218 := (@instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2
              (q217 - mean (g k)) :); have q219 := (@instSubHy._proof_1 ℝ Real.instSub q217 (mean (g k)) :); have q220 := (@HMeasure.eval._proof_1 Keys (HDist.measure (HDist.unif Keys)) (afterSample (g k) q213) :);
              have q221 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Keys _ (fun i => ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (@Transfer.Prog.models_empty q214.stage)
              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q214.stage) (@Rep.reidx q179 _ _ _ _ q184 q214))) :); have q224 := (fun (q222 : ShelfModel.Sample) =>
              q96 (q113.run (q131.run (q177.run (q214.run q222)))) :); have q227 := (fun (q225 : ShelfModel.Sample) => q76 (q95.run (q113.run (q131.run (q177.run (q214.run q225))))) :);
              have q228 := (@Transfer.Prog.models_assumeProof q214.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q87 instHFiniteKeys (fun i => ⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i)))))))))⟩) q227 q221 :); have q229 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ instHFiniteKeys) _ q228 :); have q230 := (@Transfer.Prog.models_push q214.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
              Finset ρ.2) (HFinset Keys) q87 (HFinset.univ Keys) (fun i => ⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))))) q221 q229 :);
              have q231 := (@Transfer.Prog.models_assumeProof q214.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ Keys) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
              (HFinset Keys) q87 (HFinset.univ Keys)) q77 (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i)))))))))⟩) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i)))))))))))) q224 q230 :); have q232 := (Transfer.Prog.rep_read _ _ _ _ _ (HDist.uniform._proof_2 _ q77) _ q231 :); have q233 := (@Transfer.Prog.models_push q214.stage ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2)
              (HDist Keys) q87 (HDist.unif Keys) (fun i => ⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (↥(q2 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ =>
              Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))⟩) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i)))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))))) (q96 (q113.run (q131.run (q177.run (q214.run i)))))))) q221 q232 :);
              have q234 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 Keys (HDist.unif Keys)) _ q233 :); have q235 := (@Transfer.Prog.models_push q214.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2)
              (HMeasure Keys) q87 (HDist.measure (HDist.unif Keys)) (fun i => ⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (@FProb.uniform (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (@Finset.univ (↥(q2 (q29.run
              (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))))) (@HDist.uniform._proof_1
              (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i)))))))))⟩) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i)))))))))))) (q96 (q113.run (q131.run (q177.run (q214.run i))))))))) q221 q234 :); have q266 := (fun (q236 : ShelfModel.Stage) => have q264 := (fun (q237 : ShelfModel.Sample → Type) (q238 : Rep q236 Path q237) =>
              have q239 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Path _ q237 (@Transfer.Prog.models_empty q236) q238 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q110 _ (fun i => ℝ) q239
              (@Transfer.tr_std q236 Type ℝ) :); have q241 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q240 :); have q263 := (fun (q242 : Reidx q236) (q243 : (i : ShelfModel.Sample) → q237 (q242.run i) → ℝ)
              (q244 : Rep q242.stage (g k) q243) => have q261 := (fun (q245 : ShelfModel.Sample → Type) (q246 : Rep q242.stage Keys q245) => have q247 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Keys _ q245
              (@Transfer.Prog.models_empty q242.stage) q246 :); have q248 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Path _ (fun i => q237 (q242.run i)) q247 (Rep.reidx q238 q242) :); have q249 := (Transfer.Prog.rep_readType _
              (fun ρ => ρ.1.2 → ρ.2) _ _ q248 :); have q260 := (fun (q250 : Reidx q242.stage) (q251 : (i : ShelfModel.Sample) → q245 (q250.run i) → q237 (q242.run (q250.run i))) (q252 : Rep q250.stage q213 q251) =>
              have q253 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Keys _ (fun i => q245 (q250.run i)) (@Transfer.Prog.models_empty q250.stage) (Rep.reidx q246 q250) :); have q254 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q9 _ Path _ (fun i => q237 (q242.run (q250.run i))) q253 (Rep.reidx (Rep.reidx q238 q242) q250) :); have q255 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q116 _ (g k) _ (fun i => q243 (q250.run i)) q254
              (Rep.reidx q244 q250) :); have q256 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q26 _ q213 _ q251 q255 q252 :); have q257 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q110 _ (fun i => ℝ) q253
              (@Transfer.tr_std q250.stage Type ℝ) :); have q258 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q257 :); have q259 := (@Transfer.Prog.fits q250.stage
              ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℝ)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ℝ) (fun ρ => ρ.1.2 ∘ ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℝ)) (fun ρ =>
              ρ.1.1.2 → ρ.1.2) q26 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ℝ) q116 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q9 q87 Path) (g k)) q213) (Arr Keys q110) (fun i =>
              ⟨⟨⟨⟨PUnit.unit, q245 (q250.run i)⟩, q237 (q242.run (q250.run i))⟩, q243 (q250.run i)⟩, q251 i⟩) q256 q258 :); (Transfer.doneBase q250.stage _ q259 :) :); (Transfer.discharge _ _ q26 _ _ q249 q260 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q242.stage (Type 1) Type) q261 :) :); (Transfer.discharge _ _ q116 _ _ q241 q263 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q236 (Type 1) Type) q264 :) :);
              have q267 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q97 q113) q131) q177) q214 :); have q268 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q4 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) (@Transfer.Prog.models_empty q214.stage) q267 :); have q269 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q268 :);
              have q270 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q13 _ (fun i => Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (@Transfer.Prog.models_empty q214.stage) q269 :);
              have q271 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q17 _ (fun i => ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) (@Transfer.Prog.models_empty q214.stage)
              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q9 q87 _ _ _ q221 (@Transfer.tr_std _ Type Bool))) :); have q272 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bit _ (fun i => Bool) q271
              (@Transfer.tr_std q214.stage Type Bool) :); have q273 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q272 :); have q274 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q21 _ (fun i => (↥(q2 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) q270 q273 :); have q275 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q274 :); have q276 := (Transfer.Prog.models_push _
              (fun ρ => Type) q9 _ Path _ (fun i => Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → Bool) × Bool) q221 q275 :); have q277 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q116 _ (g k) _ (fun i => q114 (q131.run (q177.run (q214.run i)))) q276 (@Rep.reidx q179 q116 _ _ _
              (@Rep.reidx _ q116 _ _ _ (@Rep.reidx _ q116 _ _ q114 q115 q131) q177) q214) :); have q278 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q26 _ q213 _ q215 q277 q216 :);
              have q279 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q266) _ q278 :); have q280 := (@Transfer.Prog.models_push q214.stage ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) (fun ρ => ρ.1.2 → ℝ) (Arr Keys q110)
              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure Keys) q87 (HDist.measure (HDist.unif Keys))) (afterSample (g k) q213) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ =>
              FMeasure ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))⟩) (@FProb.toFMeasure (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i)))))))))) (@FProb.uniform (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i)))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
              ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))⟩) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run
              (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))))) (q96 (q113.run (q131.run (q177.run
              (q214.run i)))))))))) (fun i => q114 (q131.run (q177.run (q214.run i))) ∘ q215 i) q235 q279 :); have q281 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q110 _ q217 _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (↥(q2 (q29.run
              (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (@FProb.toFMeasure (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (@FProb.uniform (↥(q2 (q29.run
              (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (Fintype.ofFinite ↥(q2 (q29.run
              (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type)
              (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))⟩) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i)))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))))) (q96 (q113.run (q131.run (q177.run (q214.run i))))))))) (q114 (q131.run (q177.run
              (q214.run i))) ∘ q215 i)) (@Transfer.Prog.models_empty q214.stage) (Transfer.Prog.rep_read _ _ _ _ _ q220 _ q280) :); have q284 := (fun (q283 : ShelfModel.Sample) => q178 (q214.run q283) :); have q286 := (fun
              (q285 : ShelfModel.Sample) => q132 (q177.run (q214.run q285)) :); have q287 := (@Transfer.Prog.models_assumeProof q214.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q169 q171 (fun i => ⟨PUnit.unit, Fin (q4 (q29.run
              (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool⟩) q286 (@Transfer.Prog.models_push _
              (PUnit.{1}) _ q9 _ _ _ _ (@Transfer.Prog.models_empty q214.stage) q275) :); have q288 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Path _ (fun i => Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (@Transfer.Prog.models_empty q214.stage) q275 :);
              have q289 := (@Transfer.Prog.models_push q214.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Path) q169 (HFinset.univ Path) (fun i => ⟨PUnit.unit, Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (Fin (q4 (q29.run (q71.run (q75.run
              (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run
              (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool))) q288
              (Transfer.Prog.rep_read _ _ _ _ _ q166 _ q287) :); have q290 := (@Transfer.Prog.models_assumeProof q214.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ Path) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Path) q169 (HFinset.univ Path)) q133 (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool)))) q284 q289 :);
              have q291 := (Transfer.Prog.rep_read _ _ _ _ _ (HDist.uniform._proof_2 _ q133) _ q290 :); have q292 := (@Transfer.Prog.models_push q214.stage ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist Path) q169 (HDist.unif Path)
              (fun i => ⟨PUnit.unit, Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ =>
              Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → Bool) × Bool)))) (q178 (q214.run i))))) q288 q291 :); have q293 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 Path (HDist.unif Path)) _ q292 :);
              have q294 := (@Transfer.Prog.models_push q214.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure Path) q169 (HDist.measure (HDist.unif Path)) (fun i => ⟨PUnit.unit, Fin (q4 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (Fin (q4
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (@FProb.uniform (Fin (q4
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (@Finset.univ (Fin (q4
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool))) (@HDist.uniform._proof_1
              (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool)))) (q178 (q214.run i)))))) q288 q293 :); have q295 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.2 → ℝ) q116 _ (g k) _ (fun i => q114 (q131.run (q177.run (q214.run i)))) q294 (@Rep.reidx q179 q116 _ _ _ (@Rep.reidx _ q116 _ _ _ (@Rep.reidx _ q116 _ _ q114 q115 q131) q177) q214) :);
              have q296 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q110 _ (mean (g k)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (@FProb.toFMeasure (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (@FProb.uniform (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
              ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool)))) (q178 (q214.run i)))))) (q114 (q131.run (q177.run (q214.run i))))) q281 (Transfer.Prog.rep_read _ _ _ _ _ q282 _ q295) :);
              have q297 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q110 _ (q217 - mean (g k)) _ (fun (i : ShelfModel.Sample) => @HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i)))))))))) (@FProb.toFMeasure (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (@FProb.uniform (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i)))))))))) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))⟩) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i)))))))))))) (q96 (q113.run (q131.run (q177.run (q214.run i))))))))) (q114 (q131.run (q177.run (q214.run i))) ∘ q215 i)) (@FMeasure.eval (Fin (q4 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (@FProb.toFMeasure (Fin (q4 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (@FProb.uniform (Fin (q4 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk
              ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run
              (q214.run i))))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run (q214.run i))))))))) → Bool) × Bool)))) (q178 (q214.run i)))))) (q114 (q131.run (q177.run (q214.run i))))))
              (@Transfer.Prog.models_empty q214.stage) (Transfer.Prog.rep_read _ _ _ _ _ q219 _ q296) :); (Transfer.Prog.rep_read _ _ _ _ _ q218 _ q297 :) :); have q299 := (opack_rep q26 _ (fun z => (mean (afterSample (g k) z) - mean
              (g k)) ^ 2) _ _ (fun (i : ShelfModel.Sample) => fun (z : ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) => @HPow.hPow ℝ ℕ ℝ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run i))))))))) (@FProb.toFMeasure (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))) (@FProb.uniform (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i))))))))) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))))
              (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run i))))))))⟩) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i))))))))))) (q96 (q113.run (q131.run (q177.run i)))))))) (q114 (q131.run (q177.run i)) ∘ z)) (@FMeasure.eval (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run
              (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (@FProb.toFMeasure (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run
              (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (@FProb.uniform (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run (q177.run i)))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run
              (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool)))) (q178 i))))) (q114 (q131.run (q177.run i))))) 2) q197 (@Transfer.tr_std q179 Type ℝ) q298 :);
              have q300 := (@Transfer.Prog.models_push q179 ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) (fun ρ => ρ.1.2 → ℝ) (Arr q26 q110) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q26) q61
              (HDist.measure q181)) (error (g k)) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool⟩) (@FProb.toFMeasure
              (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run (q177.run i)))))))) → Bool) × Bool) (@FProb.uniform (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (↥(q2 (q29.run (q71.run (q75.run
              (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool⟩) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool)))) (q72 (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))))))
              (fun (i : ShelfModel.Sample) => fun (z : ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run
              (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) => @HPow.hPow ℝ ℕ ℝ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))))
              (@FProb.toFMeasure (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))) (@FProb.uniform (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))) (@Finset.univ (↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk
              ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))⟩)
              (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))))) (q96 (q113.run (q131.run
              (q177.run i)))))))) (q114 (q131.run (q177.run i)) ∘ z)) (@FMeasure.eval (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool) (@FProb.toFMeasure (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool) (@FProb.uniform (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run
              (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool)))) (q178 i))))) (q114 (q131.run (q177.run i))))) 2) q212 q299 :);
              have q301 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q110 _ (mean (I := q26) (error (g k))) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (@FProb.toFMeasure
              (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run (q177.run i)))))))) → Bool) × Bool) (@FProb.uniform (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (↥(q2 (q29.run (q71.run (q75.run
              (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool⟩) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run
              (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool)))) (q72 (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))))
              (fun (z : ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run
              (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) => @HPow.hPow ℝ ℕ ℝ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))) (@FProb.toFMeasure (↥(q2
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))) (@FProb.uniform (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))) (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run
              (q95.run (q113.run (q131.run (q177.run i))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk
              ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))⟩)
              (@Finset.univ (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))) (Fintype.ofFinite ↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i))))))))))) (q96 (q113.run (q131.run
              (q177.run i)))))))) (q114 (q131.run (q177.run i)) ∘ z)) (@FMeasure.eval (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool) (@FProb.toFMeasure (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool) (@FProb.uniform (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool) (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run
              (q177.run i)))))))) → Bool) × Bool))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q4
              (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool⟩) (@Finset.univ (Fin (q4 (q29.run (q71.run (q75.run
              (q95.run (q113.run (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool) (Fintype.ofFinite (Fin (q4 (q29.run (q71.run (q75.run (q95.run (q113.run
              (q131.run (q177.run i)))))))) → (↥(q2 (q29.run (q71.run (q75.run (q95.run (q113.run (q131.run (q177.run i)))))))) → Bool) × Bool)))) (q178 i))))) (q114 (q131.run (q177.run i))))) 2)) q180
              (Transfer.Prog.rep_read _ _ _ _ _ q183 _ q300) :); have q302 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q301 :); have q307 := (fun (q303 : ShelfModel.Sample) => let q304 := (q113.run (q131.run
              (q177.run q303)) :); let q305 := (q75.run (q95.run q304) :); (q0 _ _ (q30 (q71.run q305)) (q72 q305) (q76 (q95.run q304)) (q96 q304) (q114 (q131.run (q177.run q303))) (q132 (q177.run q303)) (q178 q303) :) :);
              (Transfer.doneBase q179 _ (Transfer.finish _ _ q302 q307) :) :); (Transfer.dischargeProof _ _ _ (id q133) _ q176 q309 :) :); (Transfer.dischargeProof _ _ _ q117 _ (Transfer.tr_fact (IsHFinite Path) _ q130) q311 :) :);
              (Transfer.discharge _ _ q116 _ _ q112 q313 :) :); (Transfer.dischargeProof _ _ _ (id q77) _ q94 q314 :) :); (Transfer.dischargeProof _ _ _ (id instHFiniteKeys) _ (Transfer.tr_fact (IsHFinite Keys) _ q74) q316 :) :);
              (Transfer.dischargeProof _ _ _ q31 _ q70 q318 :) :); (Transfer.dischargeProof _ _ _ (id q8) _ (Transfer.tr_fact (IsHFinite q26) _ q28) q319 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q321 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q323 :)
            exact Transfer.doneClose _ _ q325); intro capture capture capture capture capture capture capture capture capture); simp only [FProb.eval_uniform]; positivity
      unfold n at *; (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      have q3 := @instHFiniteArr _ _ instHFiniteKeys (@instHFiniteFixedOfFinite _ Bool.instFinite)
                      have q4 := @instHFiniteProdObj _ _ q3 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                      have q5 := @instHFiniteArr _ _ instHFiniteKeys (@instHFiniteArr _ _ (instHFiniteHFin lanes) q4)
                      have q6 := @instHFiniteArr _ _ (instHFiniteHFin lanes) q4
                      have q7 := @lane_nonempty Keys lanes
                      let q8 := mean (I := Samples) (error (g k))
                      let q9 : (Hy ℝ) := hnatCast (hcard Keys)
                      let q10 := hsqrt q9
                      let q11 := q10⁻¹
                      have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q14 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q13 }
                      have q16 := fun (q12 : Tropic.Good q14 false false (Tropic.Step.one q14)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                      let q19 := Tropic.Step.two q14
                      let q20 := q10 ^ 2
                      have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                      let q22 := Tropic.Step.zero q14
                      let q23 : (Tropic.Basis q14) := { base := 39, env := Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => Tropic.Step.one q14) (Tropic.fork q14 1 (fun h => q9) fun h => q10)) (Tropic.fork q14 4
                                                          (Tropic.fork q14 3 (fun h => q11) fun h => q8) (Tropic.fork q14 5 (fun h => Tropic.Op.inv q14 q9) fun h => q20))) (Tropic.fork q14 9 (Tropic.fork q14 7 (fun h => Tropic.Op.sub q14
                        (max q9 0) q9) (Tropic.fork q14 8 (fun h => max q9 0) fun h => Tropic.Op.sub q14 q20 (max q9 0))) (Tropic.fork q14 11 (Tropic.fork q14 10 (fun h => 16 / q9) fun h => Tropic.Op.sub q14 q8 (16 / q9))
                        (Tropic.fork q14 12 (fun h => Tropic.Op.sub q14 (max q9 0) q22) fun h => q22))) }
                      have q24 := Tropic.spot_intro q14 q23 7 (Tropic.Op.sub q14 (max q9 0) q9) 39 rfl rfl
                      have q25 := Tropic.spot_intro q14 q23 8 (max q9 0) 39 rfl rfl
                      have q26 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro q14 q23 1 q9 39 rfl rfl) _ _ q25 (Tropic.Op.subRow q14 (max q9 0) q9)
                      have q27 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q14 q23 _ _ (@Tropic.spot_intro q14 q23 9 _ 39 rfl rfl) _ _ q25 q20 _ (@Tropic.spot_intro q14 q23 6 q20 39 rfl rfl) (@Tropic.Op.subRow q14 q20 _))
                      have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ q27
                      have q31 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q20 _) (@And.right _ _ (@trop_hsqrt q9)))
                      have q32 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q14 q23 9 _ 39 rfl rfl) q31
                      have q33 := Tropic.Lin.ofGood _ _ true q9 false _ _ q24 (Tropic.Op.maxX q14 q9 q22)
                      have q34 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 7)) q33 (Tropic.Pack.spot (Nat.pow 39 9)) q32
                      have q36 := fun (q18 : ¬Tropic.Cmp q14 q19 q9 q20) => have q29 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q23 6 q20 39 rfl rfl) q18 :); have q30 := (Tropic.Lin.plus _ _ _ _ _
                        (Tropic.Lin.ofZero _ _ true q9 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) q29 :);
                        (Tropic.Lin.finish q14 q23 true q9 true (Tropic.Pack.spot (Nat.pow 39 1)) (@Tropic.spot_intro q14 _ 1 q9 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7))
                           (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q34) 0 (@Tropic.checked q14 q23 _ 39 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q14 q22 q9) (@And.left _ _ inf)) :)
                      have q38 := Tropic.Step.inv_good q14 q9 (Tropic.Op.inv q14 q9) rfl true true
                      have q41 := fun (q37 : Tropic.Good q14 false false q9) => have q39 := (Iff.mpr (@Tropic.Step.inv_good q14 q9 _ rfl _ _) q37 :);
                        (@Iff.mp (0 < q9) (¬Tropic.Good q14 true true q9) (Tropic.Op.ltNot q14 q22 q9) (@And.left _ _ inf) (Iff.mp q38 (Tropic.Step.of_zero _ _ true q39)) :)
                      have q43 := fun (q17 : Tropic.Good q14 false false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q41 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q14 q10 q20 1 rfl) q17)
                      have q44 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q14 q23 2 q10 39 rfl rfl) _ _ (Tropic.spot_intro q14 q23 3 q11 39 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q11) q43
                      have q45 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q44) 2
                      have q50 := fun (q48 : Tropic.Good q14 false false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q41 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q14 q10 q20 1 rfl) (@Iff.mp _ _
                        (@Tropic.Step.inv_good q14 q10 q11 (@Eq.refl (Obj.El (fixed ℝ)) q11) _ _) q48))
                      have q54 := Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofInv q14 q23 q9 _ (Tropic.spot_intro q14 q23 1 q9 39 rfl rfl) _ _ (@Tropic.spot_intro q14 q23 5 _ 39 rfl rfl) rfl q41)
                      have q55 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q54) 2
                      have q56 := Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.ofUnit q14 q23 q19 _ (@Tropic.Mag.negUnit q14 q23 _ (@Tropic.Mag.ofPow q14 q23 q10 _ (Tropic.spot_intro q14 q23 2 q10 39 rfl rfl) q20 _
                        (Tropic.spot_intro q14 q23 6 q20 39 rfl rfl) 2 rfl q43)))
                      have q58 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q14 q23 _ _ (@Tropic.spot_intro q14 q23 10 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q14 q23 5 _ 39 rfl rfl) 1 16 (@Tropic.Op.scaleMul q14 _ _ _ 1 16
                        (@Tropic.Op.divRow q14 _ q9) (@Tropic.Op.castRow q14 16)))
                      have q59 := Tropic.Lin.rzPlus _ _ _ q58 _ (@Tropic.Lin.radd q14 q23 _ _ (@Tropic.spot_intro q14 q23 11 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q14 q23 10 _ 39 rfl rfl) q8 _ (Tropic.spot_intro q14 q23 4 q8 39 rfl rfl)
                        (@Tropic.Op.subRow q14 q8 _))
                      have q62 := Tropic.spot_intro q14 q23 11 (Tropic.Op.sub q14 q8 (16 / q9)) 39 rfl rfl
                      have q63 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 q8 (16 / q9))) (Tropic.Op.leSub q14 q8 (16 / q9)) hi
                      have q74 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzPlus q14 q23 _ q26 _ (@Tropic.Lin.radd q14 q23 _ _ (@Tropic.spot_intro q14 q23 9 _ 39 rfl rfl) _ _ q25 q20 _ (Tropic.spot_intro q14 q23 6 q20 39 rfl rfl)
                        (@Tropic.Op.subRow q14 q20 _)))
                      have q79 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q14 q23 _ (Tropic.Lin.rzNeg _ _ _ q26) _ (@Tropic.Lin.radd q14 q23 _ _ (@Tropic.spot_intro q14 q23 12 _ 39 rfl rfl) q22 _
                        (@Tropic.spot_intro q14 q23 13 q22 39 rfl rfl) _ _ q25 (@Tropic.Op.subRow q14 _ q22)))
                      have q80 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q22)
                      have q81 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q14 q23 13 q22 39 rfl rfl) q80
                      have q82 := Tropic.Lin.plus _ _ _ _ _ q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) q81
                      have q86 := fun (q78 : ¬Tropic.Cmp q14 q19 q9 (Tropic.Op.sub q14 (max q9 0) q22)) => have q83 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q14 q23 12 _ 39 rfl rfl) q78 :);
                        have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 7)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))) q83 :);
                        (Tropic.Lin.finish q14 q23 true q9 true (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.spot_intro q14 q23 1 q9 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12))
                           (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q84) 0 (@Tropic.checked q14 q23 _ 39 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q14 q22 q9) (@And.left _ _ inf)) :)
                      have q88 := fun (q77 : ¬Tropic.Good q14 false false (Tropic.Op.sub q14 (max q9 0) q9)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q41 (Tropic.Op.maxComp q14 q9 q22 q77)
                      have q89 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q88)
                      have q90 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q20 _) (@And.right _ _ (@trop_hsqrt q9)))
                      have q91 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q14 q23 9 _ 39 rfl rfl) q90
                      have q92 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q24 q89) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) q91
                      have q96 := fun (q93 : Tropic.Good q14 true true q20) => have q94 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q14 q10 q20 1 rfl) q93 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q41 q94 :)
                      have q98 := fun (q73 : ¬Tropic.Cmp q14 q19 q20 q9) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q23 1 q9 39 rfl rfl) q73 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ q74 (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 39 1))) q75 :); (Tropic.Lin.finish q14 q23 true q20 true (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.spot_intro q14 q23 6 q20 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 39 9))))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q92) 0 (@Tropic.checked q14 q23 _ 39 rfl rfl) q96 :)
                      have q99 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q41
                      have q100 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q23 6 q20 39 rfl rfl) _ _ (Tropic.spot_intro q14 q23 1 q9 39 rfl rfl) (Classical.byContradiction q98) q99 (Tropic.Mag.rootMark q14 q19)
                      have q103 := Tropic.spot_intro q14 q23 0 (Tropic.Step.one q14) 39 rfl rfl
                      have q104 := @Iff.mp _ (¬Tropic.Cmp q14 q19 q9 (Tropic.Step.one q14)) (@Iff.refl _) (@And.right _ _ inf)
                      have q105 := Tropic.checked q14 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 39 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 3))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.spot
                        (Nat.pow 39 5)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))))) (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 39 6)))))))) 39 rfl rfl
                      have q107 := fun (q1 : ¬Much 2 q8 q11) => have q47 := (fun (q46 : ¬Tropic.Cmp q14 q19 q11 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _
                        (Tropic.spot_intro q14 q23 3 q11 39 rfl rfl) _ _ (Tropic.spot_intro q14 q23 4 q8 39 rfl rfl) (Classical.byContradiction q47) q50 (Tropic.Mag.rootMark q14 q19) :); have q52 := (Tropic.Mag.plus _ _ _ _ q45 _
                        (Tropic.Mag.times _ _ _ _ q51 2) :); have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ (@Tropic.spot_intro q14 _ 0 _ 39 rfl rfl))) _ q52 :); have q68 := (fun
                        (q66 : Tropic.Good q14 true true q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q50 (Tropic.Step.sign_zero q14 q8 lo q66) :); have q70 := (fun (q57 : ¬Tropic.Cmp q14 q19 q8
                        (Tropic.Op.inv q14 q9)) => have q60 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q14 q23 5 _ 39 rfl rfl) q57 :); have q61 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 39 5))) q60 16 :); have q64 := (Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q62 q63) :); have q65 := (Tropic.Lin.plus _ _ _ _ _
                        (Tropic.Lin.ofZero _ _ true q8 _ q59) _ q64 :); (Tropic.Lin.finish q14 q23 true q8 true (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.spot_intro q14 q23 4 q8 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 5)) 16)))) (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 39 5))) 16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))))) q65 0 (@Tropic.checked q14 q23 _ 39 rfl rfl) q68 :) :); have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q50 :);
                        have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q23 4 q8 39 rfl rfl) _ _ (@Tropic.spot_intro q14 q23 5 _ 39 rfl rfl) (Classical.byContradiction q70) q71 (Tropic.Mag.rootMark q14 q19) :);
                        have q101 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q72 2) _ q100 :); have q102 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q56 _ q101) :);
                        have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ q103 _ _ (Tropic.spot_intro q14 q23 1 q9 39 rfl rfl) q104 q16 _ q102 q105 :); (Tropic.Mag.finish _ _ q106 :)
                      exact Classical.byContradiction q107))
  refine ⟨z, fun k => ?_⟩
  have c := mean_approx (close k)
  have d := mean_approx (f := fun i => f k (z i)) (g := afterSample (g k) z)
    (fun i => by
      have : afterSample (g k) z i = g k (z i) := by (suffices q0 : ∀ (capture : Window) (capture_1 : ℕ) (capture_2 : (Fin capture_1 → (↥capture → Bool) × Bool) → ℝ) (z : ↥capture → Fin capture_1 → (↥capture → Bool) × Bool)
                                                        (i : ↥capture), (capture_2 ∘ z) i = capture_2 (z i) from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         let q6 := GermKit.U.standard Type
                                                         let q18 := ProdObj (Packet Keys) Bit
                                                         let q27 := Arr Path (fixed ℝ)
                                                         have q45 := @ieval._proof_1 Keys (fixed ℝ) (afterSample (g k) z) i
                                                         have q79 := fun (q48 : ShelfModel.Stage) => have q77 := (fun (q49 : ShelfModel.Sample → Type) (q50 : Rep q48 Path q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q6 _ Path _ q49 (@Transfer.Prog.models_empty q48) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℝ) _ (fun i => ℝ) q51
                                                           (@Transfer.tr_std q48 Type ℝ) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q76 := (fun (q54 : Reidx q48)
                                                           (q55 : (i : ShelfModel.Sample) → q49 (q54.run i) → ℝ) (q56 : Rep q54.stage (g k) q55) => have q74 := (fun (q57 : ShelfModel.Sample → Type) (q58 : Rep q54.stage Keys q57) =>
                                                           have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Keys _ q57 (@Transfer.Prog.models_empty q54.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q6 _ Path _ (fun i => q49 (q54.run i)) q59 (Rep.reidx q50 q54) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q72 := (fun
                                                           (q62 : Reidx q54.stage) (q63 : (i : ShelfModel.Sample) → q57 (q62.run i) → q49 (q54.run (q62.run i))) (q64 : Rep q62.stage z q63) => have q65 := (Transfer.Prog.models_push _
                                                           (fun ρ => Type) q6 _ Keys _ (fun i => q57 (q62.run i)) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx q58 q62) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q6 _ Path _ (fun i => q49 (q54.run (q62.run i))) q65 (Rep.reidx (Rep.reidx q50 q54) q62) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q27 _ (g k) _
                                                           (fun i => q55 (q62.run i)) q66 (Rep.reidx q56 q62) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr Keys Path) _ z _ q63 q67 q64 :);
                                                           have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℝ) _ (fun i => ℝ) q65 (@Transfer.tr_std q62.stage Type ℝ) :); have q70 := (Transfer.Prog.rep_readType _
                                                           (fun ρ => ρ.1.2 → ρ.2) _ _ q69 :); have q71 := (@Transfer.Prog.fits q62.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℝ)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ =>
                                                           ρ.1.1.1.2 → ℝ) (fun ρ => ρ.1.2 ∘ ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr Keys Path) (Transfer.Prog.push
                                                           ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ℝ) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                           Type) q6 Transfer.Prog.empty Keys) Path) (g k)) z) (Arr Keys (fixed ℝ)) (fun i => ⟨⟨⟨⟨PUnit.unit, q57 (q62.run i)⟩, q49 (q54.run (q62.run i))⟩, q55 (q62.run i)⟩, q63 i⟩) q68 q70 :);
                                                           (Transfer.doneBase q62.stage _ q71 :) :); (Transfer.discharge _ _ (Arr Keys Path) _ _ q61 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54.stage
                                                           (Type 1) Type) q74 :) :); (Transfer.discharge _ _ q27 _ _ q53 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 1) Type) q77 :)
                                                         have q115 := fun (q1 : ShelfModel.Stage) => have q113 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Window)
                                                           (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2)
                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 i⟩) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q6 _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q12
                                                           (@Transfer.tr_std q1 Type Bool) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
                                                           (Packet Keys) _ (fun i => ↥(q2 i) → Bool) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q15
                                                           (@Transfer.tr_std q1 Type Bool) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q111 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1
                                                           (SlackN 690000000) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                           have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin lanes) _ (fun i => Fin (q4 i))
                                                           (@Transfer.Prog.models_empty q1) q8 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q18 _ (fun i => (↥(q2 i) → Bool) × Bool) q9 q17 :);
                                                           have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Path _ (fun i => Fin
                                                           (q4 i) → (↥(q2 i) → Bool) × Bool) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℝ) _ (fun i => ℝ) q21
                                                           (@Transfer.tr_std q1 Type ℝ) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q110 := (fun (q24 : Reidx q1)
                                                           (q25 : (i : ShelfModel.Sample) → (Fin (q4 (q24.run i)) → (↥(q2 (q24.run i)) → Bool) × Bool) → ℝ) (q26 : Rep q24.stage (g k) q25) => have q28 := (Transfer.Prog.models_push _
                                                           (fun ρ => Type) q6 _ Keys _ (fun i => ↥(q2 (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                           (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx q1 _ _ _ q2 q3 q24))) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin lanes) _
                                                           (fun i => Fin (q4 (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                           (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx q1 _ _ _ q4 q5 q24))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Packet Keys) _ (fun i => ↥(q2
                                                           (q24.run i)) → Bool) (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q28
                                                           (@Transfer.tr_std _ Type Bool))) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q30 (@Transfer.tr_std q24.stage Type Bool) :);
                                                           have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q18 _ (fun i => (↥(q2
                                                           (q24.run i)) → Bool) × Bool) q29 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
                                                           (Lane Keys lanes) _ (fun i => Fin (q4 (q24.run i)) → (↥(q2 (q24.run i)) → Bool) × Bool) q28 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :);
                                                           have q109 := (fun (q37 : Reidx q24.stage) (q38 : (i : ShelfModel.Sample) → ↥(q2 (q24.run (q37.run i))) → Fin (q4 (q24.run (q37.run i))) → (↥(q2 (q24.run
                                                           (q37.run i))) → Bool) × Bool) (q39 : Rep q37.stage z q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q24.run
                                                           (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q3 q24) q37) :); have q41 := (@Transfer.Prog.rep_readType q37.stage ((_ : PUnit.{1}) × Window) (fun ρ =>
                                                           ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 (q24.run (q37.run i))⟩) q40 :); have q108 := (fun
                                                           (q42 : Reidx q37.stage) (q43 : (i : ShelfModel.Sample) → ↥(q2 (q24.run (q37.run (q42.run i))))) (q44 : Rep q42.stage i q43) => have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q6 _ Keys _ (fun i => ↥(q2 (q24.run (q37.run (q42.run i))))) (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                           (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q24) q37) q42))) :); have q47 := (Transfer.Prog.models_push _
                                                           (fun ρ => Type) q6 _ (fixed ℝ) _ (fun i => ℝ) q46 (@Transfer.tr_std q42.stage Type ℝ) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q4
                                                           (q24.run (q37.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q24) q37) q42) :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                           Fin ρ.2) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin lanes) _ (fun i => Fin (q4 (q24.run (q37.run (q42.run i)))))
                                                           (@Transfer.Prog.models_empty q42.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Packet Keys) _ (fun i => ↥(q2 (q24.run (q37.run (q42.run i)))) → Bool)
                                                           (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q46 (@Transfer.tr_std _ Type Bool))) :);
                                                           have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q83 (@Transfer.tr_std q42.stage Type Bool) :); have q85 := (Transfer.Prog.rep_readType _
                                                           (fun ρ => ρ.1.2 × ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q18 _ (fun i => (↥(q2 (q24.run (q37.run (q42.run i)))) → Bool) × Bool) q82 q85 :);
                                                           have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Path _ (fun i => Fin (q4 (q24.run (q37.run
                                                           (q42.run i)))) → (↥(q2 (q24.run (q37.run (q42.run i)))) → Bool) × Bool) q46 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q27 _ (g k) _ (fun i => q25 (q37.run
                                                           (q42.run i))) q88 (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ q25 q26 q37) q42) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr Keys Path) _ z _
                                                           (fun i => q38 (q42.run i)) q89 (@Rep.reidx _ _ _ z q38 q39 q42) :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _ q90 :);
                                                           have q92 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Keys (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                           (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Keys) (fixed ℝ)) (afterSample (g k) z) (fun i => ⟨⟨PUnit.unit, ↥(q2 (q24.run (q37.run
                                                           (q42.run i))))⟩, ℝ⟩) (fun i => q25 (q37.run (q42.run i)) ∘ q38 (q42.run i)) q47 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Keys _ i _ q43 q92 q44 :);
                                                           have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Lane Keys lanes) _ (fun i => Fin (q4 (q24.run (q37.run (q42.run i)))) → (↥(q2 (q24.run (q37.run
                                                           (q42.run i)))) → Bool) × Bool) q46 q87 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Keys (Lane Keys lanes)) _ z _ (fun i => q38 (q42.run i)) q94
                                                           (Rep.reidx q39 q42) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Keys _ i _ q43 q95 q44 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Keys
                                                           (Lane Keys lanes) z i) _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Path _ (fun i => Fin (q4 (q24.run (q37.run (q42.run i)))) → (↥(q2 (q24.run (q37.run
                                                           (q42.run i)))) → Bool) × Bool) (@Transfer.Prog.models_empty q42.stage) q87 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℝ) _ (fun i => ℝ) q98
                                                           (@Transfer.tr_std q42.stage Type ℝ) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q27 _ (g k) _ (fun i => q25 (q37.run (q42.run i))) q99 (Rep.reidx
                                                           (@Rep.reidx _ q27 _ _ q25 q26 q37) q42) :); have q101 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Path
                                                           (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Path) (fixed ℝ)) (g k)) (ieval z i) (fun i => ⟨⟨⟨PUnit.unit, Fin (q4 (q24.run (q37.run (q42.run i)))) → (↥(q2
                                                           (q24.run (q37.run (q42.run i)))) → Bool) × Bool⟩, ℝ⟩, q25 (q37.run (q42.run i))⟩) (fun i => q38 (q42.run i) (q43 i)) q100 q97 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (@ieval._proof_1 Path (fixed ℝ) (g k) (ieval z i)) _ q101 :); have q103 := (Transfer.tr_eq _ _ (ieval (afterSample (g k) z) i) (ieval (g k) (ieval z i)) _ _
                                                           (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q93) q102 :); have q106 := (fun (q104 : ShelfModel.Sample) => q0 (q2 (q24.run (q37.run (q42.run q104)))) (q4 (q24.run (q37.run
                                                           (q42.run q104)))) (q25 (q37.run (q42.run q104))) (q38 (q42.run q104)) (q43 q104) :); (Transfer.doneBase q42.stage _ (Transfer.finish _ _ q103 q106) :) :);
                                                           (Transfer.discharge _ _ Keys _ _ q41 q108 :) :); (Transfer.discharge _ _ Samples _ _ q36 q109 :) :); (Transfer.discharge _ _ q27 _ _ q23 q110 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q113 :)
                                                         exact Transfer.doneClose _ _ q115); clear z hz i; intro capture capture capture z i); rfl
      rw [this]; exact close k _)
  have t := hz k; rw [err] at t
  have lo := ravg_mono (f := fun _ => 0) (by exact fun I => plot_fun fun J r x a => legal_auto 0 J) (lf k) (fun i => (b k i).1)
  have hi := ravg_mono (h := fun _ => 1) (lf k) (by exact fun I => plot_fun fun J r x a => legal_auto 1 J) (fun i => (b k i).2)
  rw [ravg_const] at lo hi
  have st := has_sts (show (ravg (f k)).val ≼ 1 by (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    have q3 := @instHFiniteArr _ _ instHFiniteKeys (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                    have q4 := @instHFiniteProdObj _ _ q3 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                    have q5 := @instHFiniteArr _ _ (instHFiniteHFin lanes) q4
                                                    have q6 := @lane_nonempty Keys lanes
                                                    let q7 := Scale.R.val (ravg (f k))
                                                    have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                    have q10 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q7 (Tropic.Step.one q9)) (Tropic.fork q9 1 (fun h => Tropic.Step.one q9) fun h => q7) }) 0
                                                      (Tropic.Op.sub q9 q7 (Tropic.Step.one q9)) 7 rfl rfl
                                                    have q11 := @Iff.mp (@LE.le (Obj.El (fixed ℝ)) _ q7 (@Scale.R.val G 1)) (Tropic.Good q9 true true (Tropic.Op.sub q9 q7 (Tropic.Step.one q9))) (Tropic.Op.leSub q9 q7 (Tropic.Step.one q9))
                                                      (Iff.mp (@RTrop.le G (ravg (f k)) 1) hi)
                                                    have q12 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q7 (Tropic.Step.one q9)) (Tropic.fork q9 1 (fun h => Tropic.Step.one q9) fun h => q7) }) 1
                                                      (Tropic.Step.one q9) 7 rfl rfl
                                                    have q14 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.radd q9 _ _ _ q10 _ _ q12 q7 _ (@Tropic.spot_intro q9 _ 2 q7 7 rfl rfl) (@Tropic.Op.subRow q9 q7 _))
                                                    have q16 := @Iff.mp _ (Tropic.Good q9 true false q7) (@RTrop.le G 0 (ravg (f k))) lo
                                                    have q19 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q7 (Tropic.Step.one q9)) (Tropic.fork q9 1 (fun h => Tropic.Step.one q9) fun h =>
                                                      q7) }) 2 q7 7 rfl rfl
                                                    have q20 := Tropic.checked q9 ({ base := 7, env := Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q7 (Tropic.Step.one q9)) (Tropic.fork q9 1 (fun h => Tropic.Step.one q9) fun h => q7) })
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.swap (Tropic.Pack.times
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) 1))) 7 rfl rfl
                                                    have q22 := fun (q1 : ¬Grow 2 q7 1) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q1)
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q10 q11) :); have q18 := (fun (q15 : Tropic.Good q9 true true q7) => Tropic.Step.cmp_z q9
                                                      (Tropic.Step.two q9) q7 (Tropic.Step.one q9) q1 (Tropic.Step.sign_zero _ _ q16 q15) :);
                                                      (Tropic.Lin.finish q9 ({ base := 7, env := Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q7 (Tropic.Step.one q9)) (Tropic.fork q9 1 (fun h => Tropic.Step.one q9) fun h =>
                                                         q7) }) true q7 true (Tropic.Pack.spot (Nat.pow 7 2)) q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))))
                                                         (Tropic.Lin.plus _ _ _ _ _ q14 _ q13) 0 q20 q18 :)
                                                    exact Classical.byContradiction q22))
  change sts (ravg (fun i => f k (z i))).val = sts (ravg (f k)).val
  apply HasSt.sts_eq (K := ℝˢ)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 := Scale.R.val (ravg fun i => f k (ieval z i))
   have q4 := @instHFiniteArr _ _ instHFiniteKeys (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q5 := @instHFiniteProdObj _ _ q4 (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q6 := @instHFiniteArr _ _ (instHFiniteHFin lanes) q5
   have q7 := @lane_nonempty Keys lanes
   let q8 := Scale.R.val (ravg (f k))
   let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q10 := Tropic.Step.two q9
   let q11 := q3 - EmbedStd.up (sts q8)
   let q12 := mean (afterSample (g k) z)
   let q13 := (q12 - mean (g k)) ^ 2
   let q14 : (Tropic.Basis q9) := { base := 43, env := Tropic.fork q9 9 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => Tropic.Step.one q9) fun h => n) (Tropic.fork q9 2 (fun h => q11) (Tropic.fork q9 3 (fun h => q12 - mean
                                      (g k)) fun h => q13))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => hsqrt n) fun h => (hsqrt n)⁻¹) (Tropic.fork q9 7 (fun h => hsqrt n ^ 2) (Tropic.fork q9 8 (fun h => EmbedStd.up (sts q8)) fun h =>
                                      q3)))) (Tropic.fork q9 14 (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => mean (g k) - q8) fun h => q8) (Tropic.fork q9 12 (fun h => mean (g k)) (Tropic.fork q9 13 (fun h => q12 - q3) fun h => q12)))
     (Tropic.fork q9 16 (Tropic.fork q9 15 (fun h => q8 - EmbedStd.up (sts q8)) fun h => Tropic.Op.sub q9 (max n 0) n) (Tropic.fork q9 17 (fun h => max n 0) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (hsqrt n ^ 2) (max n 0)) fun h =>
     Tropic.Op.sub q9 q13 (hsqrt n)⁻¹)))) }
   have q15 := Tropic.spot_intro q9 q14 0 (Tropic.Step.one q9) 43 rfl rfl
   have q16 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.ofOne _ _ _ q15)
   have q22 := Tropic.spot_intro q9 q14 8 (EmbedStd.up (sts q8)) 43 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q14 2 q11 43 rfl rfl) _ _ q22 _ _ (Tropic.spot_intro q9 q14 9 q3 43 rfl rfl) (Tropic.Op.subRow q9 q3 (EmbedStd.up (sts q8)))
   have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 10 _ 43 rfl rfl) q8 _ (@Tropic.spot_intro q9 q14 11 q8 43 rfl rfl) _ _
     (@Tropic.spot_intro q9 q14 12 _ 43 rfl rfl) (@Tropic.Op.subRow q9 _ q8)))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 3 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 12 _ 43 rfl rfl) q12 _ (@Tropic.spot_intro q9 q14 14 q12 43 rfl rfl)
     (@Tropic.Op.subRow q9 q12 _))) _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 15 _ 43 rfl rfl) _ _ q22 q8 _ (@Tropic.spot_intro q9 q14 11 q8 43 rfl rfl) (@Tropic.Op.subRow q9 q8 _)))
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 13 _ 43 rfl rfl) q3 _ (Tropic.spot_intro q9 q14 9 q3 43 rfl rfl) q12 _ (@Tropic.spot_intro q9 q14 14 q12 43 rfl rfl)
     (@Tropic.Op.subRow q9 q12 q3)) _ q25
   have q27 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26)
   have q28 := Tropic.spot_intro q9 q14 10 (mean (g k) - q8) 43 rfl rfl
   have q41 := Tropic.spot_intro q9 q14 15 (q8 - EmbedStd.up (sts q8)) 43 rfl rfl
   have q42 := @Iff.mp _ (¬Tropic.Cmp q9 q10 (Tropic.Step.one q9) (q8 - EmbedStd.up (sts q8))) (@Iff.refl _) st
   have q44 := Tropic.checked q9 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))))) 43 rfl rfl
   have q56 := Tropic.spot_intro q9 q14 6 ((hsqrt n)⁻¹) 43 rfl rfl
   have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 16 _ 43 rfl rfl) n _ (Tropic.spot_intro q9 q14 1 n 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 17 _ 43 rfl rfl)
     (@Tropic.Op.subRow q9 _ n))) _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 18 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 17 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 7 _ 43 rfl rfl)
     (@Tropic.Op.subRow q9 _ _)))
   have q60 := Tropic.spot_intro q9 q14 7 (hsqrt n ^ 2) 43 rfl rfl
   have q62 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ _) (@And.right _ _ (@trop_hsqrt n)))
   have q63 := Tropic.Lin.ofGood _ _ _ n _ _ _ (@Tropic.spot_intro q9 q14 18 _ 43 rfl rfl) q62
   have q64 := Tropic.Lin.ofGood _ _ true n false _ _ (@Tropic.spot_intro q9 q14 16 _ 43 rfl rfl) (Tropic.Op.maxX q9 n (Tropic.Step.zero q9))
   have q65 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 16)) q64 (Tropic.Pack.spot (Nat.pow 43 18)) q63
   have q67 := fun (q58 : ¬Tropic.Cmp q9 q10 n (hsqrt n ^ 2)) => have q61 := (Tropic.Lin.plus q9 q14 true n (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot
     (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 17))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 7)))))) (Tropic.Lin.ofZero _ _ true n _ q59) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q60 q58) :);
     (Tropic.Lin.finish q9 q14 true n true (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.spot_intro q9 q14 1 n 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot
        (Nat.pow 43 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 18))))
        (Tropic.Lin.plus _ _ _ _ _ q61 _ q65) 0 (@Tropic.checked q9 q14 _ 43 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ n) (@And.left _ _ inf)) :)
   have q70 := fun (q68 : Tropic.Good q9 false false n) => @Iff.mp (0 < n) (¬Tropic.Good q9 true true n) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) n) (And.left inf) (Tropic.Step.of_zero q9 n true q68)
   have q72 := fun (q57 : Tropic.Good q9 false false (hsqrt n)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q70 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q9 _ _ 1 rfl) q57)
   have q73 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q14 5 (hsqrt n) 43 rfl rfl) _ _ q56 rfl q72
   have q74 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q73)
   have q77 := Tropic.spot_intro q9 q14 19 (Tropic.Op.sub q9 q13 (hsqrt n)⁻¹) 43 rfl rfl
   have q78 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q13 (hsqrt n)⁻¹)) (Tropic.Op.leSub q9 q13 ((hsqrt n)⁻¹)) t
   have q93 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q94 := @Iff.mp _ (¬Tropic.Cmp q9 q10 n (Tropic.Step.one q9)) (Iff.refl (¬Grow 2 n 1)) (And.right inf)
   have q95 := Tropic.checked q9 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 43 0)) 5) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5))
     (Tropic.Pack.spot (Nat.pow 43 6)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))) 2)
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) 4))))) 43 rfl rfl
   have q97 := fun (q1 : ¬HasSt q3 (sts q8)) => have q18 := (fun (q17 : ¬Tropic.Cmp q9 q10 (Tropic.Step.one q9) q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _
     (Tropic.spot_intro q9 q14 2 q11 43 rfl rfl) (Classical.byContradiction q18) (@Tropic.Step.cmp_z q9 q10 _ _ (@Iff.mp _ _ (@Iff.refl _) st)) (Tropic.Mag.rootMark q9 q10) :); have q20 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q16 5) _ (Tropic.Mag.times _ _ _ _ q19 4) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) (@Tropic.Step.cmp_z q9 q10 _ _ (@Iff.mp _ _ (@Iff.refl _) st)) :);
     have q31 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q9 q14 2 q11 43 rfl rfl) (Classical.byContradiction q18) (@Tropic.Step.cmp_z q9 q10 _ _ (@Iff.mp _ _ (@Iff.refl _) st)) (Tropic.Mag.twoMark q9 (Scale.v G)) :);
     have q34 := (fun (q29 : Tropic.Cmp q9 q10 q11 (mean (g k) - q8)) => have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q14 2 q11 43 rfl rfl) _ _ q28 q29 q30 (Tropic.Mag.twoMark q9 (Scale.v G)) :);
     have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q15 (@Iff.mp _ _ (@Iff.refl _) c) (Tropic.Step.cmp_link _ _ _ _ q29 q30) _ (Tropic.Mag.plus _ _ _ _ q31 _ q32) (@Tropic.checked q9 q14 _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ q33 :) :); have q35 := (Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q28 q34) :); have q38 := (fun (q36 : Tropic.Cmp q9 q10 q11 (q12 - q3)) =>
     have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q14 13 _ 43 rfl rfl) _ _ q15 (@Iff.mp _ _ (@Iff.refl _) d) (@Tropic.Step.cmp_link q9 q10 q11 _ q36 q30) _ (@Tropic.Mag.plus q9 q14 _ _ q31 _
     (@Tropic.Mag.weak q9 q14 _ q10 q11 _ (Tropic.spot_intro q9 q14 2 q11 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 13 _ 43 rfl rfl) q36 q30 (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q14 _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q9 q14 13 _ 43 rfl rfl) q38 :); have q46 := (fun (q40 : Tropic.Cmp q9 q10 q11 (q8 - EmbedStd.up (sts q8))) =>
     have q43 := (Tropic.Mag.plus _ _ _ _ q19 _ (@Tropic.Mag.weak q9 q14 q10 q10 q11 _ (Tropic.spot_intro q9 q14 2 q11 43 rfl rfl) _ _ q41 q40 q30 (Tropic.Mag.rootMark q9 q10)) :);
     have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q15 q42 (Tropic.Step.cmp_link _ _ _ _ q40 q30) _ q43 q44 :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (@Tropic.spot_intro q9 q14 15 _ 43 rfl rfl) q46 :); have q52 := (fun (q21 : ¬Tropic.Cmp q9 q10 q11 (q12 - mean (g k))) => have q48 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q9 q14 3 _ 43 rfl rfl) q21 :);
     have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 3)) q48 (Tropic.Pack.spot (Nat.pow 43 15)) q47 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) q39 _ q49 :);
     (Tropic.Lin.finish q9 q14 false q11 false (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.spot_intro q9 q14 2 q11 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot
     (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))))))) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 15))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q50) 0 (@Tropic.checked q9 q14 _ 43 rfl rfl) q30 :) :);
     have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q30 :); have q54 := (Tropic.Mag.ofPow _ _ _ _ (@Tropic.spot_intro q9 q14 3 _ 43 rfl rfl) _ _ (Tropic.spot_intro q9 q14 4 q13 43 rfl rfl) _ rfl q53 :);
     have q55 := (Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q54) :); have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q55 2) _ (Tropic.Mag.times _ _ _ _ q74 2) :); have q83 := (fun
     (q81 : Tropic.Good q9 true true q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q30 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 _ q13 1 rfl) (@Tropic.Step.sign_zero q9 q13
     (@Tropic.Step.pow_even q9 _ q13 1 rfl) q81)) :); have q85 := (fun (q76 : ¬Tropic.Cmp q9 q10 q13 (hsqrt n)⁻¹) => have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q56 q76) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q77 q78) :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q14 _ q13 _
     (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 19 _ 43 rfl rfl) _ _ q56 q13 _ (Tropic.spot_intro q9 q14 4 q13 43 rfl rfl) (@Tropic.Op.subRow q9 q13 _))) _ q79 :); (Tropic.Lin.finish q9 q14 true q13 true (Tropic.Pack.spot
     (Nat.pow 43 4)) (Tropic.spot_intro q9 q14 4 q13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 19))))) q80 0 (@Tropic.checked q9 q14 _ 43 rfl rfl) q83 :) :); have q88 := (fun
     (q86 : Tropic.Good q9 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q30 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 _ q13 1 rfl) q86) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q14 4 q13 43 rfl rfl) _ _ q56 (Classical.byContradiction q85) q88 (Tropic.Mag.rootMark q9 q10) :); have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q89 2) _ (@Tropic.Mag.times q9 q14 q10 _
     (@Tropic.Mag.weak q9 q14 q10 q10 q11 _ (Tropic.spot_intro q9 q14 2 q11 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 3 _ 43 rfl rfl) (Classical.byContradiction q52) q30 (Tropic.Mag.rootMark q9 q10)) 4) :);
     have q91 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q14 q10 _ (@Tropic.Mag.ofUnit q9 q14 q10 _ (@Tropic.Mag.ofPow q9 q14 _ _ (Tropic.spot_intro q9 q14 5 (hsqrt n) 43 rfl rfl) _ _ q60 2 rfl q72)) _
     (@Tropic.Mag.weak q9 q14 q10 q10 n _ (Tropic.spot_intro q9 q14 1 n 43 rfl rfl) _ _ q60 (Classical.byContradiction q67) q70 (Tropic.Mag.rootMark q9 q10))) _ q90 :); have q92 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q20 _ q75) _ q91 :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q9 q14 1 n 43 rfl rfl) q94 (Tropic.Step.cmp_z _ _ _ _ q42) _ q92 q95 :); (Tropic.Mag.finish _ _ q96 :)
   exact Classical.byContradiction q97)

end OAI.NumberTheory.ShaFiniteness.Pod
