-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Op.Approx
public import OAI.NumberTheory.ShaFiniteness.Op.Division

/-! # Operator approximation at a fixed prime -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

/-- Support and scalar pattern inherited by an approximation. -/
structure Like (A B : Op S K G) : Prop where
  supported {s} : B.Supported s → A.Supported s
  scalar : B.Scalar → A.Scalar

variable {C : Op S K G}

theorem Like.pure (h : A.Like B) (k : B.Pure) : A.Pure := h.supported k

theorem Like.refl (A : Op S K G) : A.Like A := ⟨id,id⟩
theorem Like.trans (h : A.Like B) (k : B.Like C) : A.Like C :=
  ⟨fun hx => h.supported (k.supported hx), h.scalar ∘ k.scalar⟩

theorem like_zero (B : Op S K G) : (0 : Op S K G).Like B :=
  ⟨fun _ => supported_zero _, fun _ => scalar_zero'⟩

theorem Like.add (h : A.Like C) (k : B.Like C) : (A+B).Like C :=
  ⟨fun hx => (h.supported hx).add (k.supported hx), fun hx => (h.scalar hx).add (k.scalar hx)⟩

theorem Like.neg (h : A.Like B) : (-A).Like B :=
  ⟨fun hx => (h.supported hx).neg, fun hx => (h.scalar hx).neg⟩

theorem Like.sub (h : A.Like C) (k : B.Like C) : (A-B).Like C := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Like.scalar_mul (h : A.Like C) (k : B.Scalar) : (B*A).Like C := by
  obtain ⟨_,rfl⟩ := k
  exact ⟨fun hx => (h.supported hx).scalar_mul _, fun hx => (scalar_scalar _).mul (h.scalar hx)⟩

theorem Like.supp (h : A.Like B) (k : B.FiniteSupport) : A.FiniteSupport := by
  obtain ⟨s,hs,k⟩ := k; exact ⟨s,hs,h.supported k⟩

theorem like_sum {ι : Type*} {s : Finset ι} {f : ι → Op S K G} (h : ∀ i ∈ s, (f i).Like A) :
    (∑ i ∈ s, f i).Like A := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact like_zero _
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

open Classical
variable [NumberField K] {p : Nat.Primes}

private theorem approx_at (v : FinEmb K p) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ v : FinEmb K p, ∃ x, ‖v x‖ = Real.exp (-r)) (x : K) :
    ∃ y : K, (x = 0 → y = 0) ∧ (‖v x‖ ≤ 1 →
      IsIntegral ℤ y ∧
      (∀ w : Arch K, ‖w y‖ ≤ Real.exp (adelicCost K + r)) ∧
      ‖v (x-y)‖ ≤ Real.exp (-r) ∧
      ∀ w : FinEmb K p, VPlace.mk w ≠ VPlace.mk v → ‖w y‖ ≤ Real.exp (-r)) := by
  by_cases hx : ‖v x‖ ≤ 1; swap
  · exact ⟨0, fun _ => rfl, fun h => (hx h).elim⟩
  by_cases hx0 : x = 0
  · subst x; exact ⟨0, fun _ => rfl, fun _ => ⟨isIntegral_zero, by simp [Real.exp_nonneg]⟩⟩
  let t (u : VPlace K p) := if u = VPlace.mk v then x else 0
  obtain ⟨y,_,hi,ha,h⟩ := Approx.approx (fun _ => r) t (adelicCost K + r)
    (fun _ => hr) he (by
      intro w
      unfold t
      split
      · rename_i e; rwa [VPlace.mk_eq_mk.mp e]
      · simp) (by simp [←Finset.sum_mul, VPlace.sum_weight])
  refine ⟨y,fun e => (hx0 e).elim,fun _ => ⟨hi,ha,?_,?_⟩⟩
  · rw [←neg_sub y x, map_neg, norm_neg]
    simpa [t] using h v
  · intro w e
    simpa [t,e] using h w

private theorem coeff_map (A : Op S K G) (f : fixed K ⟶ᵢ fixed K) (hf : f 0 = 0) :
    ∃ B : Op S K G, ∀ i j g, B.coeff i j g = f (A.coeff i j g) := by
  (suffices q0 : ∀ (f : K → K), f (OfNat.ofNat (nat_lit 0)) = OfNat.ofNat (nat_lit 0) → ∀ {S : Type} (A : Matrix S S (MonoidAlgebra K G)), ∃ (B : Matrix S S (MonoidAlgebra K G)), ∀ (i j : S) (g : G), DFunLike.coe (B i j).coeff g = f
     (DFunLike.coe (A i j).coeff g) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _ _
      let q2 := GermKit.U.standard Type
      let q20 := opObj S K G
      have q79 := fun (q1 : ShelfModel.Stage) => have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed K) _ (fun i => K) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type K) :); have q4 := (Transfer.Prog.models_push _
        (fun ρ => Type) q2 _ (fixed K) _ (fun i => K) q3 (@Transfer.tr_std q1 Type K) :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q4 :); have q77 := (fun (q6 : ShelfModel.Sample → K → K) (q7 : Rep q1 f q6) =>
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed K) (fixed K) f 0) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ f _ q6 q4 q7) (@Transfer.tr_std q1 K _)) :);
        have q9 := (Transfer.tr_eq _ _ (ieval f 0) _ _ _ q8 (@Transfer.tr_std q1 K 0) :); have q76 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), q6 (q10.run i) 0 = 0) => have q74 := (fun (q12 : ShelfModel.Sample → Type)
        (q13 : Rep q10.stage S q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ S _ q12 (@Transfer.Prog.models_empty q10.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ S _ q12 q14 q13 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q15 :); have q73 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q12 (q17.run i)) (q12 (q17.run i))
        (MonoidAlgebra K G)) (q19 : Rep q17.stage A q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ S _ (fun i => q12 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q13 q17) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ S _ (fun i => q12 (q17.run i)) q21 (Rep.reidx q13 q17) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q22 :);
        have q67 := (fun (q24 : Op S K G) (q25 : Reidx q17.stage) (q26 : (i : ShelfModel.Sample) → Matrix (q12 (q17.run (q25.run i))) (q12 (q17.run (q25.run i))) (MonoidAlgebra K G)) (q27 : Rep q25.stage q24 q26) => have q65 := (fun
        (q28 : Obj.El S) (q29 : Reidx q25.stage) (q30 : (i : ShelfModel.Sample) → q12 (q17.run (q25.run (q29.run i)))) (q31 : Rep q29.stage q28 q30) => have q32 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q17) q25) q29 :);
        have q49 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q10) q17) q25) q29 :); have q63 := (fun (q33 : Obj.El S) (q34 : Reidx q29.stage) (q35 : (i : ShelfModel.Sample) → q12 (q17.run (q25.run (q29.run (q34.run i)))))
        (q36 : Rep q34.stage q33 q35) => have q61 := (fun (q37 : Hy G) (q38 : Reidx q34.stage) (q39 : ShelfModel.Sample → G) (q40 : Rep q38.stage q37 q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ S _ (fun i => q12
        (q17.run (q25.run (q29.run (q34.run (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ q2 _ S _ (@Rep.reidx _ q2 _ S _ q32 q34) q38) :); have q42 := (Rep.reidx (@Rep.reidx _ q20 _ q24 _
        (@Rep.reidx _ q20 _ q24 q26 q27 q29) q34) q38 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q20 _ q24 _ (fun i => q26 (q29.run (q34.run (q38.run i)))) q41 q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q28 _ (fun i => q30 (q34.run (q38.run i))) q43 (@Rep.reidx _ S _ q28 _ (@Rep.reidx _ S _ q28 q30 q31 q34) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) S _ q33 _ (fun i => q35 (q38.run i)) q44 (@Rep.reidx _ S _ q33 q35 q36 q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q37 _ q39 q45 q40 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
        (@coeff._proof_1 S K G qi1 q24 q28 q33 q37) _ q46 :); have q48 := (@ieval._proof_1 (fixed K) (fixed K) f (coeff A q28 q33 q37) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed K) _ (fun i => K)
        (@Transfer.Prog.models_empty q38.stage) (@Transfer.tr_std q38.stage Type K) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed K) _ (fun i => K) q50 (@Transfer.tr_std q38.stage Type K) :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed K) (fixed K)) _ f _ (fun i => q6 (q10.run (q17.run (q25.run (q29.run (q34.run (q38.run i))))))) q51 (Rep.reidx (Rep.reidx q49 q34) q38) :);
        have q53 := (Rep.reidx (@Rep.reidx _ q20 _ A _ (@Rep.reidx _ q20 _ A _ (@Rep.reidx _ q20 _ A q18 q19 q25) q29) q34) q38 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q20 _ A _ (fun i =>
        q18 (q25.run (q29.run (q34.run (q38.run i))))) q41 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q28 _ (fun i => q30 (q34.run (q38.run i))) q54 (@Rep.reidx _ S _ q28 _
        (@Rep.reidx _ S _ q28 q30 q31 q34) q38) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q33 _ (fun i => q35 (q38.run i)) q55 (@Rep.reidx _ S _ q33 q35 q36 q38) :); have q57 := (Transfer.Prog.models_push _
        (fun ρ => G) (fixed G) _ q37 _ q39 q56 q40 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A q28 q33 q37) _ q57 :); have q59 := (@Transfer.Prog.models_push q38.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed K) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed K) (fixed K)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q2 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q2 Transfer.Prog.empty (fixed K)) (fixed K)) f) (coeff A q28 q33 q37) (fun i => ⟨⟨⟨PUnit.unit, K⟩, K⟩, q6 (q10.run (q17.run (q25.run (q29.run
        (q34.run (q38.run i))))))⟩) (fun i => DFunLike.coe (q18 (q25.run (q29.run (q34.run (q38.run i)))) (q30 (q34.run (q38.run i))) (q35 (q38.run i))).coeff (q39 i)) q52 q58 :); (Transfer.tr_eq _ _ (coeff q24 q28 q33 q37) (ieval f
        (coeff A q28 q33 q37)) _ _ q47 (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q59) :) :); (Transfer.tr_all _ _ (fun g => coeff q24 q28 q33 g = ieval f (coeff A q28 q33 g)) (fun i g => DFunLike.coe (q26 (q29.run (q34.run i)) (q30
        (q34.run i)) (q35 i)).coeff g = q6 (q10.run (q17.run (q25.run (q29.run (q34.run i))))) (DFunLike.coe (q18 (q25.run (q29.run (q34.run i))) (q30 (q34.run i)) (q35 i)).coeff g)) (@Transfer.tr_std q34.stage Type G) q61 :) :);
        (Transfer.tr_all _ _ (fun j => ∀ (g : Hy G), coeff q24 q28 j g = ieval f (coeff A q28 j g)) (fun i j => ∀ (g : G), DFunLike.coe (q26 (q29.run i) (q30 i) j).coeff g = q6 (q10.run (q17.run (q25.run (q29.run i)))) (DFunLike.coe (q18
        (q25.run (q29.run i)) (q30 i) j).coeff g)) q32 q63 :) :); (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S) (g : Hy G), coeff q24 i j g = ieval f (coeff A i j g)) (fun i i_1 => ∀ (j : q12 (q17.run (q25.run i))) (g : G), DFunLike.coe
        (q26 i i_1 j).coeff g = q6 (q10.run (q17.run (q25.run i))) (DFunLike.coe (q18 (q25.run i) i_1 j).coeff g)) (Rep.reidx (Rep.reidx q13 q17) q25) q65 :) :); have q68 := (@Transfer.tr_ex q17.stage q20 (fun i => Matrix (q12 (q17.run i))
        (q12 (q17.run i)) (MonoidAlgebra K G)) (fun B => ∀ (i j : Obj.El S) (g : Hy G), coeff B i j g = ieval f (coeff A i j g)) (fun i B => ∀ (i_1 j : q12 (q17.run i)) (g : G), DFunLike.coe (B i_1 j).coeff g = q6 (q10.run (q17.run i))
        (DFunLike.coe (q18 i i_1 j).coeff g)) q23 q67 :); have q71 := (fun (q69 : ShelfModel.Sample) => @q0 _ (q11 (q17.run q69)) (q12 (q17.run q69)) (q18 q69) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q68 q71) :) :);
        (Transfer.discharge _ _ q20 _ _ q16 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q74 :) :); (Transfer.dischargeProof _ _ _ hf _ q9 q76 :) :);
        (Transfer.dischargeFixed _ _ (Arr (fixed K) (fixed K)) _ _ q5 q77 :)
      exact Transfer.doneClose _ _ q79); rename_i qc1 _; clear S qc1 coeff_map A f hf; intro f hf S A)
  exact ⟨A.map (fun a => MonoidAlgebra.ofCoeff (a.coeff.mapRange f hf)), fun _ _ _ => rfl⟩

private theorem like_of_map {f : fixed K ⟶ᵢ fixed K} (hf : f 0 = 0)
    (he : ∀ i j g, B.coeff i j g = f (A.coeff i j g)) : B.Like A where
  supported h := by
    (suffices q0 : (by rename_i qi1 _ _ _ qi2; exact (∀ {f : K → K}, f 0 = 0 → ∀ {S : Type} {B A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), DFunLike.coe (B i j).coeff g = f (DFunLike.coe (A i j).coeff g)) → (∀ (i j : S)
                         (g : G), DFunLike.coe (A i j).coeff g ≠ 0 → g ∈ qi2) → ∀ (i j : S) (g : G), DFunLike.coe (B i j).coeff g ≠ 0 → g ∈ qi2) : Prop) from (by
        rename_i qi1 _ _ _ qi2
        set_option backward.isDefEq.respectTransparency false in
        let q19 := opObj S K G
        have q89 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed K) _ (fun i => K) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type K) :);
          have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed K) _ (fun i => K) q2 (@Transfer.tr_std q1 Type K) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :);
          have q87 := (fun (q5 : ShelfModel.Sample → K → K) (q6 : Rep q1 f q5) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed K) (fixed K) f 0) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _
          (@Transfer.Prog.models_push q1 _ _ _ _ f _ q5 q3 q6) (@Transfer.tr_std q1 K _)) :); have q8 := (Transfer.tr_eq _ _ (ieval f 0) _ _ _ q7 (@Transfer.tr_std q1 K 0) :); have q86 := (fun (q9 : Reidx q1)
          (q10 : ∀ (i : ShelfModel.Sample), q5 (q9.run i) 0 = 0) => have q84 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage S q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q11
          (@Transfer.Prog.models_empty q9.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
          (MonoidAlgebra K G)) _ _ q14 :); have q83 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q11 (q16.run i)) (q11 (q16.run i)) (MonoidAlgebra K G)) (q18 : Rep q16.stage B q17) =>
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q11 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q12 q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ S _ (fun i => q11 (q16.run i)) q20 (Rep.reidx q12 q16) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q21 :); have q82 := (fun
          (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → Matrix (q11 (q16.run (q23.run i))) (q11 (q16.run (q23.run i))) (MonoidAlgebra K G)) (q25 : Rep q23.stage A q24) => have q62 := (fun (q26 : Obj.El S) (q27 : Reidx q23.stage)
          (q28 : (i : ShelfModel.Sample) → q11 (q16.run (q23.run (q27.run i)))) (q29 : Rep q27.stage q26 q28) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q16) q23) q27 :); have q47 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q6 q9) q16) q23) q27 :); have q60 := (fun (q31 : Obj.El S) (q32 : Reidx q27.stage) (q33 : (i : ShelfModel.Sample) → q11 (q16.run (q23.run (q27.run (q32.run i))))) (q34 : Rep q32.stage q31 q33) => have q58 := (fun
          (q35 : Hy G) (q36 : Reidx q32.stage) (q37 : ShelfModel.Sample → G) (q38 : Rep q36.stage q35 q37) => have q39 := (Rep.reidx (@Rep.reidx _ q19 _ B _ (@Rep.reidx _ q19 _ B _ (@Rep.reidx _ q19 _ B q17 q18 q23) q27) q32) q36 :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q11 (q16.run (q23.run (q27.run (q32.run (q36.run i)))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ _ _ S _
          (@Rep.reidx _ _ _ S _ q30 q32) q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q19 _ B _ (fun i => q17 (q23.run (q27.run (q32.run (q36.run i))))) q40 q39 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q26 _ (fun i => q28 (q32.run (q36.run i))) q41 (@Rep.reidx _ S _ q26 _ (@Rep.reidx _ S _ q26 q28 q29 q32) q36) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) S _ q31 _ (fun i => q33 (q36.run i)) q42 (@Rep.reidx _ S _ q31 q33 q34 q36) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q35 _ q37 q43 q38 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
          (@coeff._proof_1 S K G qi1 B q26 q31 q35) _ q44 :); have q46 := (@ieval._proof_1 (fixed K) (fixed K) f (coeff A q26 q31 q35) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed K) _
          (fun i => K) (@Transfer.Prog.models_empty q36.stage) (@Transfer.tr_std q36.stage Type K) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed K) _ (fun i => K) q48
          (@Transfer.tr_std q36.stage Type K) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed K) (fixed K)) _ f _ (fun i => q5 (q9.run (q16.run (q23.run (q27.run (q32.run (q36.run i))))))) q49 (Rep.reidx
          (Rep.reidx q47 q32) q36) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q19 _ A _ (fun i => q24 (q27.run (q32.run (q36.run i)))) q40 (@Rep.reidx _ q19 _ A _ (@Rep.reidx _ q19 _ A _
          (@Rep.reidx _ q19 _ A q24 q25 q27) q32) q36) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q26 _ (fun i => q28 (q32.run (q36.run i))) q51 (@Rep.reidx _ S _ q26 _ (@Rep.reidx _ S _ q26 q28 q29 q32) q36) :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q31 _ (fun i => q33 (q36.run i)) q52 (@Rep.reidx _ S _ q31 q33 q34 q36) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q35 _ q37 q53 q38 :);
          have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A q26 q31 q35) _ q54 :); have q56 := (@Transfer.Prog.models_push q36.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2)
          (fixed K) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed K) (fixed K)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed K)) (fixed K)) f) (coeff A q26 q31 q35) (fun i => ⟨⟨⟨PUnit.unit, K⟩, K⟩, q5 (q9.run (q16.run (q23.run (q27.run (q32.run
          (q36.run i))))))⟩) (fun i => DFunLike.coe (q24 (q27.run (q32.run (q36.run i))) (q28 (q32.run (q36.run i))) (q33 (q36.run i))).coeff (q37 i)) q50 q55 :); (Transfer.tr_eq _ _ (coeff B q26 q31 q35) (ieval f
          (coeff A q26 q31 q35)) _ _ q45 (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q56) :) :); (Transfer.tr_all _ _ (fun g => coeff B q26 q31 g = ieval f (coeff A q26 q31 g)) (fun i g => DFunLike.coe (q17 (q23.run (q27.run (q32.run i))) (q28
          (q32.run i)) (q33 i)).coeff g = q5 (q9.run (q16.run (q23.run (q27.run (q32.run i))))) (DFunLike.coe (q24 (q27.run (q32.run i)) (q28 (q32.run i)) (q33 i)).coeff g)) (@Transfer.tr_std q32.stage Type G) q58 :) :);
          (Transfer.tr_all _ _ (fun j => ∀ (g : Hy G), coeff B q26 j g = ieval f (coeff A q26 j g)) (fun i j => ∀ (g : G), DFunLike.coe (q17 (q23.run (q27.run i)) (q28 i) j).coeff g = q5 (q9.run (q16.run (q23.run (q27.run i))))
          (DFunLike.coe (q24 (q27.run i) (q28 i) j).coeff g)) q30 q60 :) :); have q63 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S) (g : Hy G), coeff B i j g = ieval f (coeff A i j g)) (fun i i_1 => ∀ (j : q11 (q16.run (q23.run i)))
          (g : G), DFunLike.coe (q17 (q23.run i) i_1 j).coeff g = q5 (q9.run (q16.run (q23.run i))) (DFunLike.coe (q24 i i_1 j).coeff g)) (Rep.reidx (Rep.reidx q12 q16) q23) q62 :); have q81 := (fun (q64 : Reidx q23.stage)
          (q65 : ∀ (i : ShelfModel.Sample) (i_1 j : q11 (q16.run (q23.run (q64.run i)))) (g : G), DFunLike.coe (q17 (q23.run (q64.run i)) i_1 j).coeff g = q5 (q9.run (q16.run (q23.run (q64.run i)))) (DFunLike.coe (q24
          (q64.run i) i_1 j).coeff g)) => have q66 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q16) q23) q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q11 (q16.run (q23.run
          (q64.run i)))) (@Transfer.Prog.models_empty q64.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q19 _ A _ (fun i => q24 (q64.run i)) q67 (@Rep.reidx _ q19 _ A q24 q25 q64) :);
          have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ qi2) _ _ q68 :); have q80 := (fun (q70 : Reidx q64.stage) (q71 : ∀ (i : ShelfModel.Sample) (i_1 j : q11 (q16.run
          (q23.run (q64.run (q70.run i))))) (g : G), DFunLike.coe (q24 (q64.run (q70.run i)) i_1 j).coeff g ≠ 0 → g ∈ qi2) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q11 (q16.run
          (q23.run (q64.run (q70.run i))))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx q66 q70) :); have q73 := (Rep.reidx (@Rep.reidx _ q19 _ B _ (@Rep.reidx _ q19 _ B q17 q18 q23) q64) q70 :);
          have q74 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q19 _ B _ (fun i => q17 (q23.run (q64.run (q70.run i)))) q72 q73 :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2)
          (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ qi2) _ _ q74 :); have q78 := (fun (q76 : ShelfModel.Sample) => q0 (q10 (q16.run (q23.run (q64.run (q70.run q76))))) (q65 (q70.run q76)) (q71 q76) :); (Transfer.doneBase q70.stage _
          (Transfer.finish (Supported B qi2) _ q75 q78) :) :); (Transfer.dischargeProof _ _ _ h _ q69 q80 :) :); (Transfer.dischargeProof _ _ _ he _ q63 q81 :) :); (Transfer.discharge _ _ q19 _ _ q22 q82 :) :);
          (Transfer.discharge _ _ q19 _ _ q15 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q84 :) :); (Transfer.dischargeProof _ _ _ hf _ q8 q86 :) :);
          (Transfer.dischargeFixed _ _ (Arr (fixed K) (fixed K)) _ _ q4 q87 :)
        exact Transfer.doneClose _ _ q89); rename_i qc1 _ _; clear S qc1 A B like_of_map f hf he h; intro f hf S B A he h)
    intro i j g hne
    apply h i j g
    intro e; exact hne (by rw [he,e,hf])
  scalar h := by
    obtain ⟨x,rfl⟩ := h
    refine ⟨f x, ext fun i j g => ?_⟩
    rw [he, coeff_scalar, coeff_scalar]
    split
    · rfl
    · exact hf

private def elsewhere (v : FinEmb K p) (y : Hy K) (r : ℝˢ) : Prop :=
  Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × K) × ℝ) (fun ρ => ∀ (w : FinEmb K p), VPlace.mk w ≠ VPlace.mk v → ‖DFunLike.coe w (delta% (delta% ρ.1).2)‖ ≤ Real.exp (-(delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × K) (fun ρ => ℝ)
    (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => K) (fixed K) Transfer.Prog.empty y) r)

private theorem approx_at_h (v : FinEmb K p) (r : ℝˢ) (hr : 0 ≤ r)
    (he : (Transfer.Prog.readProp ((_ : PUnit.{1}) × ℝ) (fun ρ => ∀ (v : FinEmb K p), ∃ x, ‖DFunLike.coe v x‖ = Real.exp (-(delta% ρ.2))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty r))) :
    ∃ f : fixed K ⟶ᵢ fixed K, f 0 = 0 ∧ ∀ x, vn v x ≤ 1 →
      hIntegral (f x) ∧
      archBdd (f x) (std (adelicCost K) + r) ∧
      vn v (x-f x) ≤ hexp (-r) ∧ elsewhere v (f x) r := by
  (suffices q0 : ∀ (r : ℝ), OfNat.ofNat (nat_lit 0) ≤ r → (∀ (v : FinEmb K p), ∃ (x : K), ‖DFunLike.coe v x‖ = Real.exp (-r)) → ∃ (f : K → K), f (OfNat.ofNat (nat_lit 0)) = OfNat.ofNat
     (nat_lit 0) ∧ ∀ (x : K), ‖DFunLike.coe v x‖ ≤ OfNat.ofNat (nat_lit 1) → IsIntegral ℤ (f x) ∧ (∀ (v : Arch K), ‖DFunLike.coe v (f x)‖ ≤ Real.exp (adelicCost K + r)) ∧ ‖DFunLike.coe v (x - f x)‖ ≤ Real.exp
     (-r) ∧ ∀ (w : FinEmb K p), VPlace.mk w ≠ VPlace.mk v → ‖DFunLike.coe w (f x)‖ ≤ Real.exp (-r) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q4 := fixed ℝ
      have q12 := primeFact p
      have q13 := FinEmb._proof_1 p
      have q14 := FinEmb._proof_2 p
      have q15 := FinEmb._proof_3 p
      let q20 := Arr (fixed K) (fixed K)
      let q47 := std (adelicCost K)
      have q79 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q77 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 r q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ r _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q76 := (fun (q8 : Reidx q1)
        (q9 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q8.run i)) => have q74 := (fun (q10 : Reidx q8.stage) (q11 : ∀ (i : ShelfModel.Sample) (v : FinEmb K p), ∃ x, ‖DFunLike.coe v x‖ = Real.exp (-q2 (q8.run (q10.run i)))) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed K) _ (fun i => K) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type K) :); have q17 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed K) _ (fun i => K) q16 (@Transfer.tr_std q10.stage Type K) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q69 := (fun (q19 : Obj.El q20)
        (q21 : Reidx q10.stage) (q22 : ShelfModel.Sample → K → K) (q23 : Rep q21.stage q19 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed K) _ (fun i => K)
        (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage Type K) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed K) _ (fun i => K) q24
        (@Transfer.tr_std q21.stage Type K) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q20 _ q19 _ q22 q25 q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed K) _ 0 _ (fun i => 0) q26
        (@Transfer.tr_std q21.stage K 0) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed K) (fixed K) q19 0) _ q27 :); have q29 := (Transfer.tr_eq _ _ (ieval q19 0) _ _ _ q28 (@Transfer.tr_std q21.stage K 0) :);
        have q67 := (fun (q30 : Hy K) (q31 : Reidx q21.stage) (q32 : ShelfModel.Sample → K) (q33 : Rep q31.stage q30 q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ q30 _ q32
        (@Transfer.Prog.models_empty q31.stage) q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qi1 p v q30) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (vn v q30) _ (fun i => ‖DFunLike.coe v
        (q32 i)‖) (@Transfer.Prog.models_empty q31.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q36 (@Transfer.tr_std q31.stage ℝ 1) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed K) _ (fun i => K) (@Transfer.Prog.models_empty q31.stage) (@Transfer.tr_std q31.stage Type K) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed K) _ (fun i => K) q39 (@Transfer.tr_std q31.stage Type K) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q20 _ q19 _
        (fun i => q22 (q31.run i)) q40 (Rep.reidx q23 q31) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed K) _ q30 _ q32 q41 q33 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed K)
        (fixed K) q19 q30) _ q42 :); let q44 := (ieval q19 q30 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ q44 _ (fun i => q22 (q31.run i) (q32 i)) (@Transfer.Prog.models_empty q31.stage) q43 :);
        have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q47 _ (fun i => adelicCost K) (@Transfer.Prog.models_empty q31.stage)
        (@Transfer.tr_std q31.stage ℝ (adelicCost K)) :); have q49 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q10) q21) q31 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ r _ (fun i => q2 (q8.run (q10.run (q21.run
        (q31.run i))))) q48 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q47 r) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q47 + r) _ (fun i => adelicCost K + q2
        (q8.run (q10.run (q21.run (q31.run i))))) q45 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q52 :);
        have q54 := (@instSubHy._proof_1 K qi1.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub q30 q44 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ q44 _ (fun i => q22 (q31.run i) (q32 i)) q34 q43 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (q30 - q44) _ (fun i => q32 i - q22 (q31.run i) (q32 i)) (@Transfer.Prog.models_empty q31.stage) (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q55) :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qi1 p v (q30 - q44)) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (vn v (q30 - q44)) _ (fun i => ‖DFunLike.coe v (q32 i - q22 (q31.run i)
        (q32 i))‖) (@Transfer.Prog.models_empty q31.stage) q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg r) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ r _ _
        (@Transfer.Prog.models_empty q31.stage) q49) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (-r) _ (fun i => -q2 (q8.run (q10.run (q21.run (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q59 :);
        have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (-r)) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hexp (-r)) _ (fun i => Real.exp (-q2 (q8.run (q10.run (q21.run (q31.run i)))))) q58 q61 :);
        have q63 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q62 :); have q64 := (Transfer.tr_and _ (elsewhere v q44 r) _ _ q63 (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ r _ _ q45 q49)) :);
        have q65 := (Transfer.tr_and (archBdd q44 (q47 + r)) _ _ _ q53 q64 :); (Transfer.tr_arrow _ _ _ _ q38 (Transfer.tr_and (hIntegral q44) _ _ _ q46 q65) :) :); have q68 := (Transfer.tr_all _ _ (fun x => vn v x ≤ 1 → hIntegral
        (ieval q19 x) ∧ archBdd (ieval q19 x) (q47 + r) ∧ vn v (x - ieval q19 x) ≤ hexp (-r) ∧ elsewhere v (ieval q19 x) r) (fun i x => ‖DFunLike.coe v x‖ ≤ 1 → IsIntegral ℤ (q22 i x) ∧ (∀ (v : Arch K), ‖DFunLike.coe v (q22 i x)‖ ≤ Real.exp
        (adelicCost K + q2 (q8.run (q10.run (q21.run i))))) ∧ ‖DFunLike.coe v (x - q22 i x)‖ ≤ Real.exp (-q2 (q8.run (q10.run (q21.run i)))) ∧ ∀ (w : FinEmb K p), VPlace.mk w ≠ VPlace.mk v → ‖DFunLike.coe w (q22 i x)‖ ≤ Real.exp (-q2
        (q8.run (q10.run (q21.run i))))) (@Transfer.tr_std q21.stage Type K) q67 :); (Transfer.tr_and _ _ _ _ q29 q68 :) :); have q70 := (@Transfer.tr_ex q10.stage q20 (fun i => K → K) (fun f =>
        ieval f 0 = 0 ∧ ∀ (x : Hy K), vn v x ≤ 1 → hIntegral (ieval f x) ∧ archBdd (ieval f x) (q47 + r) ∧ vn v (x - ieval f x) ≤ hexp (-r) ∧ elsewhere v (ieval f x) r) (fun i f => f 0 = 0 ∧ ∀ (x : K), ‖DFunLike.coe v x‖ ≤ 1 → IsIntegral ℤ
        (f x) ∧ (∀ (v : Arch K), ‖DFunLike.coe v (f x)‖ ≤ Real.exp (adelicCost K + q2 (q8.run (q10.run i)))) ∧ ‖DFunLike.coe v (x - f x)‖ ≤ Real.exp (-q2 (q8.run
        (q10.run i))) ∧ ∀ (w : FinEmb K p), VPlace.mk w ≠ VPlace.mk v → ‖DFunLike.coe w (f x)‖ ≤ Real.exp (-q2 (q8.run (q10.run i)))) q18 q69 :); have q72 := (fun (q71 : ShelfModel.Sample) => q0 _ (q9 (q10.run q71)) (q11 q71) :);
        (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q70 q72) :) :); (Transfer.dischargeProof _ _ _ he _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ r _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ r q2 q3 q8))) q74 :) :); (Transfer.dischargeProof _ _ _ hr _ q7 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q77 :)
      exact Transfer.doneClose _ _ q79); clear r hr he; intro r hr he)
  choose f h k using approx_at v r hr he
  exact ⟨f, h 0 rfl, k⟩

private theorem realized_aux {x : Hy K} {r : ℝˢ} (h : ∀ v : FinEmb K p, vn v x = hexp (-r)) :
    (Transfer.Prog.readProp ((_ : PUnit.{1}) × ℝ) (fun ρ => ∀ (v : FinEmb K p), ∃ x, ‖DFunLike.coe v x‖ = Real.exp (-(delta% ρ.2))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty r)) := by
  have e (v : Hy (FinEmb K p)) : (Transfer.Prog.readProp ((_ : (_ : (_ : PUnit.{1}) × FinEmb K p) × K) × ℝ) (fun ρ => ‖DFunLike.coe (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)‖ = Real.exp (-(delta% ρ.2))) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × FinEmb K p) × K) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × FinEmb K p) (fun ρ => K) (fixed K) (Transfer.Prog.push PUnit.{1} (fun ρ => FinEmb K p) (fixed
    (FinEmb K p)) Transfer.Prog.empty v) x) r)) := by
    obtain ⟨w,rfl⟩ := MW.StdFinite.surj v
    have hw := h w
    (suffices q0 : ∀ {x : K} {r : ℝ}, ‖DFunLike.coe w x‖ = Real.exp (-r) → ‖DFunLike.coe w x‖ = Real.exp (-r) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        have q15 := primeFact p
        have q16 := FinEmb._proof_1 p
        have q17 := FinEmb._proof_2 p
        have q18 := FinEmb._proof_3 p
        have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → K) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qi1 p w x) _ q6 :); have q26 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 r q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ q4
          (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg r) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-r) _ (fun i => -q4 i)
          (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (-r)) _ q10 :); have q12 := (Transfer.tr_eq _ _ (vn w x) (hexp (-r)) _ _ q7 q11 :); have q25 := (fun (q13 : Reidx q1)
          (q14 : ∀ (i : ShelfModel.Sample), ‖DFunLike.coe w (q2 (q13.run i))‖ = Real.exp (-q4 (q13.run i))) => have q19 := (Transfer.Prog.models_push _ (fun ρ => FinEmb K p) (fixed (FinEmb K p)) _ (std w) _ (fun i => w)
          (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage (FinEmb K p) w) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q2 (q13.run i)) q19 (Rep.reidx q3 q13) :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ (fun i => q4 (q13.run i)) q20 (Rep.reidx q5 q13) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ‖DFunLike.coe ρ.1.1.2 ρ.1.2‖ = Real.exp
          (-ρ.2)) _ _ q21 :); have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0 (q14 q23)) :); (Transfer.doneBase q13.stage _ q24 :) :); (Transfer.dischargeProof _ _ _ hw _ q12 q25 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q28 :)
        exact Transfer.doneClose _ _ q30); clear x r h hw; intro x r hw); exact hw
  (suffices q0 : ∀ {x : K} {r : ℝ}, (∀ (v : FinEmb K p), ‖DFunLike.coe v x‖ = Real.exp (-r)) → ∀ (v : FinEmb K p), ∃ x, ‖DFunLike.coe v x‖ = Real.exp (-r) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      have q13 := primeFact p
      have q14 := FinEmb._proof_1 p
      have q15 := FinEmb._proof_2 p
      have q16 := FinEmb._proof_3 p
      have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → K) (q3 : Rep q1 x q2) => have q27 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 r q4) => have q18 := (fun (q6 : Hy (FinEmb K p)) (q7 : Reidx q1)
        (q8 : ShelfModel.Sample → FinEmb K p) (q9 : Rep q7.stage q6 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => FinEmb K p) (fixed (FinEmb K p)) _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q2 (q7.run i)) q10 (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ (fun i => q4 (q7.run i)) q11
        (Rep.reidx q5 q7) :); (Transfer.Prog.tr_readProp _ (fun ρ => ‖DFunLike.coe ρ.1.1.2 ρ.1.2‖ = Real.exp (-ρ.2)) _ _ q12 :) :); have q19 := (@Transfer.tr_all q1 (fixed (FinEmb K p)) (fun i => FinEmb K p) (fun v => Transfer.Prog.readProp
        ((_ : (_ : (_ : PUnit.{1}) × FinEmb K p) × K) × ℝ) (fun ρ => ‖DFunLike.coe ρ.1.1.2 ρ.1.2‖ = Real.exp (-ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × FinEmb K p) × K) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × FinEmb K p) (fun ρ => K) (fixed K) (Transfer.Prog.push PUnit.{1} (fun ρ => FinEmb K p) (fixed (FinEmb K p)) Transfer.Prog.empty v) x) r)) (fun i v => ‖DFunLike.coe v (q2 i)‖ = Real.exp (-q4 i))
        (@Transfer.tr_std q1 Type (FinEmb K p)) q18 :); have q26 := (fun (q20 : Reidx q1) (q21 : ∀ (i : ShelfModel.Sample) (v : FinEmb K p), ‖DFunLike.coe v (q2 (q20.run i))‖ = Real.exp (-q4 (q20.run i))) =>
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ (fun i => q4 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q5 q20) :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (v : FinEmb K p), ∃ x, ‖DFunLike.coe v x‖ = Real.exp (-ρ.2)) _ _ q23 :); have q25 := (Transfer.finish _ _ q24 (fun (q22 : ShelfModel.Sample) => q0 (q21 q22)) :); (Transfer.doneBase q20.stage _ q25 :) :);
        (Transfer.dischargeProof _ _ _ e _ q19 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q29 :)
      exact Transfer.doneClose _ _ q31); clear x r h e; intro x r e)
  exact fun v => ⟨x,e v⟩

variable {v : FinEmb K p} {d : ℝ}

/-- Bounded representative of a digit at one place, zero at the other places. -/
theorem Local.crt (h : A.Local v) (n : ℕˢ) [Fits S n] (hd : 0 ≤ d) :
    ∃ B : Op S K G, B.Like A ∧ B.Good n ∧ B.cost n ≤ d ∧
      (A-B).DivAt n v d ∧
      ∀ w : FinEmb K p, VPlace.mk w ≠ VPlace.mk v → B.DivAt n w d := by
  have hn := Fits.large S (n := n)
  obtain ⟨f,hf,ha⟩ := approx_at_h v (qLog n p d) (qLog_nonneg hn p hd)
    (realized_aux (vn_qScalar n p d))
  obtain ⟨B,he⟩ := coeff_map A f hf
  have hl := like_of_map hf he
  have k := fun i j g => ha _ (integralAt_iff.mp h.integral i j g)
  simp only [←he] at k
  have hb := bdd_iff.mpr (fun i j g => (k i j g).2.1)
  obtain ⟨hg,hc⟩ := hb.good (hl.supp h.supp) (integral_iff.mpr (fun i j g => (k i j g).1))
    (by simpa [add_div] using (st_std_div hn (adelicCost K)).add (qLog_hasSt hn p d)) hd
  refine ⟨B,hl,hg,hc,divAt_iff.mpr ?_,fun w hw => divAt_iff.mpr ?_⟩
  · intro i j g
    rw [coeff_sub]
    exact (k i j g).2.2.1
  · intro i j g
    have e := (k i j g).2.2.2
    (suffices q0 : ∀ {S : Type} (B : Matrix S S (MonoidAlgebra K G)) (i j : S) (g : G) (capture : ℝ), (∀ (w : FinEmb K p), VPlace.mk w ≠ VPlace.mk v → ‖DFunLike.coe w (DFunLike.coe (B i j).coeff g)‖ ≤ Real.exp (-capture)) → ‖DFunLike.coe w
       (DFunLike.coe (B i j).coeff g)‖ ≤ Real.exp (-capture) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ _ _ _
        let q20 := qLog n p d
        have q29 := primeFact p
        have q30 := FinEmb._proof_1 p
        have q31 := FinEmb._proof_2 p
        have q32 := FinEmb._proof_3 p
        let q47 := -q20
        have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
          (MonoidAlgebra K G)) _ _ q5 :); have q66 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage B q8) => have q64 := (fun (q10 : Reidx q7.stage)
          (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : Rep q10.stage i q11) => have q62 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run (q13.run i)))) (q15 : Rep q13.stage j q14) =>
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q13) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ B _ (fun i => q8 (q10.run (q13.run i))) q21 (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q8 q9 q10) q13) :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q11 (q13.run i)) q22 (Rep.reidx q12 q13) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q14 q23 q15 :); have q60 := (fun
          (q16 : ShelfModel.Sample → G) (q17 : Rep q13.stage g q16) => have q25 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q16 q24 q17 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
          (@coeff._proof_1 S K G qi1 B i j g) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (coeff B i j g) _ (fun i => DFunLike.coe (q8 (q10.run (q13.run i)) (q11 (q13.run i)) (q14 i)).coeff (q16 i))
          (@Transfer.Prog.models_empty q13.stage) q26 :); have q58 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q13.stage q20 q18) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q20 _ q18 q27 q19 :);
          have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (w : FinEmb K p), VPlace.mk w ≠ VPlace.mk v → ‖DFunLike.coe w ρ.1.2‖ ≤ Real.exp (-ρ.2)) _ _ q28 :); have q57 := (fun (q34 : Reidx q13.stage) (q35 : ∀ (i : ShelfModel.Sample)
          (w : FinEmb K p), VPlace.mk w ≠ VPlace.mk v → ‖DFunLike.coe w (DFunLike.coe (q8 (q10.run (q13.run (q34.run i))) (q11 (q13.run (q34.run i))) (q14 (q34.run i))).coeff (q16 (q34.run i)))‖ ≤ Real.exp (-q18 (q34.run i))) =>
          have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q13) q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q10.run (q13.run (q34.run i)))))
          (@Transfer.Prog.models_empty q34.stage) q36 :); have q38 := (Rep.reidx (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q8 q9 q10) q13) q34 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
          (opObj S K G) _ B _ (fun i => q8 (q10.run (q13.run (q34.run i)))) q37 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q11 (q13.run (q34.run i))) q39 (Rep.reidx (Rep.reidx q12 q13) q34) :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ (fun i => q14 (q34.run i)) q40 (Rep.reidx q15 q34) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ (fun i => q16 (q34.run i)) q41
          (Rep.reidx q17 q34) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 B i j g) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (coeff B i j g) _ (fun i => DFunLike.coe (q8
          (q10.run (q13.run (q34.run i))) (q11 (q13.run (q34.run i))) (q14 (q34.run i))).coeff (q16 (q34.run i))) (@Transfer.Prog.models_empty q34.stage) q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qi1 p w
          (coeff B i j g)) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (vn w (coeff B i j g)) _ (fun i => ‖DFunLike.coe w (DFunLike.coe (q8 (q10.run (q13.run (q34.run i))) (q11 (q13.run (q34.run i))) (q14
          (q34.run i))).coeff (q16 (q34.run i)))‖) (@Transfer.Prog.models_empty q34.stage) q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q20 _ (fun i => q18 (q34.run i)) (@Transfer.Prog.models_empty q34.stage)
          (Rep.reidx q19 q34) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q20) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q47 _ (fun i => -q18 (q34.run i))
          (@Transfer.Prog.models_empty q34.stage) q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q47) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp q47) _ (fun i => Real.exp (-q18
          (q34.run i))) q46 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => q0 _ _ _ _ _ (q35 q54) :); (Transfer.doneBase q34.stage _
          (Transfer.finish _ _ q53 q55) :) :); (Transfer.dischargeProof _ _ _ e _ q33 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℝ) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q13.stage Type G) q60 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q62 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q64 :) :); (Transfer.discharge _ _
          (opObj S K G) _ _ q6 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q67 :)
        exact Transfer.doneClose _ _ q69); rename_i qc2 _ qc0; clear S qc2 A crt h qc0 B he hl k hb hg hc i j g e; intro S B i j g capture e)
    exact e w hw

theorem divAt_sum {n : ℕˢ} {ι : Type*} {s : Finset ι} {f : ι → Op S K G}
    (h : ∀ i ∈ s, (f i).DivAt n v d) : (∑ i ∈ s, f i).DivAt n v d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]; exact h.1.add (ih h.2)

theorem crt (h : ∀ v : FinEmb K p, A.Local v) (n : ℕˢ) [Fits S n] (hd : 0 ≤ d) :
    ∃ B : Op S K G, B.Like A ∧ B.Good n ∧ B.cost n ≤ d ∧
      ∀ v : FinEmb K p, (A-B).DivAt n v d := by
  choose B hl hg hc he hz using fun u : VPlace K p => (h u.rep).crt n hd
  refine ⟨∑ u, B u, like_sum (fun _ _ => hl _), good_sum (fun _ _ => hg _),
    cost_sum_le (fun _ _ => hg _) hd (fun _ _ => hc _), fun v => ?_⟩
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ (VPlace.mk v)), ←sub_sub]
  refine ((he (VPlace.mk v)).congr (VPlace.mk_rep _)).sub (divAt_sum ?_)
  intro u hu
  refine hz u v ?_
  rw [VPlace.mk_rep]
  exact Ne.symm (Finset.mem_erase.mp hu).1

theorem crt_one (v : FinEmb K p) (n : ℕˢ) [Fits S n] (hd : 0 ≤ d) :
    ∃ B : Op S K G, B.Scalar ∧ B.Good n ∧ B.cost n ≤ d ∧
      (1-B).DivAt n v d ∧
      ∀ w : FinEmb K p, VPlace.mk w ≠ VPlace.mk v → B.DivAt n w d := by
  obtain ⟨B,hl,h⟩ := ((good_one (n := n) (S := S) (G := G)).local v).crt n hd
  exact ⟨B, hl.scalar scalar_one', h⟩

private theorem small_finite (v : FinEmb K p) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ v : FinEmb K p, ∃ x, ‖v x‖ = Real.exp (-r)) :
    ∃ x : K, x ≠ 0 ∧ IsIntegral ℤ x ∧
      (∀ w : Arch K, ‖w x‖ ≤ Real.exp (adelicCost K + (VPlace.mk v).weight * r)) ∧
      ‖v x‖ ≤ Real.exp (-r) := by
  obtain ⟨x,hx,hi,ha,h⟩ := Approx.approx (fun u => if u = VPlace.mk v then r else 0)
    (fun _ => 0) (adelicCost K + (VPlace.mk v).weight * r)
    (fun _ => by split <;> simp [hr])
    (by intro w; split; exact he w; exact ⟨1, by simp⟩)
    (by simp)
    (by simp)
  exact ⟨x,hx,hi,ha,by simpa using h v⟩

theorem small_scalar (v : FinEmb K p) (n : ℕˢ) [Fits S n] [Nonempty S] (hd : 0 ≤ d) :
    ∃ B : Op S K G, B ≠ 0 ∧ B.Scalar ∧ B.Good n ∧
      B.cost n ≤ (VPlace.mk v).weight * d ∧ B.DivAt n v d := by
  have hn := Fits.large S (n := n)
  have hr := qLog_nonneg hn p hd
  have he := realized_aux (vn_qScalar (K := K) n p d)
  obtain ⟨x,hx,hi,ha,h⟩ : ∃ x : Hy K, x ≠ 0 ∧ hIntegral x ∧
      archBdd x (std (adelicCost K) + std (VPlace.mk v).weight * qLog n p d) ∧
      vn v x ≤ hexp (-qLog n p d) := by
    (suffices q0 : ∀ (capture : ℝ), 0 ≤ capture → (∀ (v : FinEmb K p), ∃ x, ‖DFunLike.coe v x‖ = Real.exp (-capture)) → ∃ x, ¬x = 0 ∧ IsIntegral ℤ x ∧ (∀ (v_1 : Arch K), ‖DFunLike.coe v_1 x‖ ≤ Real.exp (adelicCost K + VPlace.weight
       (VPlace.mk v) * capture)) ∧ ‖DFunLike.coe v x‖ ≤ Real.exp (-capture) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ _ qi2 _ _
        let q4 := fixed ℝ
        let q5 := qLog n p d
        have q13 := primeFact p
        have q14 := FinEmb._proof_1 p
        have q15 := FinEmb._proof_2 p
        have q16 := FinEmb._proof_3 p
        let q24 := VPlace.weight (VPlace.mk v)
        let q25 := std q24 * q5
        have q26 := @instAddHy._proof_1 ℝ Real.instAdd (std (adelicCost K)) q25
        let q32 := std (adelicCost K) + q25
        let q37 := -q5
        have q56 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q54 := (fun (q2 : ShelfModel.Sample → ℝ)
          (q3 : Rep q1 q5 q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ q2 q6 q3 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q53 := (fun (q9 : Reidx q1)
          (q10 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q9.run i)) => have q51 := (fun (q11 : Reidx q9.stage) (q12 : ∀ (i : ShelfModel.Sample) (v : FinEmb K p), ∃ x, ‖DFunLike.coe v x‖ = Real.exp (-q2 (q9.run (q11.run i)))) => have q46 := (fun
          (q17 : Hy K) (q18 : Reidx q11.stage) (q19 : ShelfModel.Sample → K) (q20 : Rep q18.stage q17 q19) => have q21 := (Transfer.tr_eq _ _ _ _ _ _ q20 (@Transfer.tr_std q18.stage K 0) :); have q22 := (Transfer.Prog.models_push _
          (fun ρ => K) (fixed K) _ q17 _ q19 (@Transfer.Prog.models_empty q18.stage) q20 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (std
          (adelicCost K)) _ (fun i => adelicCost K) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℝ (adelicCost K)) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (std q24) _ (fun i => q24)
          (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℝ q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q2 (q9.run (q11.run (q18.run i)))) q28 (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q9) q11) q18) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (std q24) q5) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q25 _ (fun i => q24 * q2 (q9.run
          (q11.run (q18.run i)))) q27 q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q32 _ (fun i => adelicCost K + q24 * q2 (q9.run (q11.run (q18.run i)))) q22 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q31) :);
          have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qi1 p v q17) _ q22 :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (vn v q17) _ (fun i => ‖DFunLike.coe v (q19 i)‖) (@Transfer.Prog.models_empty q18.stage) q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i =>
          q2 (q9.run (q11.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q11) q18) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q5) _ q38 :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q37 _ (fun i => -q2 (q9.run (q11.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
          (hexp._proof_1 q37) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hexp q37) _ (fun i => Real.exp (-q2 (q9.run (q11.run (q18.run i))))) q36 q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q42 :); have q44 := (Transfer.tr_and (hIntegral q17) _ _ _ q23 (Transfer.tr_and (archBdd q17 q32) _ _ _ q34 q43) :); (Transfer.tr_and _ _ _ _ (Transfer.tr_not _ _ q21) q44 :) :); have q47 := (Transfer.tr_ex _ _
          (fun x => x ≠ 0 ∧ hIntegral x ∧ archBdd x q32 ∧ vn v x ≤ hexp q37) (fun i x => ¬x = 0 ∧ IsIntegral ℤ x ∧ (∀ (v : Arch K), ‖DFunLike.coe v x‖ ≤ Real.exp (adelicCost K + q24 * q2 (q9.run
          (q11.run i)))) ∧ ‖DFunLike.coe v x‖ ≤ Real.exp (-q2 (q9.run (q11.run i)))) (@Transfer.tr_std q11.stage Type K) q46 :); have q49 := (fun (q48 : ShelfModel.Sample) => q0 _ (q10 (q11.run q48)) (q12 q48) :);
          (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q47 q49) :) :); (Transfer.dischargeProof _ _ _ he _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 q4 _ q5 q2 q3 q9))) q51 :) :); (Transfer.dischargeProof _ _ _ hr _ q8 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q54 :)
        exact Transfer.doneClose _ _ q56); clear hr he; intro capture hr he)
    exact small_finite v _ hr he
  refine ⟨scalar x, scalar_ne_zero hx, scalar_scalar _, ?_⟩
  have st : HasSt ((std (adelicCost K) + std (VPlace.mk v).weight * qLog n p d) / n)
      ((VPlace.mk v).weight * d) := by
    rw [add_div, mul_div_assoc]
    simpa using (st_std_div hn (adelicCost K)).add
      ((HasSt.of_std (VPlace.mk v).weight).mul (qLog_hasSt hn p d))
  obtain ⟨hg,hc⟩ := (bdd_scalar (S := S) (G := G) ha).good (pure_scalar _).supp
    (integral_scalar hi) st (mul_nonneg (VPlace.weight_pos _).le hd)
  exact ⟨hg,hc,scalar_divAt_iff.mpr h⟩

end OAI.NumberTheory.ShaFiniteness.Op
