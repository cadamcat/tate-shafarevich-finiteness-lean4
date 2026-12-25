-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.FS.BranchAPI
public import OAI.NumberTheory.ShaFiniteness.Op.Division

/-! Gate-supported, locally integral rational branch operators. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Script

open OAI.NumberTheory.RankCircuits NSA

variable {D : Script} {q : Nat.Primes} {u : FinEmb D.K q}
  {H : Subgroup Gate} {A B : D.Bop}

def Bop.Safe (A : D.Bop) (H : Subgroup Gate) : Prop :=
  ∀ σ, (A σ).Supported H

/-- Specializable at a horizontal place, also with modifications adapted to H. -/
structure Bop.Valid (A : D.Bop) (u : FinEmb D.K q) (H : Subgroup Gate) : Prop where
  rat : A.Rat
  integral : A.IntegralAt u
  safe : A.Safe H

namespace Bop

lemma safe_top (A : D.Bop) : A.Safe ⊤ := by
  intro σ
  change (A σ).Supported Set.univ
  (suffices q0 : ∀ (capture : Type) (capture_1 : Matrix capture capture (MonoidAlgebra D.K Gate)) (i j : capture) (g : Gate), DFunLike.coe (capture_1 i j).coeff g ≠ 0 → g ∈ Set.univ from (by
      set_option backward.isDefEq.respectTransparency false in
      have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra D.K Gate)) _ _ q5 :); have q16 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra D.K Gate)) (q9 : Rep q7.stage (A σ) q8) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj D.S D.K Gate) _ (A σ) _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : Gate), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ Set.univ) _ _ q11 :);
        have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2 (q7.run q13)) (q8 q13) :); have q15 := (Transfer.finish (Op.Supported (A σ) Set.univ) _ q12 q14 :); (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.discharge _ _
        (opObj D.S D.K Gate) _ _ q6 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q18 :)
      exact Transfer.doneClose _ _ q20); intro capture capture); simp

lemma Pure.safe (h : A.Pure) (H) : A.Safe H :=
  fun σ => Op.Supported.mono (h σ) (Set.singleton_subset_iff.mpr H.one_mem)

lemma Safe.mul (a : A.Safe H) (b : B.Safe H) : (A*B).Safe H := by
  intro σ
  apply ((a σ).mul (b σ)).mono
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact H.mul_mem hx hy

lemma Safe.add (a : A.Safe H) (b : B.Safe H) : (A+B).Safe H :=
  fun σ => (a σ).add (b σ)

lemma Safe.sub (a : A.Safe H) (b : B.Safe H) : (A-B).Safe H :=
  fun σ => (a σ).sub (b σ)


lemma Valid.add (a : A.Valid u H) (b : B.Valid u H) : (A+B).Valid u H :=
  ⟨a.rat.add b.rat, fun σ => (a.integral σ).add (b.integral σ), a.safe.add b.safe⟩

lemma Valid.mul (a : A.Valid u H) (b : B.Valid u H) : (A*B).Valid u H :=
  ⟨a.rat.mul b.rat, fun σ => (a.integral σ).mul (b.integral σ), a.safe.mul b.safe⟩

lemma Valid.sub (a : A.Valid u H) (b : B.Valid u H) : (A-B).Valid u H :=
  ⟨a.rat.sub b.rat, fun σ => (a.integral σ).sub (b.integral σ), a.safe.sub b.safe⟩

lemma Good.valid (a : A.Good) (h : A.Safe H) (u : FinEmb D.K q) : A.Valid u H :=
  ⟨a.rat,a.integralAt u,h⟩

lemma Valid.zero : (0 : D.Bop).Valid u H :=
  Good.valid (fun _ => Op.good_zero) (Pure.safe (fun _ => Op.pure_zero) _) _

lemma Valid.one : (1 : D.Bop).Valid u H :=
  Good.valid (fun _ => Op.good_one) (Pure.safe (fun _ => Op.pure_one) _) _

lemma Valid.sum {ι : Type*} (s : Finset ι) {f : ι → D.Bop}
    (h : ∀ i ∈ s, (f i).Valid u H) : (∑ i ∈ s, f i).Valid u H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Valid.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)


variable {d : ℝ}

lemma DivAt.mul_left (a : A.DivAt u d) (b : B.IntegralAt u) : (B*A).DivAt u d :=
  fun σ => (a σ).mul_left (b σ)

lemma DivAt.mul_right (a : A.DivAt u d) (b : B.IntegralAt u) : (A*B).DivAt u d :=
  fun σ => (a σ).mul_right (b σ)

lemma DivAt.sum {ι : Type*} (s : Finset ι) {f : ι → D.Bop}
    (h : ∀ i ∈ s, (f i).DivAt u d) : (∑ i ∈ s, f i).DivAt u d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact fun _ => Op.divAt_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact fun σ => (h.1 σ).add (ih h.2 σ)

lemma Valid.scale (a : A.Valid u H) (b : A.DivAt u d) :
    (D.lift (D.pow q (-d)) * A).Valid u H :=
  ⟨(D.rat_lift (D.rat_pow ..)).mul a.rat, b,
    (Pure.safe (fun _ => (D.scalar_pow ..).pure) H).mul a.safe⟩

end Bop

lemma valid_vert {A : D.R} (a : A.Good D.n) (p : A.Pure) : (D.lift A).Valid u H :=
  (D.good_lift a).valid (Bop.Pure.safe (fun _ => p) H) u

lemma valid_mask (f : IPred D.S) : (D.lift (Op.mask f)).Valid u H :=
  valid_vert (Op.good_mask _) (Op.pure_mask _)

end OAI.NumberTheory.ShaFiniteness.Script
