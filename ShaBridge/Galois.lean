/-
Embeddings of algebraic closures and restriction of Galois elements, with the fields in different universes.

The local argument follows `local_coboundary` in openai/math `lean/OAI/NumberTheory/ShaCohomology.lean`
(Apache 2.0); there the third field had to share the universe of the first two, because
`Field.absoluteGaloisGroup.map` needs that. Here the restriction along `b : L →+* M` is replaced by an explicit
conjugation argument (`exists_res`), so `M` may live in another universe.
-/
import FtpEvalBench.Sun_TateShafarevich
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Normal.Basic
import ShaBridge.Cocycle

noncomputable section

namespace ShaBridge

open CategoryTheory TopRep ContinuousCohomology Field Filter Topology

universe u v w

/-- Apply an element of an absolute Galois group to the algebraic closure. -/
local instance instCoeFunAbsGal {K : Type*} [Field K] :
    CoeFun (absoluteGaloisGroup K) (fun _ => AlgebraicClosure K → AlgebraicClosure K) :=
  ⟨fun g => g.toAlgHom⟩

section Embeddings

variable {K : Type u} [Field K]

/-- Two embeddings of `AlgebraicClosure K` that agree on `K` differ by an element of the absolute Galois group.
The target may lie in any universe. -/
lemma conj {L : Type w} [Field L] (i j : AlgebraicClosure K →+* L)
    (h : ∀ x : K, i (algebraMap K _ x) = j (algebraMap K _ x)) :
    ∃ τ : absoluteGaloisGroup K, ∀ x, i (τ x) = j x := by
  let := i.toAlgebra
  let : Algebra K L := (i.comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) L := .of_algebraMap_eq fun _ => rfl
  let e : AlgebraicClosure K →ₐ[K] L := { j with commutes' := fun x => (h x).symm }
  exact ⟨e.restrictNormal' (AlgebraicClosure K), e.restrictNormal_commutes _⟩

/-- The embedding of algebraic closures induced by `f`, as chosen by Mathlib's `absoluteGaloisGroup.map`.
The two fields may lie in different universes. -/
def lift {L : Type v} [Field L] (f : K →+* L) : AlgebraicClosure K →+* AlgebraicClosure L :=
  letI := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom

lemma lift_base {L : Type v} [Field L] (f : K →+* L) (x : K) :
    lift f (algebraMap K _ x) = algebraMap L _ (f x) := by
  let := f.toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).commutes x

lemma lift_action {L : Type u} [Field L] (f : K →+* L) (g : absoluteGaloisGroup L)
    (x : AlgebraicClosure K) :
    lift f (absoluteGaloisGroup.map f g x) = g (lift f x) := by
  let := f.toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let := i.toAlgebra
  exact (g.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) x

/-- Restriction of a Galois element along an embedding of algebraic closures over `b : K →+* M`. -/
lemma exists_res {M : Type w} [Field M] (b : K →+* M) (β : AlgebraicClosure K →+* AlgebraicClosure M)
    (hβ : ∀ x : K, β (algebraMap K _ x) = algebraMap M _ (b x)) (g : absoluteGaloisGroup M) :
    ∃ s : absoluteGaloisGroup K, ∀ y, β (s y) = g (β y) := by
  refine conj β ((g.toAlgHom : AlgebraicClosure M →+* AlgebraicClosure M).comp β) fun x => ?_
  change β (algebraMap K _ x) = g.toAlgHom (β (algebraMap K _ x))
  rw [hβ, AlgHom.commutes]

end Embeddings

section Continuity

variable {K : Type u} [Field K] {K' : Type w} [Field K']

omit [Field K'] in
lemma fixes_eventually (x : AlgebraicClosure K) :
    ∀ᶠ σ : absoluteGaloisGroup K in 𝓝 1, σ x = x := by
  refine (krullTopology_mem_nhds_one_iff ..).2
    ⟨IntermediateField.adjoin K {x},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x), ?_⟩
  exact fun _ h => (IntermediateField.mem_fixingSubgroup_iff ..).mp h x
    (IntermediateField.mem_adjoin_simple_self K x)

/-- A homomorphism of absolute Galois groups compatible with an embedding of algebraic closures is continuous. -/
lemma continuous_of_spec (i : AlgebraicClosure K →+* AlgebraicClosure K')
    (r : absoluteGaloisGroup K' →* absoluteGaloisGroup K) (hr : ∀ g x, i (r g x) = g (i x)) :
    Continuous r := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨L, hfin, h⟩ := (krullTopology_mem_nhds_one_iff ..).1 hs
  let b := Module.finBasis K L
  have hb : ∀ᶠ σ : absoluteGaloisGroup K' in 𝓝 1, ∀ j, σ (i (b j)) = i (b j) :=
    eventually_all.2 fun _ => fixes_eventually _
  change ∀ᶠ σ in 𝓝 1, r σ ∈ s
  filter_upwards [hb] with σ hσ
  have eq : ((r σ).toAlgHom.comp L.val).toLinearMap = L.val.toLinearMap :=
    b.ext fun j => i.injective ((hr σ (b j)).trans (hσ j))
  exact h ((L.mem_fixingSubgroup_iff _).2 fun x hx => DFunLike.congr_fun eq ⟨x, hx⟩)

end Continuity

section Local

variable {K L : Type u} [Field K] [Field L] {M : Type w} [Field M]

/-- If a class restricts to zero along `f : K →+* L`, then its cocycle restricted along any `r` compatible with an
embedding `i : K̄ → M̄` over `K → L → M` is a coboundary. `M` may lie in another universe. -/
lemma local_coboundary {A : TopRep ℤ (absoluteGaloisGroup K)}
    (x : continuousCohomology 1 A) (f : K →+* L)
    (hx : (ContinuousCohomology.map (absoluteGaloisGroup.map f) (𝟙 _) (X := A) 1).hom x = 0)
    (b : L →+* M) (i : AlgebraicClosure K →+* AlgebraicClosure M)
    (hi : ∀ u : K, i (algebraMap K _ u) = algebraMap M _ (b (f u)))
    (r : absoluteGaloisGroup M → absoluteGaloisGroup K)
    (hr : ∀ g u, i (r g u) = g (i u)) :
    ∃ Q : A, ∀ g, eval (rep x) (r g) = A.ρ (r g) Q - Q := by
  obtain ⟨P, hP⟩ := local_zero x (absoluteGaloisGroup.map f) hx
  obtain ⟨τ, hτ⟩ := conj i ((lift b).comp (lift f)) (fun u => by
    rw [RingHom.comp_apply, lift_base, lift_base, hi])
  refine ⟨A.ρ τ P - eval (rep x) τ, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_res b (lift b) (lift_base b) g
  let s := absoluteGaloisGroup.map f σ
  have he : r g * τ = τ * s := by
    apply AlgEquiv.ext
    intro u
    apply i.injective
    change i (r g (τ u)) = i (τ (absoluteGaloisGroup.map f σ u))
    rw [hr, hτ, hτ, RingHom.comp_apply, RingHom.comp_apply, lift_action, hσ]
  have hc := congrArg (eval (rep x)) he
  rw [crossed, crossed, show eval (rep x) s = _ from hP σ, map_sub] at hc
  rw [map_sub, ← mul_apply_eq_comp, ← map_mul, he, map_mul, mul_apply_eq_comp]
  exact (eq_sub_of_add_eq hc).trans (by abel)

end Local

end ShaBridge
