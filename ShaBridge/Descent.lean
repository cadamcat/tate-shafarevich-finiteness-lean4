/-
Moving a number field to `Type`: every number field is isomorphic to one in universe `0`, and an isomorphism of
fields induces an isomorphism of algebraic closures and of absolute Galois groups.
-/
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot
import ShaBridge.Galois

noncomputable section

namespace ShaBridge

open Field

universe u w

/-- Every number field is ring-isomorphic to a number field in `Type`. -/
theorem exists_ringEquiv_numberField_type (K : Type u) [Field K] [NumberField K] :
    ∃ (K0 : Type) (_ : Field K0) (_ : NumberField K0), Nonempty (K ≃+* K0) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have : Fact (Irreducible (minpoly ℚ α)) := ⟨minpoly.irreducible hint⟩
  have e : AdjoinRoot (minpoly ℚ α) ≃ₐ[ℚ] K :=
    (IntermediateField.adjoinRootEquivAdjoin ℚ hint).trans
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  have : FiniteDimensional ℚ (AdjoinRoot (minpoly ℚ α)) :=
    (AdjoinRoot.powerBasis (minpoly.ne_zero hint)).finite
  exact ⟨AdjoinRoot (minpoly ℚ α), inferInstance, NumberField.mk, ⟨e.symm.toRingEquiv⟩⟩

section Conj

variable {K : Type u} [Field K] {K0 : Type w} [Field K0] (e : K ≃+* K0)

/-- An isomorphism of algebraic closures over `e`. -/
def closureEquiv : AlgebraicClosure K ≃+* AlgebraicClosure K0 :=
  IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure K0) e

lemma closureEquiv_algebraMap (x : K) :
    closureEquiv e (algebraMap K _ x) = algebraMap K0 _ (e x) :=
  IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure K) (AlgebraicClosure K0) e x

lemma closureEquiv_symm_algebraMap (y : K0) :
    (closureEquiv e).symm (algebraMap K0 _ y) = algebraMap K _ (e.symm y) := by
  rw [RingEquiv.symm_apply_eq, closureEquiv_algebraMap, RingEquiv.apply_symm_apply]

/-- Transport of an automorphism of `AlgebraicClosure K0` over `K0` to one of `AlgebraicClosure K` over `K`. -/
def conjAut (σ : absoluteGaloisGroup K0) : absoluteGaloisGroup K :=
  AlgEquiv.ofRingEquiv (f := (closureEquiv e).trans (σ.toRingEquiv.trans (closureEquiv e).symm))
    (fun x => by
      change (closureEquiv e).symm (σ.toAlgHom (closureEquiv e (algebraMap K _ x))) = _
      rw [closureEquiv_algebraMap, AlgHom.commutes σ.toAlgHom, closureEquiv_symm_algebraMap,
        RingEquiv.symm_apply_apply])

lemma closureEquiv_conjAut (σ : absoluteGaloisGroup K0) (x : AlgebraicClosure K) :
    closureEquiv e ((conjAut e σ).toAlgHom x) = σ.toAlgHom (closureEquiv e x) :=
  RingEquiv.apply_symm_apply _ _

/-- Conjugation by `closureEquiv e`, as a homomorphism of absolute Galois groups. -/
def conjHom : absoluteGaloisGroup K0 →* absoluteGaloisGroup K where
  toFun := conjAut e
  map_one' := by
    apply AlgEquiv.ext
    intro x
    apply (closureEquiv e).injective
    exact closureEquiv_conjAut e 1 x
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro x
    apply (closureEquiv e).injective
    change closureEquiv e ((conjAut e (σ * τ)).toAlgHom x) =
      closureEquiv e ((conjAut e σ).toAlgHom ((conjAut e τ).toAlgHom x))
    rw [closureEquiv_conjAut, closureEquiv_conjAut, closureEquiv_conjAut]
    rfl

lemma conjHom_spec (σ : absoluteGaloisGroup K0) (x : AlgebraicClosure K) :
    closureEquiv e ((conjHom e σ).toAlgHom x) = σ.toAlgHom (closureEquiv e x) :=
  closureEquiv_conjAut e σ x

lemma continuous_conjHom : Continuous (conjHom e) :=
  continuous_of_spec (closureEquiv e : AlgebraicClosure K →+* AlgebraicClosure K0) (conjHom e)
    (conjHom_spec e)

lemma conjHom_surjective : Function.Surjective (conjHom e) := by
  intro τ
  let σ : absoluteGaloisGroup K0 :=
    AlgEquiv.ofRingEquiv (f := (closureEquiv e).symm.trans (τ.toRingEquiv.trans (closureEquiv e)))
      (fun y => by
        change closureEquiv e (τ.toAlgHom ((closureEquiv e).symm (algebraMap K0 _ y))) = _
        rw [closureEquiv_symm_algebraMap, AlgHom.commutes τ.toAlgHom, closureEquiv_algebraMap,
          RingEquiv.apply_symm_apply])
  refine ⟨σ, ?_⟩
  apply AlgEquiv.ext
  intro x
  apply (closureEquiv e).injective
  change closureEquiv e ((conjHom e σ).toAlgHom x) = closureEquiv e (τ.toAlgHom x)
  rw [conjHom_spec]
  change closureEquiv e (τ.toAlgHom ((closureEquiv e).symm (closureEquiv e x))) = _
  rw [RingEquiv.symm_apply_apply]

end Conj

end ShaBridge
