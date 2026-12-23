/-
Places of a number field `K0` and the corresponding places of a subfield `K` (here: `K` is isomorphic to `K0`),
with the comparison maps of completions. `K` and `K0` may lie in different universes.

`finiteCompletionMap` and `finiteCompletionMap_coe` are copied from openai/math
`lean/OAI/NumberTheory/Adeles/LocalCompletions.lean` (Apache 2.0), which is not part of the build.
-/
import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.RamificationInertia.Valuation

noncomputable section

namespace ShaBridge

open NumberField IsDedekindDomain HeightOneSpectrum

universe u w

section Finite

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal]

/-- Extension of the field embedding to the completions at `w | v`. -/
def finiteCompletionMap : v.adicCompletion F →+* w.adicCompletion E :=
  ((adicCompletion.equiv E w).symm.toRingHom.comp
    (UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation E)))
      (uniformContinuous_algebraMap_liesOver (K := F) (L := E) v w).continuous)).comp
        (adicCompletion.equiv F v).toRingHom

theorem finiteCompletionMap_coe (x : F) :
    finiteCompletionMap v w (x : v.adicCompletion F) =
      (algebraMap F E x : w.adicCompletion E) := by
  apply adicCompletion.ext
  change UniformSpace.Completion.mapRingHom
    (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation E))) _
      ((WithVal.equiv (v.valuation F)).symm x : UniformSpace.Completion _) = _
  rw [UniformSpace.Completion.mapRingHom_coe]
  rfl

end Finite

variable {K : Type u} [Field K] [NumberField K] {K0 : Type w} [Field K0] [NumberField K0] [Algebra K K0]

/-- The infinite place of `K` under an infinite place of `K0`. -/
abbrev infUnder (w0 : InfinitePlace K0) : InfinitePlace K := w0.comap (algebraMap K K0)

instance (w0 : InfinitePlace K0) : w0.LiesOver (infUnder (K := K) w0) := ⟨rfl⟩

/-- Comparison of completions at an infinite place. -/
def infMap (w0 : InfinitePlace K0) : (infUnder (K := K) w0).Completion →+* w0.Completion :=
  NumberField.LiesOver.completionMap

omit [NumberField K] [NumberField K0] in
lemma infMap_algebraMap (w0 : InfinitePlace K0) (x : K) :
    infMap w0 (algebraMap K (infUnder (K := K) w0).Completion x) =
      algebraMap K0 w0.Completion (algebraMap K K0 x) := by
  open scoped NumberField.LiesOver in
  have h := IsScalarTower.algebraMap_apply K (infUnder (K := K) w0).Completion w0.Completion x
  rw [RingHom.algebraMap_toAlgebra] at h
  unfold infMap
  rw [← h]
  rfl

/-- The prime of `𝓞 K` under a prime of `𝓞 K0`. -/
def finUnder (w0 : HeightOneSpectrum (𝓞 K0)) : HeightOneSpectrum (𝓞 K) :=
  ⟨w0.asIdeal.under (𝓞 K), inferInstance, Ideal.under_ne_bot (𝓞 K) w0.ne_bot⟩

instance (w0 : HeightOneSpectrum (𝓞 K0)) : w0.asIdeal.LiesOver (finUnder (K := K) w0).asIdeal :=
  ⟨rfl⟩

/-- Comparison of completions at a finite place. -/
def finMap (w0 : HeightOneSpectrum (𝓞 K0)) :
    (finUnder (K := K) w0).adicCompletion K →+* w0.adicCompletion K0 :=
  finiteCompletionMap _ _

lemma finMap_algebraMap (w0 : HeightOneSpectrum (𝓞 K0)) (x : K) :
    finMap w0 (algebraMap K ((finUnder (K := K) w0).adicCompletion K) x) =
      algebraMap K0 (w0.adicCompletion K0) (algebraMap K K0 x) :=
  finiteCompletionMap_coe _ _ x

end ShaBridge
