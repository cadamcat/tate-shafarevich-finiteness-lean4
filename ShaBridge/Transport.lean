/-
Points of a Weierstrass curve `W` over `K` and of its transport `W.map e` along a field isomorphism `e : K ≃+* K0`,
over the algebraic closures; the isomorphism intertwines the Galois actions through `conjHom e`.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import ShaBridge.Descent
import ShaBridge.Basic

noncomputable section

namespace ShaBridge

open WeierstrassCurve WeierstrassCurve.Affine Field

universe u w

variable {K : Type u} [Field K] {K0 : Type w} [Field K0] (e : K ≃+* K0)

/-- `K` acts on `AlgebraicClosure K0` through `e`. -/
abbrev algK : Algebra K (AlgebraicClosure K0) :=
  ((algebraMap K0 (AlgebraicClosure K0)).comp (e : K →+* K0)).toAlgebra

/-- `closureEquiv e` as a `K`-algebra map. -/
def closureAlgHom : letI := algK e; AlgebraicClosure K →ₐ[K] AlgebraicClosure K0 :=
  letI := algK e
  { (closureEquiv e : AlgebraicClosure K →+* AlgebraicClosure K0) with
    commutes' := closureEquiv_algebraMap e }

/-- The inverse of `closureAlgHom e`. -/
def closureAlgHomSymm : letI := algK e; AlgebraicClosure K0 →ₐ[K] AlgebraicClosure K :=
  letI := algK e
  { ((closureEquiv e).symm : AlgebraicClosure K0 →+* AlgebraicClosure K) with
    commutes' := fun x => by
      change (closureEquiv e).symm (algebraMap K0 _ (e x)) = _
      rw [closureEquiv_symm_algebraMap, RingEquiv.symm_apply_apply] }

variable (W : Affine K)

open Classical

/-- Transport of affine points along `closureEquiv e`. -/
def transportPt : (W⁄(AlgebraicClosure K)).Point →+
    ((W.map (e : K →+* K0) : Affine K0)⁄(AlgebraicClosure K0)).Point :=
  letI := algK e
  Affine.Point.map (W' := W) (closureAlgHom e)

/-- Transport of affine points along `(closureEquiv e).symm`. -/
def transportPtSymm : ((W.map (e : K →+* K0) : Affine K0)⁄(AlgebraicClosure K0)).Point →+
    (W⁄(AlgebraicClosure K)).Point :=
  letI := algK e
  Affine.Point.map (W' := W) (closureAlgHomSymm e)

lemma transportPtSymm_transportPt (P : (W⁄(AlgebraicClosure K)).Point) :
    transportPtSymm e W (transportPt e W P) = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · exact point_some_congr (RingEquiv.symm_apply_apply _ _) (RingEquiv.symm_apply_apply _ _)

lemma transportPt_transportPtSymm (P : ((W.map (e : K →+* K0) : Affine K0)⁄(AlgebraicClosure K0)).Point) :
    transportPt e W (transportPtSymm e W P) = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · exact point_some_congr (RingEquiv.apply_symm_apply _ _) (RingEquiv.apply_symm_apply _ _)

/-- Transport of affine points along `closureEquiv e`, as an additive isomorphism. -/
def transportEquiv : (W⁄(AlgebraicClosure K)).Point ≃+
    ((W.map (e : K →+* K0) : Affine K0)⁄(AlgebraicClosure K0)).Point where
  toFun := transportPt e W
  invFun := transportPtSymm e W
  left_inv := transportPtSymm_transportPt e W
  right_inv := transportPt_transportPtSymm e W
  map_add' := map_add (transportPt e W)

/-- The transport intertwines the Galois actions through `conjHom e`. -/
lemma transportEquiv_map (σ : absoluteGaloisGroup K0) (P : (W⁄(AlgebraicClosure K)).Point) :
    transportEquiv e W (Affine.Point.map (W' := W) (conjHom e σ).toAlgHom P) =
      Affine.Point.map (W' := (W.map (e : K →+* K0) : Affine K0)) σ.toAlgHom
        (transportEquiv e W P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · exact point_some_congr (conjHom_spec e σ x) (conjHom_spec e σ y)

end ShaBridge
