/-
Small helpers shared by the bridge modules.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

namespace ShaBridge

/-- Two affine points with equal coordinates are equal. -/
lemma point_some_congr {R : Type*} [CommRing R] {W' : WeierstrassCurve.Affine R} {x y x' y' : R}
    {h : W'.Nonsingular x y} {h' : W'.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    WeierstrassCurve.Affine.Point.some x y h = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  rfl

end ShaBridge
