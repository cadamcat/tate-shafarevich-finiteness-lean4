/-
The abelian variety (`SAV.AbVar`) of a Weierstrass elliptic curve, built from openai/math's projective Weierstrass
group scheme (`Transcendence/Modularity/EC`), and the Galois-equivariant isomorphism between its geometric points
and Mathlib's affine points.
-/
import OAI.NumberTheory.ShaAV.Statement.AbVar
import OAI.NumberTheory.ShaAV.Statement.H1
import OAI.NumberTheory.Transcendence.Modularity.EC.AV
import OAI.NumberTheory.Transcendence.Modularity.EC.Law
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import ShaBridge.Basic

noncomputable section

namespace ShaBridge

open CategoryTheory AlgebraicGeometry WeierstrassCurve WeierstrassCurve.Affine
open scoped MonObj
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Modularity

section AbVar

variable {k : Type} [Field k]

/-- The abelian variety of an elliptic curve over a field, in the sense of `SAV.AbVar`. -/
def toSAV (E : EC k) : SAV.AbVar k where
  sch := E.agp.over
  proper := ((AGp.abVar_iff_of_field E.agp).mp E.av).1
  integral := ((AGp.abVar_iff_of_field E.agp).mp E.av).2
  group := E.agp.overGrp

variable (E : EC k) {R : Type} [CommRing R] [Algebra k R]

/-- Points of `toSAV E` over a `k`-algebra are the points of the group scheme `E.agp`. -/
def pointEquivAGp : (toSAV E).Point R ≃+ E.agp.pt (Sp.pt (algebraMap k R)) where
  toFun P := E.agp.evalOver (Sp.pt (algebraMap k R)) (Additive.toMul P)
  invFun x := Additive.ofMul ((E.agp.evalOver (Sp.pt (algebraMap k R))).symm x)
  left_inv P := by
    change Additive.ofMul ((E.agp.evalOver _).symm (E.agp.evalOver _ (Additive.toMul P))) = P
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv x := (E.agp.evalOver _).apply_symm_apply x
  map_add' P Q := AGp.evalOver_mul E.agp (Additive.toMul P) (Additive.toMul Q)

lemma sp_pt_map_algHom {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) :
    (Sp.pt (algebraMap k R)).map (f : R →+* S) = Sp.pt (algebraMap k S) := by
  rw [Sp.pt_map]
  congr 1
  exact f.comp_algebraMap

lemma pointEquivAGp_map {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (P : (toSAV E).Point R) :
    pointEquivAGp E ((toSAV E).map f P) =
      E.agp.map (f : R →+* S) (sp_pt_map_algHom f) (pointEquivAGp E P) := by
  apply AGp.pt.ext
  apply Scheme.pt.ext
  rfl

/-- Points of `toSAV E` over a `k`-algebra are the points of the elliptic curve. -/
def pointEquivPt : (toSAV E).Point R ≃+ (E.map (algebraMap k R)).Pt :=
  (pointEquivAGp E).trans (E.agpPoints (algebraMap k R))

lemma map_algebraMap_eq {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) :
    (E.map (algebraMap k R)).map (f : R →+* S) = E.map (algebraMap k S) := by
  rw [EC.map_map]
  congr 1
  exact f.comp_algebraMap

lemma pointEquivPt_map {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (P : (toSAV E).Point R) :
    pointEquivPt E ((toSAV E).map f P) =
      (pointEquivPt E P).mapTo (f : R →+* S) (map_algebraMap_eq E f) := by
  apply EC.Pt.ext
  change E.emb.pt (pointEquivAGp E ((toSAV E).map f P)).val = (E.emb.pt (pointEquivAGp E P).val).map _
  rw [pointEquivAGp_map, AGp.val_map, Scheme.pt.pt_map]

end AbVar

section Affine

variable {k : Type} [Field k]

open Classical in
lemma affineEquiv_eq_some {E : EC k} {P : E.Pt} (h : P.IsAff) :
    E.affineEquiv P = .some P.x P.y (Affine.equation_iff_nonsingular.mp h.eqn) :=
  (congrArg E.affineEquiv h.aff.symm).trans (E.affineEquiv_aff ..)

variable (E : EC k) {L : Type} [Field L] [Algebra k L]

open Classical in
/-- `affineEquiv` intertwines the action of a `k`-automorphism on points with Mathlib's `Point.map`. -/
lemma affineEquiv_mapTo (σ : L →ₐ[k] L) (P : (E.map (algebraMap k L)).Pt) :
    (E.map (algebraMap k L)).affineEquiv (P.mapTo (σ : L →+* L) (map_algebraMap_eq E σ)) =
      Affine.Point.map (W' := E.toAffine) σ ((E.map (algebraMap k L)).affineEquiv P) := by
  by_cases hP : P = 0
  · subst hP
    rw [EC.Pt.mapTo_zero, map_zero]
    rfl
  · have hA : P.IsAff := EC.Pt.isAff_iff.mpr hP
    have hA' : (P.mapTo (σ : L →+* L) (map_algebraMap_eq E σ)).IsAff := hA.map _
    rw [affineEquiv_eq_some hA', affineEquiv_eq_some hA]
    exact point_some_congr (hA.x_map _) (hA.y_map _)

open Classical in
/-- Points of `toSAV E` over a field extension `L` of `k` are Mathlib's affine points of `E` over `L`. -/
def pointEquivAffine : (toSAV E).Point L ≃+ (E.toAffine⁄L).Point :=
  (pointEquivPt E).trans (E.map (algebraMap k L)).affineEquiv

open Classical in
lemma pointEquivAffine_map (σ : L →ₐ[k] L) (P : (toSAV E).Point L) :
    pointEquivAffine E ((toSAV E).map σ P) =
      Affine.Point.map (W' := E.toAffine) σ (pointEquivAffine E P) := by
  change (E.map (algebraMap k L)).affineEquiv (pointEquivPt E ((toSAV E).map σ P)) = _
  rw [pointEquivPt_map, affineEquiv_mapTo]
  rfl

end Affine

end ShaBridge
