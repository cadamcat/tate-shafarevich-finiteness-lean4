/-
MathDB #355259: the Tate–Shafarevich group of every elliptic curve over every number field is finite.

Proof: move the number field `K` (in any universe) to an isomorphic `K0 : Type`, view `W` over `K0` as an abelian
variety `A = toSAV ⟨W.map e⟩` (openai/math's Weierstrass group scheme), and inject MathDB's Tate–Shafarevich group
of `W` into openai/math's classical Tate–Shafarevich group `A.Sha K0`, which is finite by `SAV.main`
(openai/math, `lean/OAI/NumberTheory/ShaAV/Finiteness.lean`).
-/
import FtpEvalBench.Sun_TateShafarevich
import OAI.NumberTheory.ShaAV.Finiteness
import OAI.NumberTheory.ShaAV.Statement.Restrict
import ShaBridge.Points
import ShaBridge.Transport
import ShaBridge.Places

noncomputable section

namespace ShaBridge

open CategoryTheory ContinuousCohomology Field NumberField IsDedekindDomain
open WeierstrassCurve WeierstrassCurve.Affine
open OAI.NumberTheory.Transcendence.Modularity

universe u

section Bridge

variable {K : Type u} [Field K] [NumberField K] {K0 : Type} [Field K0] [NumberField K0]
  (W : Affine K) [W.IsElliptic] (e : K ≃+* K0)

open scoped Classical

/-- The geometric points of `W` carry the discrete topology. -/
local instance instDiscreteGaloisRepresentation : DiscreteTopology W.galoisRepresentation := ⟨rfl⟩

/-- The elliptic curve `W` transported to `K0`. -/
abbrev curve0 : EC K0 := ⟨(W.map (e : K →+* K0) : WeierstrassCurve K0)⟩

/-- The abelian variety of the transported curve. -/
abbrev av0 : SAV.AbVar K0 := toSAV (curve0 W e)

/-- Geometric points of `W` are the geometric points of the abelian variety over `K0`. -/
def psi : (W⁄(AlgebraicClosure K)).Point ≃+ (av0 W e).Point (AlgebraicClosure K0) :=
  (transportEquiv e W).trans (pointEquivAffine (curve0 W e)).symm

omit [NumberField K] [NumberField K0] in
lemma psi_map (σ : absoluteGaloisGroup K0) (P : (W⁄(AlgebraicClosure K)).Point) :
    psi W e (Affine.Point.map (W' := W) (conjHom e σ).toAlgHom P) = (av0 W e).act σ (psi W e P) := by
  apply (pointEquivAffine (curve0 W e)).injective
  change pointEquivAffine (curve0 W e) ((pointEquivAffine (curve0 W e)).symm
      (transportEquiv e W (Affine.Point.map (W' := W) (conjHom e σ).toAlgHom P))) =
    pointEquivAffine (curve0 W e) ((toSAV (curve0 W e)).map (SAV.galHom K0 σ)
      ((pointEquivAffine (curve0 W e)).symm (transportEquiv e W P)))
  rw [AddEquiv.apply_symm_apply, pointEquivAffine_map, AddEquiv.apply_symm_apply, transportEquiv_map]
  rfl

omit [NumberField K] [NumberField K0] in
lemma psi_add (a b : W.galoisRepresentation) : psi W e (a + b) = psi W e a + psi W e b :=
  map_add (psi W e) a b

omit [NumberField K] [NumberField K0] in
lemma psi_sub (a b : W.galoisRepresentation) : psi W e (a - b) = psi W e a - psi W e b :=
  map_sub (psi W e) a b

omit [NumberField K] [NumberField K0] in
lemma psi_rho (σ : SAV.GK K0) (P : W.galoisRepresentation) :
    psi W e (W.galoisRepresentation.ρ (conjHom e σ) P) = (av0 W e).act σ (psi W e P) :=
  psi_map W e σ P

omit [NumberField K] [NumberField K0] in
lemma psi_coboundary (σ : SAV.GK K0) (P : W.galoisRepresentation) :
    psi W e (W.galoisRepresentation.ρ (conjHom e σ) P - P) =
      (av0 W e).act σ (psi W e P) - psi W e P := by
  rw [psi_sub, psi_rho]

/-- The cocycle of `x`, transported to `K0` and to the abelian variety. -/
def zfun (x : W.tateShafarevich) (σ : SAV.GK K0) : (av0 W e).Point (AlgebraicClosure K0) :=
  psi W e (ShaBridge.eval (ShaBridge.rep x.val) (conjHom e σ))

omit [NumberField K0] in
lemma zfun_mem (x : W.tateShafarevich) : zfun W e x ∈ (av0 W e).Z K0 := by
  refine ⟨?_, fun σ τ => ?_⟩
  · have hc : IsLocallyConstant (ShaBridge.eval (ShaBridge.rep x.val)) :=
      (IsLocallyConstant.iff_continuous _).2 (ShaBridge.eval (ShaBridge.rep x.val)).continuous
    exact (hc.comp_continuous (continuous_conjHom e)).comp _
  · have hm : conjHom e (σ * τ) = conjHom e σ * conjHom e τ := map_mul (conjHom e) σ τ
    simp only [zfun]
    rw [hm, ShaBridge.crossed, psi_add, psi_rho]

/-- The cocycle of `x`, as an element of openai/math's group of crossed homomorphisms. -/
def zcoc (x : W.tateShafarevich) : (av0 W e).Z K0 :=
  ⟨zfun W e x, zfun_mem W e x⟩

omit [W.IsElliptic] in
/-- Local triviality at a place of `K0`, from the vanishing of `x` at the place of `K` below it. -/
lemma exists_local (x : W.tateShafarevich) (v : SAV.Place K0) :
    ∃ Q : W.galoisRepresentation, ∀ g : SAV.GK v.Completion,
      ShaBridge.eval (ShaBridge.rep x.val) (conjHom e ((v.lift K0).res g)) =
        W.galoisRepresentation.ρ (conjHom e ((v.lift K0).res g)) Q - Q := by
  let : Algebra K K0 := (e : K →+* K0).toAlgebra
  let f := v.lift K0
  let i : AlgebraicClosure K →+* AlgebraicClosure v.Completion :=
    (f.top : AlgebraicClosure K0 →+* AlgebraicClosure v.Completion).comp
      (closureEquiv e : AlgebraicClosure K →+* AlgebraicClosure K0)
  have hi0 : ∀ u : K, i (algebraMap K _ u) =
      algebraMap v.Completion (AlgebraicClosure v.Completion) (algebraMap K0 v.Completion (e u)) := by
    intro u
    change f.top (closureEquiv e (algebraMap K _ u)) = _
    rw [closureEquiv_algebraMap, f.comm]
    rfl
  have hr : ∀ (g : absoluteGaloisGroup v.Completion) (u : AlgebraicClosure K),
      i ((conjHom e (f.res g)).toAlgHom u) = g.toAlgHom (i u) := by
    intro g u
    exact (congrArg f.top (conjHom_spec e (f.res g) u)).trans (f.res_spec g _)
  cases v with
  | infinite w0 =>
    have hx : (ContinuousCohomology.map
        (absoluteGaloisGroup.map (algebraMap K (infUnder (K := K) w0).Completion)) (𝟙 _)
        (X := W.galoisRepresentation) 1).hom x.val = 0 :=
      AddSubgroup.mem_iInf.mp x.property.1 (infUnder w0)
    exact ShaBridge.local_coboundary x.val _ hx (infMap w0) i
      (fun u => (hi0 u).trans (congrArg _ (infMap_algebraMap w0 u).symm))
      (fun g => conjHom e (f.res g)) hr
  | finite w0 =>
    have hx : (ContinuousCohomology.map
        (absoluteGaloisGroup.map (algebraMap K ((finUnder (K := K) w0).adicCompletion K))) (𝟙 _)
        (X := W.galoisRepresentation) 1).hom x.val = 0 :=
      AddSubgroup.mem_iInf.mp x.property.2 (finUnder w0)
    exact ShaBridge.local_coboundary x.val _ hx (finMap w0) i
      (fun u => (hi0 u).trans (congrArg _ (finMap_algebraMap w0 u).symm))
      (fun g => conjHom e (f.res g)) hr

lemma mem_sha (x : W.tateShafarevich) :
    (av0 W e).mkClass K0 (zcoc W e x) ∈ (av0 W e).Sha K0 := by
  rw [SAV.AbVar.mkClass_mem_Sha_iff]
  intro v
  obtain ⟨Q, hQ⟩ := exists_local W e x v
  refine ⟨(av0 W e).map (v.lift K0).top (psi W e Q), ?_⟩
  apply Subtype.ext
  funext g
  rw [SAV.AbVar.d_apply, SAV.AbVar.resZ_apply]
  change _ = (av0 W e).map (v.lift K0).top
    (psi W e (ShaBridge.eval (ShaBridge.rep x.val) (conjHom e ((v.lift K0).res g))))
  rw [hQ g, psi_sub, map_sub, psi_rho, SAV.AbVar.map_act]

/-- The injection of MathDB's Tate–Shafarevich group into openai/math's. -/
def toSha (x : W.tateShafarevich) : (av0 W e).Sha K0 :=
  ⟨(av0 W e).mkClass K0 (zcoc W e x), mem_sha W e x⟩

lemma toSha_injective : Function.Injective (toSha W e) := by
  intro x y hxy
  have hz : (av0 W e).mkClass K0 (zcoc W e x - zcoc W e y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val hxy
  obtain ⟨P', hP'⟩ := ((av0 W e).mkClass_eq_zero _).mp hz
  apply Subtype.ext
  refine ShaBridge.eq_of_sub ((psi W e).symm P') fun τ => ?_
  obtain ⟨σ, rfl⟩ : ∃ σ : SAV.GK K0, conjHom e σ = τ := conjHom_surjective e τ
  apply (psi W e).injective
  have h : (av0 W e).act σ P' - P' = zfun W e x σ - zfun W e y σ :=
    congrArg (fun z => z.val σ) hP'
  have h4 := psi_coboundary W e σ ((psi W e).symm P')
  have h5 : (av0 W e).act σ (psi W e ((psi W e).symm P')) - psi W e ((psi W e).symm P') =
      (av0 W e).act σ P' - P' := by
    rw [AddEquiv.apply_symm_apply]
  exact (psi_sub W e _ _).trans (h.symm.trans (h4.trans h5).symm)

include e in
theorem finite_of_ringEquiv : Finite W.tateShafarevich := by
  have : Finite ((av0 W e).Sha K0) := SAV.main K0 (av0 W e)
  exact Finite.of_injective (toSha W e) (toSha_injective W e)

end Bridge

/-- MathDB #355259 (`FtpEvalBench.Sun_TateShafarevich`): finiteness of the Tate–Shafarevich group of every
elliptic curve over every number field, in every universe. -/
theorem solution : Problem.Target := by
  intro K _ _ W _
  obtain ⟨K0, _, _, ⟨e⟩⟩ := exists_ringEquiv_numberField_type K
  exact finite_of_ringEquiv W e

end ShaBridge
