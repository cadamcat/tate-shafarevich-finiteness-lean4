-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Base
public import OAI.NumberTheory.ShaAV.SF.Grid
public import OAI.NumberTheory.ShaFiniteness.Green.Amb
public import OAI.NumberTheory.RankCircuits.Place.Frobenius
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits
open scoped BigOperators

namespace ParamV
variable (u : ParamV)

/-- The number of ordinary terms allowed; pad switches to this many. -/
def cap : ℕ := pow2Aux ((100 * A) * u.big.t)

lemma cap_dyadic : u.cap = 2 ^ ((100 * A) * u.big.t) := (pow2Aux _).2

lemma cap_real : (u.cap : ℝ) = u.P ^ A := by
  rw [cap_dyadic, P, Param.P, ← pow_mul, Param.X, Param.r_eq, Nat.cast_pow, Nat.cast_pow, ← pow_mul, Nat.mul_comm]

/-- Index of terms in a switch; `none` is the Fekete term. -/
abbrev Index := Option (Fin u.cap)

/-- Fekete grid level. -/
def dF : ℕ := u.r ^ 5

lemma dF_dyadic : u.dF = 2 ^ (u.t * 5) := by rw [dF, r_eq, ← pow_mul]

instance : NeZero u.dF := ⟨by rw [dF]; exact pow_ne_zero _ (NeZero.ne _)⟩

/-- Grid level of each term. -/
def lvl : u.Index → ℕ
  | none => u.dF
  | some _ => u.D

instance (i : u.Index) : NeZero (u.lvl i) := by cases i <;> unfold lvl <;> infer_instance

/-- Height budget. -/
def allowance : u.Index → ℝ
  | none => u.X ^ 22
  | some _ => 1 / u.P ^ 100000000

lemma dF_dvd : u.dF ∣ u.D := by
  rw [dF, u.D_eq]
  exact pow_dvd_pow _ (by unfold stride; (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := 1 + u.dim
                                          let q3 := 100 * q2
                                          have q4 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 4 0)) _ (HeckeWeil.Money.payLeaf 1 20000000000 1)
                                          let q5 : ℝ := Nat.cast u.dim
                                          let q6 := HeckeWeil.Money.scale 0 q5
                                          let q7 := 1 + q5
                                          let q8 := HeckeWeil.Money.scale 20000000000 q7
                                          let q9 := HeckeWeil.Money.NormLemma.qp 19999999999 0 * q7
                                          let q10 := HeckeWeil.Money.scale 1 q9
                                          let q11 := q8 + q10
                                          let q12 := q6 + q11
                                          have q13 := HeckeWeil.Money.payLeft _ _ _ q11 _ (HeckeWeil.Money.payLeaf 0 20000000000 q5)
                                          have q14 := HeckeWeil.Money.payRight 20000000000 q12 (HeckeWeil.Money.scale 20000000000 q5 + q11) (HeckeWeil.Money.scale 20000000001 1 + HeckeWeil.Money.scale 1
                                            (HeckeWeil.Money.NormLemma.qp 4 0)) q5 q13
                                          have q15 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q12 _ q4) q14
                                          have q16 := HeckeWeil.Money.payLeaf 20000000000 20000000000 q7
                                          have q17 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q16)
                                          have q18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 4 0)) _ q17
                                          have q19 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q7)
                                          have q20 := HeckeWeil.Money.payRight _ _ _ q6 _ (@HeckeWeil.Money.payRight 1 q10 _ q8 q9 (@HeckeWeil.Money.payLeaf 1 1 q9))
                                          have q21 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 4 0)) _ q20
                                          let q22 := q6 + (q8 + HeckeWeil.Money.scale 2 q9)
                                          let q23 := HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 4 0) + q22
                                          have q24 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 4 0) + q12) q23 q9 q21
                                          have q25 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 19999999999 0 q7)
                                          have q26 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 20000000000 _ _ q7 q18) q24 q25
                                          let q27 := HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 4 0) + q22
                                          have q28 := HeckeWeil.Money.payScale 1 1 q27 q23 (HeckeWeil.Money.NormLemma.qp 4 0) (@HeckeWeil.Money.payLeft 1 _ _ q22 _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                                          let q29 := HeckeWeil.Money.scale 6 1 + HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 4 0) + q22
                                          have q30 := HeckeWeil.Money.payScale 1 5 q27 q29 1 (@HeckeWeil.Money.payLeft 5 _ _ q22 _ (@HeckeWeil.Money.payLeft 5 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 5 _)))
                                          have q31 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.qVal 4 0)
                                          have q32 := HeckeWeil.Money.stepLL _ _ _ q26 (HeckeWeil.Money.payLe _ _ _ _ _ _ q28 q30 q31)
                                          have q33 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q15 q18 q19) q32
                                          have q34 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 4 0)) _ (HeckeWeil.Money.payLeaf 6 19999999996 1)
                                          have q35 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 19999999996 q29) (HeckeWeil.Money.payLeft _ _ _ q22 _ q34) HeckeWeil.Money.DB.onePos
                                          have q36 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000000000 q5) _ (@HeckeWeil.Money.payRight 1 q10 _ q8 q9 (@HeckeWeil.Money.payLeaf 1 1 q9))
                                          have q37 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000000001 1 + HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 4 0)) _ q36
                                          have q38 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q37 (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 20000000001 1 _)))
                                          have q39 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q5)
                                          have q40 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nadd 1 u.dim) q39
                                          have q41 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) q40
                                          have q42 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nmul 100 q2) q41
                                          have q43 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q42 (HeckeWeil.Money.NormLemma.qp_nat 199999999)
                                          have q44 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) q7 (HeckeWeil.Money.NormLemma.qp 199999999 0)
                                          have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q7 _))
                                            (@HeckeWeil.Money.NormLemma.tr _ _ q9 (@HeckeWeil.Money.NormLemma.tiass' _ _ q7) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q7 q7 (@HeckeWeil.Money.NormLemma.qp_mul 99 0 199999999 0 19999999999 0 rfl)
                                            (HeckeWeil.Money.NormLemma.rr q7)))
                                          have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ q43 (HeckeWeil.Money.NormLemma.tr _ _ _ q44 q45)
                                          have q47 := HeckeWeil.Money.NormLemma.tr (Nat.cast (q3 * B)) (Nat.cast q3 * Nat.cast 200000000) q9 (HeckeWeil.Money.Translate.nmul q3 B) q46
                                          have q53 := fun (q1 : ¬5 ≤ q3 * B) => have q48 := (HeckeWeil.Money.refuteLe _ _ (@HeckeWeil.Money.Translate.no _ _ (@HeckeWeil.Money.Translate.n_le _ _ _ q9
                                            (HeckeWeil.Money.NormLemma.qp_nat 4) q47) q1) :); have q49 := (HeckeWeil.Money.Translate.n_gap _ _ _ _ q47 (HeckeWeil.Money.NormLemma.qp_nat 4) q48 :);
                                            have q50 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q38 (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _))) q49 :);
                                            have q51 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 20000000000 _ _ _ _ q5 (@HeckeWeil.Money.payZero 20000000000 _) (@HeckeWeil.Money.payRight 20000000000 q22 _ _ q5
                                            (@HeckeWeil.Money.payLeft 20000000000 q6 _ _ q5 (HeckeWeil.Money.payLeaf 0 20000000000 q5))) (@HeckeWeil.Money.Translate.nn _ q5 (@HeckeWeil.Money.NormLemma.rr q5))) q50 :);
                                            have q52 := (HeckeWeil.Money.stepLT _ _ _ q33 (HeckeWeil.Money.stepTL _ _ _ q35 q51) :); (HeckeWeil.Money.crash _ q52 :)
                                          exact Classical.byContradiction q53))

lemma lvl_dvd (i : u.Index) : u.lvl i ∣ u.D := by
  cases i
  · exact u.dF_dvd
  · exact dvd_rfl

end ParamV

abbrev ParamV.Grid (u : ParamV) := GridV u.dim

/-- Common arithmetic data for the model construction, and for all
switches over the model. -/
structure ArenaV (u : ParamV) (K : Amb) [NumberField K] [IsGalois ℚ K] where
  p : Nat.Primes
  p_large : u.P ≤ Real.log p.val
  p_small : Real.log p.val ≤ 2 * u.P
  unram : Unram K p
  imag : ∃ i : K, i ^ 2 = -1
  theta : K
  theta_unit : ∀ q (v : FinEmb K q), ‖v theta‖ = 1
  theta_arch : ∀ v : Arch K, ‖v theta‖ ≤ Real.exp 1
  exc : Finset Nat.Primes
  exc_cost : (∑ q ∈ exc, diffLog K q) ≤ u.L ^ 2
  iso : u.Γ ≃+ u.Grid u.D
  lens : Arch K → Xtor u.dim ≃+ Xtor u.dim
  active : Finset Gal(K/ℚ)
  active_many : (Nat.card Gal(K/ℚ) : ℝ) ≤ u.Y * (active.card : ℝ)
  active_inertia : ∀ q ∉ exc, ∀ (w : FinEmb K q) (σ τ : Gal(K/ℚ)),
    IsInertia w (σ * τ⁻¹) → (σ ∈ active ↔ τ ∈ active)
  /-- Permutations used to transport offsets along branches; the action
  on inactive branches doesn't matter (just set it to the identity). -/
  action : Gal(K/ℚ) → (u.Γ ≃+ u.Γ)
  action_inertia : ∀ q ∉ exc, ∀ (w : FinEmb K q) (σ τ : Gal(K/ℚ)),
    IsInertia w (σ * τ⁻¹) → action σ = action τ
  Zone : Type
  [zero : Zero Zone]
  valid : (u.Index → Gal(K/ℚ) → Zone) → Prop
  /-- Can move from the given points to the given torsion centers locally,
  for this horizontal embedding and branch. -/
  hit : FinEmb K p → Gal(K/ℚ) → (u.Index → Zone) → (u.Index → u.Γ) → Prop

attribute [instance] ArenaV.zero

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]

namespace ArenaV
variable (B : ArenaV u K)

/-- Gauge parameter on branch σ. -/
def h (σ : Gal(K/ℚ)) : K := σ⁻¹ B.theta

/-- Ramified prime not exceptional. -/
def Hot (q : Nat.Primes) : Prop := q ∉ B.exc ∧ ¬Unram K q

open Classical in
def Light (z : u.Index → Gal(K/ℚ) → B.Zone) : Prop :=
  ∀ s : Finset Nat.Primes, (∀ q ∈ s, B.Hot q) →
    (∑ q ∈ s, diffLog K q * 𝔼 w : FinEmb K q,
        if ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ z i σ ≠ z i τ then (1:ℝ) else 0)
      ≤ u.P ^ Param.A

end ArenaV

/-- A switch, with marker coefficients. -/
structure SwitchV (B : ArenaV u K) (M : Type) where
  β : u.Index → M → ℤ
  β_bound : ∀ i m, |β i m| ≤ u.r
  z : u.Index → Gal(K/ℚ) → B.Zone
  z_off : ∀ i, ∀ σ ∉ B.active, z i σ = 0
  valid : B.valid z
  light : B.Light z

namespace SwitchV
variable {B : ArenaV u K} {M : Type} (S : SwitchV B M)

/-- Agreement on reduction of all arguments with torsion points. -/
def Hit (w : FinEmb K B.p) (σ : Gal(K/ℚ)) (t : u.Index → u.Γ) : Prop :=
  B.hit w σ (fun i => S.z i σ) t

/-- Branchwise hypothesis for shifting as requested. No hypothesis
needed on inactive branches. -/
def CanShift {T : Type*} (w : FinEmb K B.p) (σ : Gal(K/ℚ))
    (tag : M → T) (sh : M → u.Γ) : Prop :=
  σ ∈ B.active → ∃ t, S.Hit w σ t ∧ ∃ χ : T → u.Γ, ∀ m,
    sh m = B.action σ (-(∑ i, S.β i m • t i)) + χ (tag m)

end SwitchV
end OAI.NumberTheory.ShaFiniteness
