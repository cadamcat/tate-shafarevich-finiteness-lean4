-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.MX.Loc.Peaks
public import OAI.NumberTheory.ShaAV.MX.Loc.Packet
public import OAI.NumberTheory.ShaAV.Inf.Fraction

/-!
## Off-block rank estimate at a given scale

Here we apply the packet multiplication lemma. The column space absorbing
the cutoff modification consists of forms of slightly higher degree,
with coefficients also allowed to depend on a probe variable. We check
that multiplying our columns by peak ratios passes to the evaluations on
the packets as desired. Only a dimension bound on that space is required.
-/

@[expose] public section
noncomputable section
namespace SAV.MX.Loc
open Finset Real MvPowerSeries Module Classical

/-- Degree, probe length, rank fraction etc are suitable for localization.
`D` = original forms degree; `N` = peak power. -/
structure Scale (X : PV) (n : ℕ) {ι B σ : Type} [Fintype ι] (q : Rows ι B σ)
    (L : ℝ) (D N k : ℕ) (ε τ R : ℝ) : Prop where
  eps : 0 < ε
  eps_le : ε ≤ 1
  radius : 0 < R
  power : exp (L^4) ≤ N
  large : L^5 ≤ τ
  mesh : τ * L^10 ≤ N * (gap n ε R)^2
  degree : ∀ i, ((q.idx i).degree : ℝ) ≤ τ
  card : (Fintype.card ι : ℝ) ≤ exp τ
  room : (k : ℝ) * finrank ℂ (X.forms (D+N)) ≤ (1 + ε / 2) * Fintype.card ι

namespace ArrayData

variable {X : PV} {S : Type} [Fintype S] {n : ℕ} (G : ArrayData X S n)

/-- Arcs and factors for evaluation on one side. -/
structure Sample (B σ : Type) where
  point : B → S
  arc : B → X.Arc σ
  fits : ∀ x, G.Fits (point x) (arc x)
  factor : B → MvPowerSeries σ ℂ

variable {G} {B σ ι : Type} {D N k : ℕ} {ε τ R : ℝ}

/-- Readout at all packets of one column, with `p` used to place
the column in a probe shift if desired. -/
def Sample.read (A : G.Sample B σ) (q : Rows ι B σ) (D : ℕ)
    (p : MvPowerSeries σ ℂ) (f : X → ℂ) (i : ι) : ℂ :=
  coeff (q.idx i) ((A.arc (q.site i)).form D f * A.factor (q.site i) * p)

private def enlarged (A : G.Sample B σ) (D N : ℕ) (p : Fin k → MvPowerSeries σ ℂ) (x : B) :
    (Fin k → X.forms (D+N)) →ₗ[ℂ] MvPowerSeries σ ℂ where
  toFun v := (∑ i, (A.arc x).formLinear (D+N) (v i) * p i) *
    A.factor x * ((A.arc x).form N (G.burst N univ))⁻¹
  map_add' v w := by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_mul_assoc,
    ← smul_sum]

private def mulBurst (G : ArrayData X S n) (N : ℕ) (f : X.forms D) (j : Fin k)
    (s : Finset S) : Fin k → X.forms (D+N) :=
  Pi.single j ⟨f.val * G.burst N s, X.mul_mem f.property (G.burst_mem ..)⟩

private lemma enlarged_mulBurst (A : G.Sample B σ) (N : ℕ) (p : Fin k → MvPowerSeries σ ℂ)
    (x : B) (f : X.forms D) (j : Fin k) (s : Finset S) :
    enlarged A D N p x (G.mulBurst N f j s) =
      ((A.arc x).form D f * A.factor x * p j) *
      ((A.arc x).form N (G.burst N s) * ((A.arc x).form N (G.burst N univ))⁻¹) := by
  simp only [enlarged, LinearMap.coe_mk, AddHom.coe_mk, mulBurst]
  rw [sum_eq_single j _ (by simp), Pi.single_eq_same, PV.Inf.formLinear_apply,
    PV.Inf.form_mul _ f.property (G.burst_mem ..)]
  · ring
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, map_zero, zero_mul]

variable [Finite σ] (hc : G.Cutoff)
include hc

private lemma enlarged_univ (A : G.Sample B σ) (hN : exp (G.L^4) ≤ N)
    (p : Fin k → MvPowerSeries σ ℂ) (x : B) (f : X.forms D) (j : Fin k) :
    enlarged A D N p x (G.mulBurst N f j univ) =
      (A.arc x).form D f * A.factor x * p j := by
  have hu := hc.unit (A.fits x) N hN
  rw [enlarged_mulBurst, MvPowerSeries.mul_inv_cancel _ ((hu.map constantCoeff).ne_zero), mul_one]

variable [Fintype ι] {q : Rows ι B σ} [DecidableEq S]

private lemma enlarged_cut (A : G.Sample B σ) (sc : Scale X n q G.L D N k ε τ R)
    (p : Fin k → MvPowerSeries σ ℂ) (lab : S → S) (s : S)
    (f : X.forms D) (j : Fin k) :
    q.Cut G.e.toRingHom (exp (-4*τ)) (enlarged A D N p) (lab ∘ A.point)
      ((Padded G.pos (gap n ε R) lab) ∘ A.point) s
      (G.mulBurst N f j univ) (G.mulBurst N f j {y | lab y ≠ s}) := by
  intro x
  rw [enlarged_univ hc _ sc.power, enlarged_mulBurst]
  refine ⟨_,rfl,fun hx i => ?_⟩
  change Padded _ _ _ _ at hx
  have bound := hc.approx (A.fits x) N sc.power sc.large
    (b := gap n ε R) (by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qqi1 _ qqi2 _
                          have qq2 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99999999 0 (Nat.cast n + 1)
                          have qq3 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast n)
                          have qq4 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ qq3
                          have qq5 := OAI.NumberTheory.HeckeWeil.Money.DB.addNP _ _ qq4 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
                          have qq6 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos qq2 qq5
                          have qq7 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (@OAI.NumberTheory.HeckeWeil.Money.DB.invSame _) qq6
                          let qq9 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99999999 0 * (Nat.cast n + 1))⁻¹
                          have qq16 := fun (qq8 : qq9 * (R * ε) ≤ 0) (qq10 : 0 < R * ε) => have qq14 := (fun (qq11 : 0 < qq9) => have qq12 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ qq11 qq10 :);
                            (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ qq12 qq8 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq14 :)
                          have qq17 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm ε R
                          have qq18 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
                          have qq19 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
                          have qq20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
                          have qq21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq19 qq20
                          have qq22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
                          have qq23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                          have qq24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq22 qq23
                          have qq25 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq21 qq24
                          have qq26 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq18 qq25
                          have qq27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast n + 1)
                          have qq28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq26 qq27
                          have qq29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq28
                          have qq30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq17 qq29
                          have qq31 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (R * ε) qq9
                          have qq32 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq30 qq31
                          have qq33 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ _) qq32
                          have qq34 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (gap n ε R) _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) qq33
                          have qq37 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ (Scale.radius sc) (Scale.eps sc)
                          have qq40 := fun (qq1 : ¬0 ≤ gap n ε R) => have qq35 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ qq34 qq1 :); have qq36 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq35 :);
                            have qq38 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq16 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ qq36) qq37 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ qq7 qq38 :)
                          exact byContradiction qq40)) sc.mesh {y | lab y ≠ s}
    (fun y hy => by simp [hx y hy]) _ (sc.degree i)
  have h : (if A.point x ∈ ({y | lab y ≠ s} : Finset S) then 1 else 0) =
      (if (lab ∘ A.point) x = s then 0 else (1 : MvPowerSeries σ ℂ)) := by simp
  rw [h] at bound
  exact bound

set_option maxHeartbeats 4000000 in
/-- Off-block localization of the transfer matrix between two samples.
The source packet evaluations of the columns `f` must give the identity.
The estimates use relative weights `W` monotone in output and antitone
in input. -/
lemma localize [Nonempty S] [DecidableEq ι]
    (sc : Scale X n q G.L D N k ε τ R)
    (V : Matrix ι ι ℂ) (W : ι → ι → ℝ)
    (hw : q.Weights W) (hV : ∀ i j, ‖G.e (V i j)‖ ≤ W i j)
    (A T : G.Sample B σ)
    (f : ι → X → ℂ) (hf : ∀ j, f j ∈ X.forms D)
    (p : Fin k → MvPowerSeries σ ℂ) (ix : ι → Fin k)
    (hs : ∀ i j, A.read q D (p (ix j)) (f j) i = if i = j then 1 else 0)
    (ht : ∀ i j, T.read q D (p (ix j)) (f j) i = V i j) :
    ∃ (label : S → S) (F : Matrix ι ι ℂ),
      (∀ x, dist (G.pos x) (G.pos (label x)) ≤ R) ∧
      (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
      ∀ i j, ‖(if label (T.point (q.site i)) = label (A.point (q.site j))
          then 0 else G.e (V i j)) - F i j‖ ≤ W i j * exp (-τ) := by
  obtain ⟨label,b,hn,hb,hleft,hright⟩ := padding G.pos
    (A.point ∘ q.site) (T.point ∘ q.site) sc.eps sc.eps_le sc.radius
  suffices ∃ F : Matrix ι ι ℂ, (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
      ∀ i j, ‖(if label (T.point (q.site i)) = label (A.point (q.site j))
          then 0 else G.e (V i j)) - F i j‖ ≤ W i j * exp (-τ) by
    obtain ⟨F,h⟩ := this
    exact ⟨label,F,hn,h⟩
  let bf j := G.mulBurst N ⟨_,hf j⟩ (ix j)
  let ok := Padded G.pos (gap n ε R) label
  refine q.localize G.e.toRingHom V W hw hV (enlarged A D N p) (enlarged T D N p)
    (exp_pos (-4*τ)).le ?_ ?_ (label ∘ A.point) (label ∘ T.point)
    (ok ∘ A.point) (ok ∘ T.point) b hb hleft hright
    (fun j => bf j univ) (fun j => bf j {y | label y ≠ label (A.point (q.site j))})
    ?_ ?_ (fun _ => enlarged_cut hc A sc p label _ _ _)
    (fun _ => enlarged_cut hc T sc p label _ _ _)
  · rw [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul]
    exact sc.room
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 _ qqi2 _ _ _
     let qq2 : ℝ := Nat.cast (Fintype.card ι)
     let qq3 := qq2 + 1
     have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have qq5 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8477872448 2119468112 τ
     have qq6 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 113573888 1) _ qq5
     let qq7 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0 * τ
     let qq8 := -qq7
     let qq9 := OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 qq7 + OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 qq8
     have qq10 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq9 _ qq6
     let qq11 := G.L
     let qq12 := qq11 ^ 5
     let qq13 := OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 (-τ) + OAI.NumberTheory.HeckeWeil.Money.scale 2119466379 qq12
     let qq14 := OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 (log (rexp (-τ)))
     let qq15 := qq14 + OAI.NumberTheory.HeckeWeil.Money.scale 113573888 (log τ)
     let qq16 := OAI.NumberTheory.HeckeWeil.Money.scale 3936650320 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq15
     let qq17 := qq13 + qq16
     have qq18 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq17 _ qq10
     let qq19 := rexp qq8
     let qq20 := log qq19
     let qq21 := OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 qq20
     let qq22 := qq3 * qq2
     let qq23 := log qq22
     let qq24 := OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 qq23
     let qq25 := qq21 + qq24
     let qq26 := log qq3
     let qq27 := OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 qq26
     let qq28 := log qq2
     let qq29 := OAI.NumberTheory.HeckeWeil.Money.scale 4238936224 qq28
     let qq30 := qq19 * qq22
     let qq31 := log qq30
     let qq32 := OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 qq31
     let qq33 := qq27 + (qq29 + qq32)
     let qq34 := log (rexp τ)
     let qq35 := OAI.NumberTheory.HeckeWeil.Money.scale 113573888 (log qq12)
     let qq36 := OAI.NumberTheory.HeckeWeil.Money.scale 567869440 (log qq11) + (OAI.NumberTheory.HeckeWeil.Money.scale 567869440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 567869440
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     let qq37 := OAI.NumberTheory.HeckeWeil.Money.scale 4238936224 qq34 + qq35 + qq36
     let qq38 := qq25 + qq33 + qq37
     have qq39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ qq18
     have qq40 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq39
     have qq41 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2119468112 2119468112 (-τ)
     have qq42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2119466379 qq12) _ qq41
     have qq43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq16 _ qq42
     let qq44 := OAI.NumberTheory.HeckeWeil.Money.scale 113573888 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10597340560 τ + qq9
     have qq45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq44 _ qq43
     have qq46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ qq45
     have qq47 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (-τ)
     have qq48 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq40 qq46 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq47)
     have qq49 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2119468112 2119468112 (log (rexp (-τ)))
     have qq50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 113573888 (log τ)) _ qq49
     have qq51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3936650320 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq50
     have qq52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq13 _ qq51
     have qq53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq44 _ qq52
     have qq54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ qq53
     have qq55 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_exp (-τ))
     have qq56 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq46 qq54 qq55
     have qq57 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq48 qq56
     have qq58 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2119468112 8477872448 τ
     have qq59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 113573888 1) _ qq58
     have qq60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq9 _ qq59
     let qq61 := OAI.NumberTheory.HeckeWeil.Money.scale 4238936224 (log (rexp (-τ))) + OAI.NumberTheory.HeckeWeil.Money.scale 113573888 (log τ)
     let qq62 := qq13 + (OAI.NumberTheory.HeckeWeil.Money.scale 3936650320 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq61)
     have qq63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq62 _ qq60
     have qq64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ qq63
     let qq65 := OAI.NumberTheory.HeckeWeil.Money.scale 113573888 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 τ
     let qq66 := qq65 + qq9 + qq62
     let qq67 := qq66 + qq38
     have qq68 := OAI.NumberTheory.HeckeWeil.Money.payScale 2119468112 4 qq67 (qq44 + qq62 + qq38) τ qq64
     have qq69 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq62 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2119468112 qq9 _ qq65 qq7 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2119468112 _ _ _ qq7
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2119468112 2119468112 qq7)))
     have qq70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ qq69
     have qq71 := OAI.NumberTheory.HeckeWeil.Money.payScale 2119468112 1 qq67 (qq65 + (OAI.NumberTheory.HeckeWeil.Money.scale 4238936224 qq7 + OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 qq8) + qq62 + qq38) qq7 qq70
     have qq72 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 3 0 τ
     have qq73 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq68 qq71 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq72)
     have qq74 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2119468112 qq8
     have qq75 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4238936224 qq7) _ qq74
     have qq76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq65 _ qq75
     have qq77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq62 _ qq76
     have qq78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ qq77
     have qq79 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2119468112 2119468112 qq7
     have qq80 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq8) _ qq79
     have qq81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq65 _ qq80
     have qq82 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq62 _ qq81
     have qq83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ qq82
     have qq84 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq83
     have qq85 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq8
     have qq86 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq85
     have qq87 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq78 qq84 qq86
     have qq88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq37 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2119468112 _ qq25 qq33 qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2119468112 _ qq21 qq24 qq20
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2119468112 qq20)))
     have qq89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq65 + (OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 qq7 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq8) + qq62) _ qq88
     let qq90 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq20 + qq24
     let qq91 := qq90 + qq33
     have qq92 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq91 + qq37) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2119468112 _ _ qq62 qq8 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2119468112 _ qq9 qq65 qq8
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2119468112 _ _ _ qq8 qq74)))
     have qq93 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (log_exp qq8)
     have qq94 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq89 qq92 qq93
     have qq95 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq87 qq94
     have qq96 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq73 qq95
     have qq97 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq57 qq96
     have qq98 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4238936224 qq34
     have qq99 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq35 _ qq98
     have qq100 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq36 _ qq99
     have qq101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq91 _ qq100
     have qq102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq66 _ qq101
     have qq103 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq62 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4238936224 qq65 _ qq9 τ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4238936224 _ _ _ τ
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2119468112 4238936224 τ)))
     let qq104 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq34 + qq35
     let qq105 := qq104 + qq36
     let qq106 := qq91 + qq105
     have qq107 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq106 _ qq103
     have qq108 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (log_exp τ)
     have qq109 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq102 qq107 qq108
     have qq110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq91 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 567869440 _ qq36 qq104 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 567869440 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 567869440 _)))
     let qq111 := OAI.NumberTheory.HeckeWeil.Money.scale 113573888 1 + OAI.NumberTheory.HeckeWeil.Money.scale 6358404336 τ + qq9
     let qq112 := qq111 + qq62
     have qq113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq112 _ qq110
     let qq114 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log qq11)
     let qq115 := qq114 + (OAI.NumberTheory.HeckeWeil.Money.scale 567869440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 567869440 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     have qq116 := OAI.NumberTheory.HeckeWeil.Money.payScale 113573888 5 (qq112 + (qq91 + (qq104 + qq115))) (qq112 + qq106) (log qq11) qq113
     have qq117 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 113573888 113573888 (log qq12)
     have qq118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq34) _ qq117
     have qq119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq115 _ qq118
     have qq120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq91 _ qq119
     have qq121 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq112 _ qq120
     have qq122 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog qq11 5
     have qq123 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq122
     have qq124 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq116 qq121 qq123
     have qq125 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq109 qq124
     have qq126 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2800911440 1135738880 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have qq127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq61 _ qq126
     have qq128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq13 _ qq127
     have qq129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq111 _ qq128
     let qq130 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq34 + OAI.NumberTheory.HeckeWeil.Money.scale 227147776 (log qq12)
     let qq131 := qq91 + (qq130 + (qq114 + (OAI.NumberTheory.HeckeWeil.Money.scale 567869440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))
     have qq132 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq131 _ qq129
     let qq133 := OAI.NumberTheory.HeckeWeil.Money.scale 2800911440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq61
     let qq134 := qq111 + (qq13 + qq133)
     have qq135 := OAI.NumberTheory.HeckeWeil.Money.payScale 567869440 2 (qq134 + qq131) (qq112 + qq131) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq132
     have qq136 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 567869440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have qq137 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 567869440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ qq136
     have qq138 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq114 _ qq137
     have qq139 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq130 _ qq138
     have qq140 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq91 _ qq139
     have qq141 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq112 _ qq140
     have qq142 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq135 qq141
     have qq143 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 567869440 567869440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have qq144 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ qq143
     have qq145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq114 _ qq144
     have qq146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq130 _ qq145
     have qq147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq91 _ qq146
     have qq148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq134 _ qq147
     have qq149 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq142 qq148 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
     have qq150 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2119468112 qq31
     have qq151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq29 _ qq150
     have qq152 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq27 _ qq151
     have qq153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq90 _ qq152
     let qq154 := qq130 + (qq114 + (OAI.NumberTheory.HeckeWeil.Money.scale 1135738880 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have qq155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq154 _ qq153
     have qq156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq134 _ qq155
     have qq157 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2119468112 qq20
     have qq158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq24 _ qq157
     let qq159 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq31
     let qq160 := qq29 + qq159
     let qq161 := qq27 + qq160
     have qq162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq161 _ qq158
     have qq163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq154 _ qq162
     have qq164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq134 _ qq163
     have qq165 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2119468112 2119468112 qq23
     have qq166 := OAI.NumberTheory.HeckeWeil.Money.payRight 2119468112 qq24 (OAI.NumberTheory.HeckeWeil.Money.scale 4238936224 qq23) qq21 qq23 qq165
     have qq167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq161 _ qq166
     have qq168 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq154 _ qq167
     have qq169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq134 _ qq168
     have qq170 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq164 qq169
     have qq171 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ (exp_pos (-τ))
     have qq172 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq3
     have qq173 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq2
     have qq174 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 3
     have qq175 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ qq174
     have qq176 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq175 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr τ)
     have qq177 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tineg (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) τ
     have qq178 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq176 qq177
     have qq179 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ qq178
     have qq180 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq173 qq179
     have qq181 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm qq2 qq19
     have qq182 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq180 qq181
     have qq183 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq172 qq182
     have qq184 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm qq3 _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ qq30
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass qq19 qq2 qq3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ qq19 qq19 _ qq22 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq19)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm qq2 qq3)))
     have qq185 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq183 qq184
     have qq186 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (rexp (-τ))
     have qq187 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq185 qq186
     have qq194 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2119468112 2119468112 qq26
     have qq195 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq160 _ qq194
     have qq196 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq25 _ qq195
     have qq197 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq154 _ qq196
     have qq198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq134 _ qq197
     have qq199 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4238936224 2119468112 qq28
     have qq200 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq159 _ qq199
     let qq201 := OAI.NumberTheory.HeckeWeil.Money.scale 6358404336 qq28
     let qq202 := OAI.NumberTheory.HeckeWeil.Money.scale 4238936224 qq26
     have qq203 := OAI.NumberTheory.HeckeWeil.Money.payRight 2119468112 qq160 (qq201 + qq159) qq202 qq28 qq200
     have qq204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq25 _ qq203
     have qq205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq154 _ qq204
     have qq206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq134 _ qq205
     have qq207 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq198 qq206
     have qq215 := fun (qq208 : 0 < qq30) (qq209 : 0 ≤ qq19) => have qq213 := (fun (qq210 : qq22 ≤ 0) => have qq211 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ qq209 qq210 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq211 qq208 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq213 :)
     have qq216 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ (exp_pos qq8)
     have qq225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq111 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2119466379 _ qq13 qq133 qq12 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2119466379 _ _ _ qq12
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2119466379 qq12)))
     let qq226 := qq25 + (qq202 + (qq201 + qq159))
     let qq227 := qq226 + qq154
     have qq228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq227 _ qq225
     have qq229 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6358404336 2119466379 τ
     have qq230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 113573888 1) _ qq229
     have qq231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq9 _ qq230
     let qq232 := OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 (-τ) + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq12
     let qq233 := qq232 + qq133
     have qq234 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq233 _ qq231
     have qq235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq227 _ qq234
     have qq236 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN qq11 5
     have qq237 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq11
     have qq238 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 4
     have qq239 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq237 qq238
     have qq240 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat qq11 4
     have qq241 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq239 qq240
     have qq242 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq236 qq241
     have qq243 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq242 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr τ)
     have qq244 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq243 (Scale.large sc)
     have qq245 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq228 qq235 qq244
     let qq246 := OAI.NumberTheory.HeckeWeil.Money.scale 113573888 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8477870715 τ + qq9
     have qq247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq246 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2637071440 _ qq133 qq232 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2637071440 _ _ qq61 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 2637071440 _)))
     have qq248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq227 _ qq247
     let qq249 := qq246 + (qq232 + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq61))
     let qq250 := qq249 + qq227
     have qq251 := OAI.NumberTheory.HeckeWeil.Money.payScale 138640 19021 qq250 (qq246 + qq233 + qq227) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq248
     have qq252 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1135738880 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ qq136
     have qq253 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq114 _ qq252
     have qq254 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq130 _ qq253
     have qq255 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq226 _ qq254
     have qq256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq249 _ qq255
     let qq257 := qq130 + (qq114 + (OAI.NumberTheory.HeckeWeil.Money.scale 1135738880 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 567869440 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     let qq258 := qq226 + qq257
     have qq259 := OAI.NumberTheory.HeckeWeil.Money.payScale 138640 4096 qq250 (qq249 + qq258) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) qq256
     have qq260 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have qq261 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq251 qq259 qq260
     have qq262 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq245 qq261
     have qq263 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq50
     have qq264 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq232 _ qq263
     have qq265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq246 _ qq264
     have qq266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq258 _ qq265
     have qq267 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq201 _ qq150
     have qq268 := OAI.NumberTheory.HeckeWeil.Money.payRight 2119468112 (qq201 + qq159) (qq201 + qq32) qq202 qq31 qq267
     have qq269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq25 _ qq268
     have qq270 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq257 _ qq269
     let qq271 := OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq15
     let qq272 := qq246 + (qq232 + qq271)
     have qq273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq272 _ qq270
     have qq276 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 567869440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ qq143
     have qq277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq114 _ qq276
     have qq278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq130 _ qq277
     let qq279 := qq25 + (qq202 + (qq201 + qq32))
     have qq280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq279 _ qq278
     have qq281 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq272 _ qq280
     have qq282 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 567869440 (log qq11)
     have qq283 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 567869440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 567869440 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ qq282
     have qq284 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq130 _ qq283
     have qq285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq279 _ qq284
     have qq286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq272 _ qq285
     have qq287 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
     have qq288 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
     have qq289 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq288 qq237
     have qq290 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq289 (@large X S qqi1 n G)
     have qq291 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq287 qq290
     have qq292 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq281 qq286 qq291
     have qq293 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2119466379 qq12
     have qq294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 (-τ)) _ qq293
     have qq295 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq271 _ qq294
     have qq296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq246 _ qq295
     have qq297 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq279 + (qq130 + qq36)) _ qq296
     have qq298 := OAI.NumberTheory.HeckeWeil.Money.DB.oddSame qq11 2
     have qq299 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq287 qq290
     have qq300 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos qq298 qq299
     have qq301 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 2119466379 _) qq297 qq300
     have qq302 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq292 qq301
     have qq305 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 113573888 113573888 (log τ)
     have qq306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq14 _ qq305
     have qq307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq306
     have qq308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq13 _ qq307
     have qq309 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq246 _ qq308
     have qq310 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq279 + qq105) _ qq309
     have qq311 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq300 qq244
     have qq312 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 113573888 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 113573888 qq105 _ qq279 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113573888 qq104 qq130 qq36 _ qq118))) qq310 qq311
     have qq313 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq25 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4238936224 _ _ qq202 qq28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4238936224 _ qq201 qq32 qq28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2119468112 4238936224 qq28)))
     have qq314 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq105 _ qq313
     let qq315 := qq14 + OAI.NumberTheory.HeckeWeil.Money.scale 227147776 (log τ)
     let qq316 := qq246 + (qq13 + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq315))
     have qq317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq316 _ qq314
     have qq325 := fun (qq318 : 0 < qq22) (qq319 : 0 ≤ qq3) => have qq323 := (fun (qq320 : qq2 ≤ 0) => have qq321 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ qq319 qq320 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq321 qq318 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq323 :)
     have qq326 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ qq173
     have qq327 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
     have qq328 := OAI.NumberTheory.HeckeWeil.Money.DB.addNN _ _ qq326 qq327
     let qq333 := OAI.NumberTheory.HeckeWeil.Money.scale 2119468112 qq28 + qq32
     have qq334 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq333 _ qq194
     have qq335 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq25 _ qq334
     have qq336 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq37 _ qq335
     have qq337 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq316 _ qq336
     have qq338 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 2119468112 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have qq339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq315 _ qq338
     have qq340 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq13 _ qq339
     have qq341 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq246 _ qq340
     let qq342 := qq25 + (qq27 + qq333) + qq37
     have qq343 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq342 _ qq341
     let qq344 := qq246 + (qq13 + (OAI.NumberTheory.HeckeWeil.Money.scale 2283308112 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq315))
     have qq345 := OAI.NumberTheory.HeckeWeil.Money.payScale 2119468112 1 (qq316 + qq342) (qq344 + qq342) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq343
     have qq346 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq25 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2119468112 qq333 _ qq27 qq28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2119468112 _ qq29 qq32 qq28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2119468112 2119468112 qq28)))
     have qq347 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq37 _ qq346
     have qq348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq344 _ qq347
     have qq349 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq345 qq348
     have qq350 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq3
     have qq351 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq2
     have qq352 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ qq351 1
     have qq353 := OAI.NumberTheory.HeckeWeil.Money.DB.addNP _ _ qq326 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
     let qq357 := OAI.NumberTheory.HeckeWeil.Money.scale 2 qq2
     let qq358 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq3
     have qq359 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq358 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 qq2)
     have qq360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ qq359
     have qq361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3 qq2 + qq358) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
     have qq362 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq360 qq361
     have qq366 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + (qq357 + qq358)) (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 qq2 + qq358)) qq2
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ qq2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 qq357 _ qq358 qq2 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 qq2)))
     have qq372 := fun (qq354 : qq3 = qq3) (qq355 : 1 ≤ qq2) => have qq363 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq354 :); have qq364 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ qq357 qq3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq3))) qq362 qq363 :);
       have qq365 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq361 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq358 qq2
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 qq2))) qq355 :); have qq370 := (fun (qq356 : qq357 < qq3) => have qq367 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq366
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq358 _ qq357 qq3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq3))) qq356 :);
       have qq368 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq365 qq367 :); have qq369 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq364 qq368 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq369 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq370 :)
     have qq373 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ qq173
     have qq378 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4100490320 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq306
     have qq379 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq13 _ qq378
     let qq380 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8477870715 τ + qq9
     have qq381 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq380 _ qq379
     have qq382 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ qq381
     have qq383 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 113573888 1
     have qq384 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8477870715 τ) _ qq383
     have qq385 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq9 _ qq384
     let qq386 := qq13 + (OAI.NumberTheory.HeckeWeil.Money.scale 4100490320 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq315)
     have qq387 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq386 _ qq385
     have qq388 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ qq387
     have qq389 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq382 qq388
     have qq390 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2283308112 1817182208 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have qq391 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq315 _ qq390
     have qq392 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq13 _ qq391
     have qq393 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq246 _ qq392
     have qq394 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ qq393
     let qq395 := qq344 + qq38
     have qq396 := OAI.NumberTheory.HeckeWeil.Money.payScale 113573888 16 qq395 (qq246 + qq386 + qq38) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq394
     have qq397 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq396
     have qq398 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq389 qq397
     let qq399 := qq13 + (OAI.NumberTheory.HeckeWeil.Money.scale 4100490320 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq15)
     have qq400 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 65536 (qq380 + qq399 + qq38) qq395 (log τ + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 16 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) qq398
     have qq401 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8477870715 1733 τ
     have qq402 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ qq401
     have qq403 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq9 _ qq402
     have qq404 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq399 _ qq403
     have qq405 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ qq404
     have qq406 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq300 qq244
     have qq407 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right τ) 16 qq406
     have qq408 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq400 qq405 qq407
     have qq409 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3936650320 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have qq410 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq15 _ qq409
     have qq411 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq13 _ qq410
     let qq412 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8477872448 τ + qq9
     have qq413 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq412 _ qq411
     have qq414 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ qq413
     let qq415 := qq412 + qq17 + qq38
     have qq416 := OAI.NumberTheory.HeckeWeil.Money.payScale 16384 10000 qq415 (qq412 + qq399 + qq38) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq414
     have qq417 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113573888 qq412 _ qq17 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113573888 _ _ qq9 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113573888 _ _ _ _ qq383)))
     have qq418 := OAI.NumberTheory.HeckeWeil.Money.payScale 16384 6932 qq415 (OAI.NumberTheory.HeckeWeil.Money.scale 113573888 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8477872448 τ + qq9 + qq17 + qq38) 1 qq417
     have qq419 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq416 qq418 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have qq420 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq408 qq419
     have qq425 := fun (qq1 : ¬qq3 * (qq2 * rexp (-4 * τ)) ≤ rexp (-τ)) => have qq188 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ qq187 qq1 :); have qq189 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq188 :);
       have qq190 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq171 qq189 :); have qq191 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq190 :); have qq192 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq191 :);
       have qq193 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq156 qq170 qq192 :); have qq217 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq215 qq190 qq216 :);
       have qq218 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq217 :); have qq219 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq218 :); have qq220 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq169 qq207 qq219 :);
       have qq221 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq193 qq220 :); have qq222 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq149 qq221 :); have qq223 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq125 qq222 :);
       have qq224 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq97 qq223 :); have qq274 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ (exp_pos (-τ)) qq189 :);
       have qq275 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq266 qq273 qq274 :); have qq303 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq275 qq302 :);
       have qq304 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq262 qq303 :); have qq329 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq325 qq217 qq328 :); have qq330 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq329
       (Scale.card sc) :); have qq331 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq317 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4238936224 _ _ qq316 qq34
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 4238936224 qq105 qq37 _ qq34 qq100)) qq330 :); have qq332 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq312 qq331 :);
       have qq374 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ qq373 qq329 :); have qq375 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq372 qq172 qq374 :);
       have qq376 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq350 _ qq357 _ qq352 qq353 qq375 :); have qq377 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq337 qq349 qq376 :);
       have qq421 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq377 qq420 :); have qq422 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq332 qq421 :); have qq423 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq304 qq422 :);
       have qq424 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq224 qq423 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq424 :)
     exact byContradiction qq425)
  · intro i j
    rw [enlarged_univ hc A sc.power]
    exact hs i j
  · intro i j
    rw [enlarged_univ hc T sc.power]
    exact ht i j

end ArrayData
end SAV.MX.Loc
