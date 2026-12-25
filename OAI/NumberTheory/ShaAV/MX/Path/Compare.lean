-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.MX.Path.Forward
public import OAI.NumberTheory.ShaAV.MX.Path.Translate
public import OAI.NumberTheory.ShaAV.MX.Path.Rank

/-!
# Pair comparison through a common section space
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Jets.Raw Filter MvPowerSeries

namespace SAV.MX.Path

variable [NNData] {X : AV} {A : DynData X} {l : ℕ}

local notation "Grid" => A.u.Grid (2^l)
local notation "σ" => Fin X.g

variable [ArchTorusKit] [X.Algebraic]

private lemma spot_base (z : X) (a : A.Path) (g : Grid) :
    (spot A l z a g).base = A.point l g + z := by
  simp [spot, a.2.1]

private lemma frame_ne [X.Standard] (hl : 2^l ∣ A.u.D) {z : X} (hz : z ∈ A.Z)
    (a : A.Path) (g : Grid) :
    frame X A.b l (spot A l z a g).base ≠ 0 := by
  rw [spot_base, frame, smul_add, A.point_killed, zero_add]
  exact mul_ne_zero (X.normer_ne_zero _ _) (A.avoid_ne hl hz)

variable [NNTheory] [PathKit]

private lemma adm_spot (hl : 2^l ∣ A.u.D) (a : A.Path) (g : Grid) :
    (spot A l 0 a g).Adm A.K := by
  rw [spot, add_zero]
  have h := A.rat _ (A.point_mem hl g)
  exact (((PV.Inf.adm_lift h).add a.2.2 A.defined).rename _).add
    ((X.param.adm_inc A.defined (X.param_defined A.defined) l).rename _) A.defined


variable (W : Draw A l)

private lemma shifted (j k : ℕ) (z : X) (a : A.Path) (s : ProbeSide A.K Grid σ) (i h) :
    (s.side.mat X.wt (A.N l j) k (A.t l j) * (W.pack j).forward z a k) i h =
      coeff (key i) (s.fac i.1.1 ^ A.t l j *
        (frameEval X A.b l (W.m + W.n j)
          ((spot A l z a i.1.1).subst (s.change.extVar σ)) (W.col j h.1) *
        rename Sum.inl (s.change.var () ^ h.2.rev.val))) := by
  rw [s.action _ _ _ _ _ i h (signal W j z a h i.1.1) (fun i' he => by rw [forward, he])]
  have hs := s.change.hs_extVar σ
  rw [signal, subst_mul hs, subst_pow hs, subst_X hs, Change.extVar_inl,
    frameEval_subst _ _ _ _ _ _ hs, map_pow]

variable [X.Standard]

private def target (A : DynData X) (l j : ℕ) := (A.T l - 1 + 1) * A.t l j

private lemma original (a : Bool → A.Path) :
    ∀ᶠ j in atTop, ∀ k, Comes A.b l (target A l j)
      (fun p => spot A l 0 (a p.1) p.2) (fun d => (W.pack j).forward 0 (a d) k) := by
  let x := fun p : Bool × Grid => spot A l 0 (a p.1) p.2
  filter_upwards [W.good] with j hj k h
  have he : W.m + W.n j ≤ target A l j := by
    rw [hj.degree]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)

  refine ⟨_, space_mono A.b l x (fun _ => frame_ne W.dvd A.zero_mem _ _) he
    (out_mem A.b l x (W.col_mem j h.1) (MvPowerSeries.X () ^ h.2.rev.val)),
    fun d i => ?_⟩
  dsimp only
  rw [forward, signal, out, map_pow, rename_X]

variable [ShiftLaw] {z : X} (hz : z ∈ A.Z) (a b : Bool → A.Path)
variable (c : Change A.K) {y : X.Arc Unit} (hy : y.Adm A.K)
variable (h : ∀ d, X.lift z + (b d).1.subst c.var = (a d).1 + y)

include hz hy h

private lemma transformed :
    ∃ s : Bool → ProbeSide A.K Grid σ,
      ∀ᶠ j in atTop, ∀ k, Comes A.b l (target A l j)
        (fun p => spot A l 0 (a p.1) p.2)
        (fun d => (s d).side.mat X.wt (A.N l j) k (A.t l j) *
          (W.pack j).forward z (b d) k) := by
  let x := fun p : Bool × Grid => spot A l 0 (a p.1) p.2
  have he (p : Bool × Grid) :
      (spot A l z (b p.1) p.2).subst (c.extVar σ) = moved x y p := by
    dsimp only [spot, moved, x, Change.extVar]
    rw [← pathPoint_subst _ _ _ c.cc, PV.Inf.add_subst, PV.Inf.subst_lift,
      PV.Inf.lift_add, add_assoc, h, ← add_assoc, add_zero]
    rw [pathPoint, pathPoint, PV.Inf.add_rename, add_right_comm]
  have hx' (p) : frame X A.b l (moved x y p).base ≠ 0 := by
    rw [← he]
    exact frame_ne W.dvd hz _ _
  obtain ⟨u,hA,hU,hm⟩ := translate A.b l (A.T l - 1) x y
    (fun _ => frame_ne W.dvd A.zero_mem _ _) hx' A.defined A.pole.mem
    (fun _ => adm_spot W.dvd _ _) hy
  let s (d) : ProbeSide A.K Grid σ :=
    ⟨c, fun g => u (d,g), fun _ => hA _, fun _ => hU _⟩
  refine ⟨s, ?_⟩
  filter_upwards [W.good] with j hj k q
  have hd : W.m + W.n j = (A.T l - 1) * A.t l j := hj.degree
  have hf := W.col_mem j q.1
  rw [hd] at hf
  refine ⟨_, hm _ _ hf (c.var () ^ q.2.rev.val), fun d i => ?_⟩
  dsimp only
  rw [shifted, hd, Pi.mul_apply, out, ← he]
  rfl


lemma compare (hl : 2^l = A.u.D) (e : Fin A.u.dim)
    (ha₀ : a false = A.still) (ha₁ : a true = A.axis e) :
    ∃ p, ∀ᶠ j in atTop, Step (W.pack j) z (b false) (b true) e j p := by
  obtain ⟨s,hs⟩ := transformed W hz a b c hy h
  obtain ⟨p,hp⟩ := margin (s true).symm
  obtain ⟨q,hq⟩ := margin (s false)
  refine ⟨max p q, ?_⟩
  filter_upwards [hs, original W a, identity W, A.dimension_bound l]
    with j hu hv hid hd k
  refine ⟨_, _, hp _ (le_max_left ..) j k, hq _ (le_max_right ..) j k, ?_⟩

  let I := Row Grid X.wt (A.N l j) k
  let F (z : X) (a : A.Path) : Matrix I I ℂ := (W.pack j).forward z a k
  let M (s : ProbeSide A.K Grid σ) : Matrix I I ℂ :=
    s.side.mat X.wt (A.N l j) k (A.t l j)
  let ε := 1 / A.u.P ^ (20 * Param.A)
  let D := Module.finrank ℂ (X.forms (4^l * target A l j))
  let E := M (s true) * F z (b true) -
    F 0 (a true) * (M (s false) * F z (b false))
  have hr : Fintype.card I + E.rank ≤ k * D := by
    have hh := rank_bound (hv k) (hu k) (by rw [ha₀]; exact hid k)
    exact hh

  have hinv : M (s true).symm * M (s true) = 1 :=
    mul_eq_one_comm.mp ((s true).mul_symm ..)
  change ((F z (b true) -
    M (s true).symm * F 0 (A.axis e) * M (s false) * F z (b false)).rank : ℝ) ≤
    ε * Fintype.card I
  have hm : M (s true).symm * E = F z (b true) -
      M (s true).symm * F 0 (A.axis e) * M (s false) * F z (b false) := by
    unfold E
    simp only [mul_sub, ← mul_assoc, hinv, one_mul, ha₁]
  rw [← hm]
  refine le_trans (Nat.cast_le.mpr (Matrix.rank_mul_le_right _ _)) ?_
  rw [← add_le_add_iff_left (Fintype.card I : ℝ), ← Nat.cast_add, ← one_add_mul]
  refine (Nat.cast_le.mpr hr).trans ?_
  have hc : Fintype.card I = Fintype.card (A.Slot l j) * k := by
    change Fintype.card (A.Slot l j × Fin k) = _
    rw [Fintype.card_prod, Fintype.card_fin]
  rw [hc, Nat.cast_mul, Nat.cast_mul, mul_comm (k : ℝ), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  (suffices qqq0 : DynData.defect A l ≤ ε → Nat.cast D ≤ (1 + ε) * Nat.cast (Fintype.card (DynData.Slot A l j)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq1 := @congrArg _ Prop _ _ (fun _a => _a ≤ ε) (DynData.defect_full _ hl)
      let qq3 := ParamV.P A.u
      let qq4 := qq3 ^ 40000
      let qq5 := Real.log qq4
      let qq6 := A.u.base
      let qq7 : ℝ := Nat.cast qq6.t
      let qq8 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * qq7
      let qq9 := OAI.NumberTheory.HeckeWeil.Money.scale 34000000 qq8
      have qq10 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq9 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq5)
      let qq11 := Real.log qq3
      let qq12 : ℝ := Nat.cast (Param.r qq6)
      let qq13 := Real.log qq12
      let qq14 := OAI.NumberTheory.HeckeWeil.Money.scale 34000000 qq13
      let qq15 := OAI.NumberTheory.HeckeWeil.Money.scale 380000 qq11 + qq14
      have qq16 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq15 _ qq10
      let qq17 := qq4⁻¹
      let qq18 := Real.log qq17
      let qq19 := qq3 ^ 380000
      let qq20 := Real.log qq19
      let qq21 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq20
      let qq22 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq18 + qq21
      let qq23 := qq19⁻¹
      let qq24 := Real.log qq23
      let qq25 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ qq7)
      let qq26 := OAI.NumberTheory.HeckeWeil.Money.scale 34000000 qq25
      let qq27 := OAI.NumberTheory.HeckeWeil.Money.scale 340000 (Real.log (qq12 ^ 100)) + qq26
      let qq28 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq24 + qq27
      let qq29 := qq22 + qq28
      have qq30 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq29 _ qq16
      have qq31 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 380000 40000 qq11
      have qq32 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq14 _ qq31
      let qq33 := qq9 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq5
      have qq34 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq33 _ qq32
      have qq35 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq29 _ qq34
      let qq36 := OAI.NumberTheory.HeckeWeil.Money.scale 420000 qq11 + qq14
      have qq37 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 40000 (qq15 + qq33 + qq29) (qq36 + qq33 + qq29) qq11 qq35
      have qq38 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog qq3 40000
      have qq39 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq38
      have qq40 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq30 qq37 qq39
      have qq41 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq18
      have qq42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq21 _ qq41
      have qq43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq28 _ qq42
      let qq44 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq5
      let qq45 := qq9 + qq44
      let qq46 := qq36 + qq45
      have qq47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq46 _ qq43
      have qq48 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (Real.log_inv qq4)
      have qq49 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payNeg 1 _ _ qq5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq29 qq5
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq33 _ qq36 qq5 qq10))) qq47 qq48
      have qq50 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq40 qq49
      let qq51 := OAI.NumberTheory.HeckeWeil.Money.scale 2 qq18
      let qq52 := qq51 + qq21
      let qq53 := qq52 + qq28
      have qq54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq53 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 380000 _ qq36 qq45 qq11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 380000 _ _ qq14 qq11
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40000 380000 qq11)))
      let qq55 := OAI.NumberTheory.HeckeWeil.Money.scale 40000 qq11
      let qq56 := qq55 + qq14 + qq45
      have qq57 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 380000 (qq56 + qq53) (qq46 + qq53) qq11 qq54
      have qq58 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq56 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq52 _ qq28 qq20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq21 _ qq51 qq20
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq20)))
      have qq59 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog qq3 380000
      have qq60 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq57 qq58 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq59)
      have qq61 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq24
      have qq62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq27 _ qq61
      have qq63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq51 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq20) _ qq62
      have qq64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq56 _ qq63
      have qq65 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq20
      have qq66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq51 _ qq65
      let qq67 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq24
      let qq68 := qq67 + qq27
      have qq69 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq68 _ qq66
      have qq70 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq56 _ qq69
      have qq71 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq70
      have qq72 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (Real.log_inv qq19)
      have qq73 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq64 qq71 qq72
      have qq74 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 34000000 qq13
      have qq75 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq55 _ qq74
      have qq76 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq45 _ qq75
      let qq77 := qq52 + qq68
      have qq78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq77 _ qq76
      let qq79 := qq55 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq13
      let qq80 := qq79 + qq45
      have qq81 := OAI.NumberTheory.HeckeWeil.Money.payScale 340000 100 (qq80 + qq77) (qq56 + qq77) qq13 qq78
      have qq82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq52 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340000 qq27 _ qq67 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340000 _ _ qq26 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 340000 340000 _)))
      have qq83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq80 _ qq82
      have qq84 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq81 qq83 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog qq12 100))
      have qq85 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq73 qq84
      have qq86 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq60 qq85
      have qq87 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq50 qq86
      let qq88 := OAI.NumberTheory.HeckeWeil.Money.scale 680000 (Real.log (qq12 ^ 100))
      let qq89 := qq52 + (qq67 + (qq88 + qq26))
      have qq90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq89 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 34000000 _ qq45 qq79 qq8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 34000000 _ qq9 qq44 qq8
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 34000000 qq8)))
      have qq91 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 34000000 34000000 qq25
      have qq92 := OAI.NumberTheory.HeckeWeil.Money.payRight 34000000 qq26 (OAI.NumberTheory.HeckeWeil.Money.scale 68000000 qq25) qq88 qq25 qq91
      have qq93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq67 _ qq92
      have qq94 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq52 _ qq93
      let qq95 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq8 + qq44
      have qq96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq79 + qq95) _ qq94
      have qq97 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm qq7 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq98 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
      have qq99 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ qq97 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ qq98)
      have qq100 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq90 qq96 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq99)
      have qq101 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ qq7 qq98
      have qq102 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq12
      have qq103 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 qq6.t
      have qq104 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq103 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ qq7 qq7 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq7)))
      have qq105 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ qq102 qq104
      have qq106 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq105 (Param.r_eq qq6)
      have qq107 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq106
      have qq108 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq101 qq107
      have qq109 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq96 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 34000000 _ _ qq89 qq13 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 34000000 qq79 _ qq95 qq13 qq75)) qq108
      have qq110 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq100 qq109
      have qq111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq77 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340000 _ qq15 qq95 qq11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340000 qq55 _ qq14 qq11
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40000 340000 qq11)))
      have qq112 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ qq12 qq101 qq107)
      have qq113 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X A.u) 100
      have qq114 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq12 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ qq113 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ qq12 qq12 _ _ qq102 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat qq12 99))
      have qq115 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq3
      have qq116 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq114 qq115
      have qq117 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq116 (@And.left _ _ (@ParamV.P_bounds _))
      have qq118 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq112 qq117
      have qq119 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340000 qq77 qq89 _ _ qq82) qq111 qq118
      have qq127 := fun (qq120 : 0 < qq19) (qq121 : 0 ≤ qq3) => have qq125 := (fun (qq122 : qq3 ≤ 0) => have qq123 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 379999 qq121 qq122 :);
        (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq123 qq120 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq125 :)
      have qq134 := fun (qq128 : 0 < qq23) => have qq132 := (fun (qq129 : qq19 ≤ 0) => have qq130 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np (OAI.NumberTheory.HeckeWeil.Money.DB.invSame qq19) qq129 :);
        (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq130 qq128 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq132 :)
      have qq135 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN qq3 20000
      have qq136 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame qq4) qq135
      have qq137 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN qq3 (190 * Param.A)
      have qq138 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul 190 Param.A
      have qq139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 189
      have qq140 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1999
      have qq141 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq139 qq140
      have qq142 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 189 0 1999 0 379999 0 rfl
      have qq143 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq141 qq142
      have qq144 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (Nat.cast 190 * Nat.cast 2000) _ qq138 qq143
      have qq145 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq115 qq144
      have qq146 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat qq3 379999
      have qq147 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq145 qq146
      have qq148 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq137 qq147
      have qq149 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq148
      have qq150 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) qq149
      have qq151 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' qq23
      have qq152 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq150 qq151
      have qq153 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ _) qq152
      have qq154 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN qq3 (20 * Param.A)
      have qq155 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul 20 Param.A
      have qq156 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19
      have qq157 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq156 qq140
      have qq158 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 19 0 1999 0 39999 0 rfl
      have qq159 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq157 qq158
      have qq160 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (Nat.cast 20 * Nat.cast 2000) _ qq155 qq159
      have qq161 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq115 qq160
      have qq162 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat qq3 39999
      have qq163 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq161 qq162
      have qq164 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq154 qq163
      have qq165 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq164
      have qq166 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) qq165
      have qq167 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' qq17
      have qq168 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq166 qq167
      have qq169 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ _) qq168
      have qq170 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq153 qq169
      have qq175 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN qq12 50
      have qq176 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq175 qq117
      have qq181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq68 _ qq42
      let qq182 := qq15 + qq95
      have qq183 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (qq22 + qq68) qq77 qq182 qq18 qq181
      have qq184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq22 _ qq62
      have qq185 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (qq22 + qq68) qq29 qq182 qq24 qq184
      have qq187 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 34000000 qq8
      have qq188 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq44 _ qq187
      have qq189 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq15 _ qq188
      have qq190 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq29 _ qq189
      have qq200 := fun (qq191 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
        (qq192 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
        have qq194 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq191 :); have qq195 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) qq192 :); have qq198 := (fun (qq193 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
        have qq196 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq195 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) qq193) :); have qq197 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq194 qq196 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ qq197 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq198 :)
      have qq201 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq200 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have qq202 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
      have qq203 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
      have qq204 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have qq205 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
      have qq206 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq205 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have qq207 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ qq203 qq206
      have qq208 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq207 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
      have qq209 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq202 qq208
      have qq210 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ qq209
      have qq211 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq7
      have qq212 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq210 qq211
      have qq213 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq212 (Param.t_big qq6)
      have qq214 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq213
      have qq215 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ qq201 qq214
      have qq216 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 34000000 _) qq190 qq215
      have qq221 := fun (qq2 : ¬1 / qq3 ^ (190 * Param.A) ≤ 1 / qq3 ^ (20 * Param.A)) => have qq171 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ qq170 qq2 :); have qq172 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq171 :);
        have qq173 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq136 qq172 :); have qq174 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq134 qq173 :);
        have qq177 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq127 qq174 qq176 :); have qq178 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 40000 qq177 :); have qq179 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos
        (OAI.NumberTheory.HeckeWeil.Money.DB.invSame qq4) qq178 :); have qq180 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ qq179 qq172 :); have qq186 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq183 qq185 qq180 :);
        have qq217 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq186 qq216 :); have qq218 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq119 qq217 :); have qq219 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq110 qq218 :);
        have qq220 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq87 qq219 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq220 :)
      have qq222 := Eq.mpr (id qq1) (id (Classical.byContradiction qq221))
      exact qqq0 qq222); intro hε)
  refine (hd _ ?_).trans (mul_le_mul_of_nonneg_right (by gcongr) (Nat.cast_nonneg _))
  rw [target, add_mul, one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)

end SAV.MX.Path
