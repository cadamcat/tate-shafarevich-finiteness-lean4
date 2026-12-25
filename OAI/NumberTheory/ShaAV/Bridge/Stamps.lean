-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Bridge.Terms
public import OAI.NumberTheory.ShaFiniteness.Op.VPlace
import OAI.NumberTheory.ShaFiniteness.Spec.Events
import OAI.NumberTheory.ShaFiniteness.Pad.Transport

/-!
# Reduction stamps and offsets

Adapted from `ShaFiniteness.Spec.{Stamps,Table}`. Choose ordinary
offsets as a function of the place rather than embedding: stamps
conjugate thanks to local-center covariance and, since both the point
(twisted) and offset (untwisted) are defined over K, can be moved
between embeddings for the same place.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness.Seed

variable {X : AV} {F : Amb} {d : X.Defined F}
variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes} {m : Mark X u}
variable {e : Pad p} {K : Amb} [NumberField K]
variable {T : Twist (X.auto d)} {P : X} {x : u.Γ}

lemma Stamp.scale (h : Stamp m e T P x) (n : ℤ) :
    Stamp m e (T.scale n) (n • P) (n • x) := by
  rw [Stamp] at h
  rw [Stamp, Twist.scale_ctr, ← smul_sub, map_zsmul, h, map_zsmul, map_zsmul]

lemma Stamp.offset (h : Stamp m e T P x) (y : u.Γ) :
    Stamp m e T (P + mark m y) (x + y) := by
  rw [Stamp] at h
  rw [Stamp, add_sub_right_comm, map_add, h, map_add, map_add]

variable (facts : Facts X) (hs : ∀ e : Pad p, X.slack (.fin e) = 1)

section
variable [MetricKit] [X.Standard] [X.Algebraic]
include facts hs

lemma Stamp.move (h : Stamp m e T P x) {e' : Pad p} (g : fixer F)
    (hi : ∀ z, ‖e' (g.val z)‖ = ‖e z‖) {y : u.Γ}
    (hy : (X.auto d).act g (mark m x) = mark m y) :
    Stamp m e' T (T.act g P) y := by
  rw [Stamp, red_eq (hs _)] at h ⊢
  rwa [← hy, ← T.cov _ _ g hi, T.sub_act, X.auto_act,
    facts.move e _ (d g.property) hi]

lemma hit (t : Term (X.auto d)) (g : fixer F) {e' : Pad p}
    (he : ∀ z, ‖e (g.val z)‖ = ‖e' z‖) {v w y : u.Γ}
    (ver : Stamp m e' t.T t.ver v) (hor : Stamp m e t.T t.hor w)
    (hy : (X.auto d).act g (mark m y) = mark m w) :
    X.chord (.fin e') (t.arg g - mark m (v - y)) 0 < 1 := by
  have hi (z) : ‖e' ((g⁻¹).val z)‖ = ‖e z‖ :=
    (he _).symm.trans (by change ‖e (g.val (g.val.symm z))‖ = _; simp)
  have h' := hor.move facts hs g⁻¹ hi (y := y) (by rw [← hy, Action.act_inv_act])
  rw [X.chord_sub_zero (hs _), ← red_eq (hs _), map_sub, map_sub,
    ← ver, ← h', ← map_sub, sub_sub_sub_cancel_right]
  rfl

private lemma place_choice (le : F ≤ K) (hd : T.Defined K P)
    (hx : ∀ t, (X.auto d).Defined K (mark m t)) (v : VPlace K p) :
    ∃ x, ∀ e : Pad p, v = VPlace.mk (padRes K e) →
      (∃ y, Stamp m e T P y) → Stamp m e T P x := by
  by_cases h : ∃ (e : Pad p), v = VPlace.mk (padRes K e) ∧ ∃ x, Stamp m e T P x
  · obtain ⟨e, rfl, x, he⟩ := h
    refine ⟨x, fun e' he' _ => ?_⟩
    obtain ⟨g, hg, hi⟩ := Pad.absTransport K e e' fun z hz => VPlace.mk_eq_mk.mp he' ⟨z,hz⟩
    let i : fixer F := ⟨g, hg.mono le⟩
    have he := he.move facts hs i hi (hx x i hg)
    rwa [hd i hg] at he
  · exact ⟨0, fun e he h' => (h ⟨e, he, h'⟩).elim⟩

end

namespace Catalog

variable (C : Catalog d S p m)

def Success (e : Pad p) (q : Fin u.d → u.Γ) : Prop :=
  ∀ i, Stamp m e (C.twist (.inl i)) (C.point (.inl i)) (q i)

def Flash (j : Job u) (ℓ : Bool) (e : Pad p) : Prop :=
  Stamp m e (C.twist (.inr j)) (C.point (.inr j)) (j.shift ℓ)

variable {C} {q : Fin u.d → u.Γ}

lemma Success.ver (h : C.Success e q) (j : Job u) (k) :
    Stamp m e (C.terms j k).T (C.terms j k).ver (C.code.ver j q k) := by
  cases k with
  | none =>
    simp only [terms, fekete, twist, Encoding.ver, Stamp, Twist.scale_ctr, scale,
      Sum.elim_inr, Job.weight, Finset.sum_smul, mul_smul,
      ← Finset.sum_sub_distrib, ← smul_sub, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul]
    exact congrArg _ (h i)
  | some k => exact ((h (C.code.row k).i).scale _).offset _

lemma Success.hor (h : C.Success e q) {j : Job u} {ℓ : Bool} (hf : C.Flash j ℓ e) (k) :
    Stamp m e (C.terms j k).T (C.terms j k).hor (C.code.hor j q ℓ k) := by
  cases k with
  | none => exact hf
  | some k => exact (h (C.code.row k).i).scale _

lemma Holds.flash (h : C.Holds K) (j : Job u) (ℓ : Bool) :
    Often K u.f (C.Flash j ℓ) :=
  (C.rates (.inr j) ℓ).mono (h _)

variable [MetricKit] [X.Standard] [X.Algebraic]
include facts hs

lemma Holds.success (h : C.Holds K) :
    ∃ q : VPlace K p → Fin u.d → u.Γ,
      Often K (1 - (u.P ^ 100)⁻¹) (fun e => C.Success e (q (VPlace.mk (padRes K e)))) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q3 := fun (q1 : Fin (ParamV.d u)) => @Often.mono _ _ (@nf _ _ u d S p m C (Sum.inl q1)) qi1 _ (fun e => ∃ y, Stamp m e (twist C (Sum.inl q1)) (C.point (Sum.inl q1)) y) _ (@rates _ _ u d S p m C (Sum.inl q1)) (h (Sum.inl q1))
   have q4 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
   have q5 := @congrArg _ Prop _ _ (fun _a => Nat.cast _a * (ParamV.P u ^ 200)⁻¹ ≤ (ParamV.P u ^ 100)⁻¹ :) (Fintype.card_fin (ParamV.d u))
   let q7 : ℝ := Nat.cast (ParamV.d u)
   let q8 := (ParamV.P u ^ 200)⁻¹
   let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (ParamV.P u ^ 200)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q8)
   let q10 := Real.log (q8 * q7)
   let q11 := q9 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q7))
   let q12 := ParamV.P u ^ 100
   have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 (Real.log q12)
   let q14 := Real.log q12⁻¹
   have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q14) _ q13
   let q16 := Real.log (ParamV.P u)
   let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q16
   have q18 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q17 _ q15
   have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q18
   let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q12) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q14
   have q21 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 100 (q17 + q20 + q11) (OAI.NumberTheory.HeckeWeil.Money.scale 400 q16 + q20 + q11) q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200 _ _ q11 q16
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200 q17 _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 200 200 q16)))
   have q22 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 100
   have q23 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q22
   have q24 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q19 q21 q23
   have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Real.log q12)
   have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q14) _ q25
   have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 400 q16) _ q26
   have q28 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q27
   have q29 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q28
   have q30 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q12)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q14)
   have q31 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 400 q16) _ q30
   have q32 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q31
   have q33 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (Real.log_inv q12)
   have q34 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q29 q32 q33
   let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q12) + OAI.NumberTheory.HeckeWeil.Money.scale 2 q14
   let q36 := q17 + q35
   have q37 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 200 (q36 + q11) (OAI.NumberTheory.HeckeWeil.Money.scale 400 q16 + q35 + q11) q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200 _ _ q11 q16
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200 q17 _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 200 200 q16)))
   have q38 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log (ParamV.P u ^ 200) :)
   have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q8)) _ q38
   have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q7)) _ q39
   have q41 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q40
   have q42 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200
   have q43 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q37 q41 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q42)
   have q44 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q34 q43
   have q45 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q24 q44
   have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Real.log q8)
   have q47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (ParamV.P u ^ 200)) :) _ q46
   have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q7)) _ q47
   have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q48
   have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q8)) _ q38
   have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q7)) _ q50
   have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q51
   have q53 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q52
   have q54 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (Real.log_inv (ParamV.P u ^ 200 :))
   have q55 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q49 q53 q54
   have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q7)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q10)
   have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (ParamV.P u ^ 200)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q8) :) _ q56
   have q58 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q57
   have q59 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log q7)
   have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q10) _ q59
   have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q9 _ q60
   have q62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q61
   have q63 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q36 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q9 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q46))) q62
   have q64 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (ParamV.P u) 50
   have q65 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q12) q64
   have q66 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 200
   have q67 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q68 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199
   have q69 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q67 q68
   have q70 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199
   have q71 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q69 q70
   have q72 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q66 q71
   have q73 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q72
   have q74 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q73
   have q75 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q7 q8
   have q76 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q74 q75
   have q77 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 100
   have q78 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
   have q79 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q67 q78
   have q80 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 99
   have q81 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q79 q80
   have q82 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q77 q81
   have q83 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q82
   have q84 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q76 q83
   let q92 := q9 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q7))
   have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q92 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q35 _ q17 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
   have q101 := fun (q94 : 0 < q8 * q7) (q95 : 0 ≤ q8) => have q99 := (fun (q96 : q7 ≤ 0) => have q97 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q95 q96 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q97 q94 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q99 :)
   have q102 := OAI.NumberTheory.HeckeWeil.Money.DB.invSame (ParamV.P u ^ 200 :)
   have q103 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (ParamV.P u) 100
   have q104 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q102 q103
   have q106 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq q7 _ q7 q12 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q82)
     (@ParamV.d_real u))
   have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log q12)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q14)
   have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q17 _ q109
   have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q92 _ q110
   have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q17 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log q12) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q14)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q9 q10 q56)
   have q120 := fun (q6 : (¬q7 * (ParamV.P u ^ 200)⁻¹ ≤ (ParamV.P u ^ 100)⁻¹ :)) => have q85 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q84 q6 :); have q86 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q85 :);
     have q87 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q65 q86 :); have q88 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q87 :); have q89 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q88 :);
     have q90 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q58 q63 q89 :); have q91 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q55 q90 :); have q105 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q101 q87 q104 :);
     have q107 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q105 q106 :); have q108 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q62 q93 q107 :); have q113 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q105 q106 :);
     have q114 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q12) q113 :); have q115 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q114 q86 :);
     have q116 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q111 q112 q115 :); have q117 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q108 q116 :); have q118 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q91 q117 :);
     have q119 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q45 q118 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q119 :)
   have q121 := @sub_le_sub _ _ _ q4 _ _ _ _ (@le_rfl ℝ Real.instPreorder 1) (Eq.mpr (id q5) (Classical.byContradiction q120))
   have q128 := fun (q122 : Pad p) (q123 : ∀ (i : Fin (ParamV.d u)), ∃ y, Stamp m q122 (twist C (Sum.inl i)) (C.point (Sum.inl i)) y) (q124 : Fin (ParamV.d u)) => have q125 := (Action.Defined.mono (@defined _ _ d S u p m C (Sum.inl q124))
     (h (Sum.inl q124)) :); have q126 := (@place_choice _ _ d _ _ _ _ qi1 _ _ facts hs qi2 qi3 qi4 (@le _ _ d _ _ _ _ _ _ h) q125 (@fix _ _ d _ _ _ _ _ _ h) (VPlace.mk (padRes K q122)) :);
     (Classical.choose_spec q126 _ (@rfl _ _) (q123 q124) :)
   have q129 := @place_choice _ _ d u p m _ qi1
   have q130 := @le _ _ d _ _ _ _ _ _ h
   have q131 := @Action.Defined.mono F
   have q132 := @defined _ _ d S u p m C
   have q133 := @fix _ _ d _ _ _ _ _ _ h
   have q134 := @Often.imp _ qi1 _ _ (fun e => Success C e fun i => Classical.choose (q129 facts hs q130 (q131 (q132 (Sum.inl i)) (h (Sum.inl i))) q133 (VPlace.mk (padRes K e)))) _ _ (@Spec.every _ qi1 _ _ _ _ _ q3) q121 q128
   exact @Exists.intro (VPlace (↥K) p → Fin (ParamV.d u) → ParamV.Γ u) ((fun q => Often K (1 - (ParamV.P u ^ 100)⁻¹) fun e => Success C e (q (VPlace.mk (padRes K e))) : ((VPlace (↥K) p → Fin (ParamV.d u) → ParamV.Γ u) → Prop)) :)
     (fun v i => Classical.choose (q129 facts hs q130 (q131 (q132 (Sum.inl i)) (h (Sum.inl i))) q133 v)) q134)

end Catalog

end SAV.Bridge
