-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Vane

public import OAI.NumberTheory.ShaFiniteness.Activation.Inertia
public import OAI.NumberTheory.ShaFiniteness.Activation.Transfer
public import OAI.NumberTheory.ShaFiniteness.Activation.Interest
public import OAI.NumberTheory.ShaFiniteness.Direct.WarpAPI

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 4096

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Stage Obj OAI.NumberTheory.RankCircuits EC Param Function Filter Activation MeasureTheory


namespace Activation

variable {E : Geo} {u : Param} {D : ActData E u}
variable {M : Type} {q : ℚ}
variable {W : WC D.script.wt} [W.Sound]
variable (P : Plate D.script W (actSlot q))

private lemma rr (D : Script) (q r) : (actSlot q).ram D r = 6 * diffLog D.K r := by
  rw [OAI.NumberTheory.RankCircuits.Square.Stamp.ram, actSlot_t, actSlot_a,
    mul_right_comm, mul_div_cancel_right₀ _ (scale_pos q).ne']

def rows (D : Script) := Finset.range (Module.finrank ℚ D.K + 1)

/-- The canonical lattice shrunk per the extra rows. -/
structure Harness (g : Gauge D.script) (L : P.Bases) : Prop where
  ok : g.OK
  fin : ∀ᶠ v in cofinite, L v = P.base v
  le (v) : L v ≤ P.base v
  ram (v) : (P.enf v).down ((actSlot q).ram D.script v.1) ≤ L v
  extra (v) : ∀ i ∈ rows D.script, (P.hot v (g.extra i)).Sends (L v) (P.base v)

variable [FlagTheory.{1}]

/-- Comparison hypotheses at nonexceptional ramified places.
The indicated `X` witnesses path-invariance up to a small error. -/
def Bridge (S : Switch D.arena M) (g : Gauge D.script) (B : D.script.Bop)
    (Ω : F P.obj.Cut) : Prop :=
  ∀ (v : FinPlace D.K), D.arena.Hot v.1 →
    ∃ X : D.script.Bop, X.Rat ∧ X.IntegralAt v.2 ∧ Bijective (P.act X) ∧
      (¬S.Involved v.2 → X = B) ∧
      gap (unwarp (P.act B) Ω) (unwarp (P.act X) Ω) ≤ fringe u q ∧
      ∃ C : ℕ → D.script.Bop, (∀ i, (C i).Local v.2 ∧ (C i).BlockConst v.2) ∧
        (∑ i ∈ rows D.script, C i * g.G i) * X = g.G 0

variable {S : Switch D.arena M} {g : Gauge D.script} {B : D.script.Bop}
variable {L : P.Bases} {Ω : F P.obj.Cut}

open Classical in
private lemma local_tally
    (full : P.Full) (vol : P.obj.vol ≤ scale q)
    (hl : Harness P g L)
    (br : Bridge P S g B Ω)
    {x y : F P.obj.Cut}
    (hx : Simple x) (hy : Simple y)
    (ox : x = warp (P.act (g.G 0)) (unwarp (P.act B) Ω))
    (oy : y = warp (P.act (g.G 0)) Ω)
    (v : FinPlace D.K) :
    (∫ t in Set.Ioc (-3*C0) (2*C0),
      (P.gainAt v (P.base v) (cut x t) - P.gainAt v (L v) (cut y t))) ≤ interest q S v := by
  let δ := (actSlot q).ram D.script v.1
  have hr : δ = 6 * diffLog D.K v.1 := rr _ _ _
  have nn : 0 ≤ δ := hr.symm ▸ (mul_nonneg (by norm_num) (diffLog_nonneg ..))
  let I := Set.Ioc (-3*C0) (2*C0)
  have hint : Integrable (fun t =>
      P.gainAt v (P.base v) (cut x t) - P.gainAt v (L v) (cut y t)) (volume.restrict I) :=
    (hx.integrableOn (P.gainAt v _)).sub (hy.integrableOn (P.gainAt v _))
  by_cases hot : D.arena.Hot v.1
  · obtain ⟨X,a,b,bx,off,close,C,c,id⟩ := br v hot
    let z := unwarp (P.act X) Ω
    let r := warp (P.act (g.G 0)) z

    have k t : (P.act X).map (cut z t) ≤ cut Ω t := by
      rw [cut_unwarp bx, Hom.map_comap_of_surjective bx.2]
    calc
      _ ≤ ∫ t in I, δ * gap (cut x t) (cut r t) := by
        refine integral_mono hint
          (((integrable_gap_cut x r).const_mul δ).restrict) (fun t => ?_)
        rw [oy, cut_warp (hl.ok.bijective _), cut_warp (hl.ok.bijective _)]
        exact P.gainAt_inertia v full nn (hl.ram _) (hl.le _) hl.ok _ (hl.extra _)
          a b (k t) _ c id
      _ ≤ δ * gap x r := by
        rw [integral_const_mul, ← integral_gap_cut]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_gap_cut ..)
          (.of_forall fun _ => gap_nonneg ..)) nn
      _ ≤ interest q S v := by
        rw [interest_hot _ _ hot, ← hr, ox, gap_warp]
        refine mul_le_mul_of_nonneg_left ?_ nn
        split
        · exact close
        · rename_i h
          rw [← off h, gap_self]
  · calc
      _ ≤ ∫ _ : ℝ in I, δ * scale q := by
        refine integral_mono hint (integrable_const _) (fun t => ?_)
        refine (sub_le_self _ ?_).trans
          ((P.gainAt_can_le v full nn _).trans
            (mul_le_mul_of_nonneg_left ((cut x t).len_le_vol.trans vol) nn))
        exact Tower.Sub.idx_nonneg _ ((hl.le _).trans (P.le_enf v))

      _ = interest q S v := by
        have vI : volume.real I = 5*C0 := by
          rw [Real.volume_real_Ioc]; norm_num [C0]
        rw [setIntegral_const, vI, smul_eq_mul, hr]
        by_cases h : v.1 ∈ D.arena.exc
        · rw [interest_exc _ _ h]; ring
        · have unram : Unram D.K v.1 := by_contra fun e => hot ⟨h,e⟩
          rw [interest_unram _ _ unram, unram.diffLog_eq]; ring

set_option maxHeartbeats 4000000 in
/-- Canonical tally transfer through the gauge and the actual switch. -/
theorem launch
    (full : P.Full) (vol : P.obj.vol ≤ scale q)
    (hl : Harness P g L)
    (br : Bridge P S g B Ω)
    (b : Bijective (P.act B)) (rb : B.Rat)
    (bc : Commute B (g.G 0))
    {w : ℝ} (low : (P.sep w).Fee (P.sep w) (P.act B) (scale q * u.X ^ 39))
    (tin : SimpleOn (P.can w).stock (warp (P.act (g.G 0)) Ω)) :
    tally (P.can w).balance
        (warp (P.act (g.G 0)) (unwarp (P.act B) Ω)) (-3*C0) (2*C0) ≤
      tally ((P.can w).receipt L hl.fin)
        (warp (P.act (g.G 0)) Ω) (-3*C0) (2*C0) + scale q * u.X ^ 40 := by
  obtain ⟨I,hI⟩ := D.script.patch_adequate (P.enf_fin.and hl.fin)
  have e := unwarp_warp_commute (P.act_commute rb (hl.ok.Ggood 0).rat bc) Ω
  rw [← e]
  have hx := tin.simple.unwarp (P.act B)
  refine (WC.Bundle.tally_transfer (A := P.can w)
    (L := L) (l := hl.fin) low b.2 _ hI hx tin
    (fun t => (cut_unwarp b _ t).symm)
    (by (set_option backward.isDefEq.respectTransparency false in
         have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
         have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         have qq4 := HeckeWeil.Money.NormLemma.qp_pos 299999999999999999999 0
         have qq5 := HeckeWeil.Money.NormLemma.qp_pos 199999999999999999999 0
         have qq6 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
         have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
         have qq8 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
         have qq9 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
         have qq10 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
         have qq11 := HeckeWeil.Money.NormLemma.tr _ _ _ qq8 (HeckeWeil.Money.NormLemma.tr _ _ _ qq9 qq10)
         have qq12 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq11
         have qq13 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq12
         have qq14 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
         have qq15 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq13 qq14)
         have qq16 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq6 qq15
         have qq17 := HeckeWeil.Money.NormLemma.tr _ _ _ qq16 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tineg _ _) (@HeckeWeil.Money.NormLemma.co _ _ _
           (@HeckeWeil.Money.NormLemma.qp_mul 2 0 99999999999999999999 0 299999999999999999999 0 rfl)))
         have qq18 := HeckeWeil.Money.Translate.r_le (-3 * C0) (2 * C0) _ _ qq17 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 1) qq15)
           (@HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl))
         have qq22 := fun (qq1 : ¬-3 * C0 ≤ 2 * C0) => have qq19 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq18 qq1) :); have qq20 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.relax _ _ qq5)
           (HeckeWeil.Money.relax _ _ qq19) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.negGt _ qq4) qq20 :)
         exact Classical.byContradiction qq22)) (interest q S)
    (fun v _ => local_tally P full vol hl br hx tin.simple e rfl v)).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl
    ((add_le_add le_rfl (interest_sum q S I)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                         have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                         let qq4 := scale q
                                                         let qq5 : ℝ := Nat.cast (r u)
                                                         let qq6 := Real.log qq5
                                                         have qq7 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 189196996008041785685636281732063125569494000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 156000 400000 qq6)
                                                         have qq8 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1) _ qq7
                                                         let qq9 := Real.log (qq5 ^ 40)
                                                         let qq10 := HeckeWeil.Money.scale 10000 qq9
                                                         let qq11 := HeckeWeil.Money.scale 189196996008041785685636281732063125569498000 (Real.log 1) + qq10
                                                         let qq12 := HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq11
                                                         let qq13 := qq5 ^ 40 * qq4
                                                         let qq14 := Real.log qq13
                                                         let qq15 := HeckeWeil.Money.scale 14000 qq14
                                                         let qq16 := Real.log qq4
                                                         let qq17 := qq5 ^ 39
                                                         let qq18 := Real.log qq17
                                                         let qq19 := HeckeWeil.Money.scale 14000 qq16 + HeckeWeil.Money.scale 4000 qq18
                                                         let qq20 := Real.log (qq17 * qq4)
                                                         let qq21 := HeckeWeil.Money.scale 4000 qq20
                                                         let qq22 := HeckeWeil.Money.NormLemma.qp 499999999999999999999 0 * (qq17 * qq4)
                                                         let qq23 := Real.log qq22
                                                         let qq24 := HeckeWeil.Money.scale 4000 qq23
                                                         let qq25 := qq21 + qq24
                                                         let qq26 := Real.log qq6
                                                         let qq27 := HeckeWeil.Money.scale 189196996008041785685636281732063125569536000 qq26
                                                         let qq28 := HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0)) + qq27
                                                         let qq29 := qq25 + qq28
                                                         let qq30 := qq15 + qq19 + qq29
                                                         have qq31 := HeckeWeil.Money.payLeft _ _ _ qq30 _ (HeckeWeil.Money.payLeft _ _ _ qq12 _ qq8)
                                                         let qq32 := HeckeWeil.Money.NormLemma.qp 99 0 * qq6
                                                         let qq33 := Real.log qq32
                                                         let qq34 := HeckeWeil.Money.scale 42000 qq33
                                                         let qq35 := qq32 ^ 3
                                                         let qq36 := Real.log qq35
                                                         let qq37 := qq34 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 14000 qq36)
                                                         let qq38 := qq35 * qq4
                                                         let qq39 := Real.log qq38
                                                         let qq40 := HeckeWeil.Money.scale 14000 qq39
                                                         let qq41 : ℝ := Nat.cast u.t
                                                         let qq42 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq41
                                                         let qq43 := Real.log qq42
                                                         let qq44 := HeckeWeil.Money.scale 189196996008041785685636281732063125569494000 qq43
                                                         let qq45 := HeckeWeil.Money.scale 189196996008041785685636281732063125569494000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq44
                                                         let qq46 := qq40 + qq45
                                                         let qq47 := Real.log qq41
                                                         let qq48 := HeckeWeil.Money.scale 189196996008041785685636281732063125569494000 qq47
                                                         let qq49 := qq48 + (HeckeWeil.Money.scale 189196996008041785685636281732063125569494000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 42000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0))) + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                         let qq50 := qq37 + qq46 + qq49
                                                         let qq51 := HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1 + (HeckeWeil.Money.scale 156000 qq6 + HeckeWeil.Money.scale 189196996008041785685636281732063125569494000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                         let qq52 := HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1 + (HeckeWeil.Money.scale 556000 qq6 + HeckeWeil.Money.scale 189196996008041785685636281732063125569494000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                         let qq53 := qq52 + qq12
                                                         have qq54 := HeckeWeil.Money.payScale 10000 40 (qq51 + qq12 + qq30 + qq50) (qq53 + qq30 + qq50) qq6 (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq31)
                                                         have qq55 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 189196996008041785685636281732063125569498000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 10000 10000 qq9)
                                                         have qq56 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq55
                                                         have qq57 := HeckeWeil.Money.payLeft _ _ _ qq30 _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq56)
                                                         have qq58 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq5 40)
                                                         have qq59 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq54 (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq57) qq58
                                                         have qq60 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 189196996008041785685636281732063125569494000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 0 156000 qq6)
                                                         have qq61 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1) _ qq60
                                                         let qq62 := HeckeWeil.Money.scale 20000 qq9
                                                         let qq63 := HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 189196996008041785685636281732063125569498000 (Real.log 1) + qq62)
                                                         have qq64 := HeckeWeil.Money.payLeft _ _ _ qq30 _ (HeckeWeil.Money.payLeft _ _ _ qq63 _ qq61)
                                                         let qq65 := HeckeWeil.Money.scale 0 qq6
                                                         let qq66 := qq65 + HeckeWeil.Money.scale 189196996008041785685636281732063125569494000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                         let qq67 := HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1 + qq66
                                                         let qq68 := qq67 + qq63
                                                         have qq69 := HeckeWeil.Money.payScale 4000 39 (qq68 + qq30 + qq50) (qq51 + qq63 + qq30 + qq50) qq6 (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq64)
                                                         have qq70 := HeckeWeil.Money.payLeft _ _ _ qq29 _ (@HeckeWeil.Money.payRight 4000 qq19 _ qq15 qq18 (@HeckeWeil.Money.payRight 4000 _ _ _ qq18
                                                           (@HeckeWeil.Money.payLeaf 4000 4000 qq18)))
                                                         have qq71 := HeckeWeil.Money.payLeft _ _ _ qq50 _ (HeckeWeil.Money.payRight _ _ _ qq68 _ qq70)
                                                         have qq72 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq5 39)
                                                         have qq73 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 14000 qq36)
                                                         have qq74 := HeckeWeil.Money.payLeft _ _ _ qq46 _ (HeckeWeil.Money.payRight _ _ _ qq34 _ qq73)
                                                         let qq75 := HeckeWeil.Money.scale 8000 qq18
                                                         let qq76 := qq15 + (HeckeWeil.Money.scale 14000 qq16 + qq75)
                                                         let qq77 := qq76 + qq29
                                                         let qq78 := qq68 + qq77
                                                         have qq79 := HeckeWeil.Money.payRight _ _ _ qq78 _ (HeckeWeil.Money.payLeft _ _ _ qq49 _ qq74)
                                                         let qq80 := HeckeWeil.Money.scale 0 qq36
                                                         let qq81 := HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq80
                                                         have qq82 := HeckeWeil.Money.payLeft _ _ _ qq81 _ (HeckeWeil.Money.payLeaf 42000 42000 qq33)
                                                         have qq83 := HeckeWeil.Money.payLeft _ _ _ qq49 _ (HeckeWeil.Money.payLeft _ _ _ qq46 _ qq82)
                                                         let qq84 := qq34 + qq81
                                                         let qq85 := HeckeWeil.Money.scale 84000 qq33
                                                         let qq86 := qq85 + qq81 + qq46
                                                         let qq87 := qq86 + qq49
                                                         let qq88 := qq78 + qq87
                                                         have qq89 := HeckeWeil.Money.payScale 14000 3 (qq78 + (qq84 + qq46 + qq49)) qq88 qq33 (HeckeWeil.Money.payRight _ _ _ qq78 _ qq83)
                                                         have qq90 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq79 qq89 (@HeckeWeil.Money.weakenEq qq36 _ (@HeckeWeil.Money.DB.powLog qq32 3))
                                                         have qq91 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq69 qq71 qq72) qq90
                                                         have qq92 := HeckeWeil.Money.payLeft _ _ _ qq77 _
                                                           (@HeckeWeil.Money.payLeft 1891969960080417856856362817320631255694940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq67 qq63 _
                                                           (@HeckeWeil.Money.payLeft 1891969960080417856856362817320631255694940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq66 _
                                                           (@HeckeWeil.Money.payLeaf 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1891969960080417856856362817320631255694940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                                         let qq93 := HeckeWeil.Money.scale 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1 + qq66
                                                         let qq94 := qq93 + qq63 + qq77
                                                         let qq95 := qq94 + qq87
                                                         have qq96 := HeckeWeil.Money.payScale 189196996008041785685636281732063125569494000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq95 qq88 1
                                                           (HeckeWeil.Money.payLeft _ _ _ qq87 _ qq92)
                                                         have qq97 := HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569494000 189196996008041785685636281732063125569494000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                         have qq98 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1) _
                                                           (HeckeWeil.Money.payRight _ _ _ qq65 _ qq97)
                                                         have qq99 := HeckeWeil.Money.payLeft _ _ _ qq77 _ (HeckeWeil.Money.payLeft _ _ _ qq63 _ qq98)
                                                         have qq100 := HeckeWeil.Money.payScale 189196996008041785685636281732063125569494000 1 qq95
                                                           (HeckeWeil.Money.scale 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1 + (qq65 + HeckeWeil.Money.scale 378393992016083571371272563464126251138988000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq63 + qq77 + qq87)
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq87 _ qq99)
                                                         have qq101 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq96 qq100 (@HeckeWeil.Money.flipEq _ _
                                                           (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                         have qq102 := HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569494000 189196996008041785685636281732063125569494000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                         have qq103 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq102
                                                         have qq104 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq48 _ qq103)
                                                         have qq105 := HeckeWeil.Money.payRight _ _ _ qq94 _ (HeckeWeil.Money.payRight _ _ _ qq86 _ qq104)
                                                         have qq106 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq87 _ qq99) qq105 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                         have qq107 := HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569498000 189196996008041785685636281732063125569454000 (Real.log 1)
                                                         have qq108 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq62 _ qq107)
                                                         have qq109 := HeckeWeil.Money.payLeft _ _ _ qq77 _ (HeckeWeil.Money.payRight _ _ _ qq93 _ qq108)
                                                         let qq110 := qq48 + (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 42000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                         let qq111 := qq110 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                         have qq112 := HeckeWeil.Money.payLeft _ _ _ (qq86 + qq111) _ qq109
                                                         have qq113 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 189196996008041785685636281732063125569454000 _) qq112 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                         have qq114 := HeckeWeil.Money.stepLL _ _ _ qq101 (HeckeWeil.Money.stepLL _ _ _ qq106 qq113)
                                                         have qq115 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq59 qq91) qq114
                                                         have qq116 := HeckeWeil.Money.payLeft _ _ _ qq46 _ (@HeckeWeil.Money.payRight 42000 _ qq81 qq85 _ (@HeckeWeil.Money.payLeft 42000 _ _ qq80 _ (@HeckeWeil.Money.payLeaf 0 42000 _)))
                                                         let qq117 := HeckeWeil.Money.scale 378393992016083571371272563464126251138952000 (Real.log 1) + qq62
                                                         let qq118 := qq93 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq117) + qq77
                                                         have qq119 := HeckeWeil.Money.payRight _ _ _ qq118 _ (HeckeWeil.Money.payLeft _ _ _ qq111 _ qq116)
                                                         have qq120 := HeckeWeil.Money.payLeaf 42000 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have qq121 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq120
                                                         have qq122 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq48 _ qq121)
                                                         let qq123 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq80
                                                         let qq124 := qq85 + qq123
                                                         let qq125 := qq124 + qq46
                                                         have qq126 := HeckeWeil.Money.payRight _ _ _ qq118 _ (HeckeWeil.Money.payRight _ _ _ qq125 _ qq122)
                                                         let qq127 := qq125 + qq111
                                                         let qq128 := qq48 + (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 84000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                         let qq129 := qq125 + (qq128 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0)))))
                                                         let qq130 := qq118 + qq129
                                                         have qq131 := HeckeWeil.Money.payScale 42000 1 (qq118 + qq127) qq130 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq126
                                                         have qq132 := HeckeWeil.Money.payLeaf 42000 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                         have qq133 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq132
                                                         have qq134 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq133
                                                         have qq135 := HeckeWeil.Money.payRight _ _ _ qq125 _ (HeckeWeil.Money.payRight _ _ _ qq128 _ qq134)
                                                         have qq136 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq131 (HeckeWeil.Money.payRight _ _ _ qq118 _ qq135)
                                                         have qq137 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq119 qq136 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                         have qq138 := HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000 84000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq139 := HeckeWeil.Money.payRight _ _ _ qq93 _ (HeckeWeil.Money.payLeft _ _ _ qq117 _ qq138)
                                                         have qq140 := HeckeWeil.Money.payLeft _ _ _ qq129 _ (HeckeWeil.Money.payLeft _ _ _ qq77 _ qq139)
                                                         have qq141 := HeckeWeil.Money.payScale 42000 2 qq130
                                                           (qq93 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq117) + qq77 + qq129) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq140
                                                         have qq142 := HeckeWeil.Money.payLeaf 378393992016083571371272563464126251138952000 42000 (Real.log 1)
                                                         have qq143 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq62 _ qq142)
                                                         have qq144 := HeckeWeil.Money.payLeft _ _ _ qq77 _ (HeckeWeil.Money.payRight _ _ _ qq93 _ qq143)
                                                         have qq145 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq141 (HeckeWeil.Money.payLeft _ _ _ qq129 _ qq144)
                                                         have qq146 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq118 _ qq135) qq145 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                         have qq147 := HeckeWeil.Money.payLeaf 44000 40000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have qq148 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq147
                                                         have qq149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq48 _ qq148)
                                                         let qq150 := qq93 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 378393992016083571371272563464126251138994000 (Real.log 1) + qq62))
                                                         let qq151 := qq150 + qq77
                                                         have qq152 := HeckeWeil.Money.payRight _ _ _ qq151 _ (HeckeWeil.Money.payRight _ _ _ qq125 _ qq149)
                                                         let qq153 := qq125 + (qq48 + (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 44000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0))) + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0)))))
                                                         have qq154 := HeckeWeil.Money.payScale 4000 10 (qq151 + qq153) (qq151 + (qq125 + (qq128 + (HeckeWeil.Money.scale 42000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq152
                                                         have qq155 := HeckeWeil.Money.payLeaf 0 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))
                                                         have qq156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq155
                                                         have qq157 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq156
                                                         have qq158 := HeckeWeil.Money.payRight _ _ _ qq125 _ (HeckeWeil.Money.payRight _ _ _ qq128 _ qq157)
                                                         have qq159 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq154 (HeckeWeil.Money.payRight _ _ _ qq151 _ qq158)
                                                         have qq160 := HeckeWeil.Money.payRight _ _ _ qq76 _ (@HeckeWeil.Money.payRight 4000 qq28 _ qq25 _ (@HeckeWeil.Money.payLeft 4000 _ _ qq27 _ (@HeckeWeil.Money.payLeaf 4000 4000 _)))
                                                         have qq161 := HeckeWeil.Money.payLeft _ _ _ qq153 _ (HeckeWeil.Money.payRight _ _ _ qq150 _ qq160)
                                                         have qq162 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq159 qq161 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 499999999999999999999 24 10 5242879 rfl))
                                                         have qq163 := HeckeWeil.Money.stepLL _ _ _ qq137 (HeckeWeil.Money.stepLL _ _ _ qq146 qq162)
                                                         have qq164 := HeckeWeil.Money.payLeaf 42000 2000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have qq165 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq164
                                                         have qq166 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq48 _ qq165)
                                                         let qq167 := HeckeWeil.Money.scale 8000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0)) + qq27
                                                         let qq168 := qq25 + qq167
                                                         let qq169 := qq76 + qq168
                                                         let qq170 := qq150 + qq169
                                                         have qq171 := HeckeWeil.Money.payRight _ _ _ qq170 _ (HeckeWeil.Money.payRight _ _ _ qq125 _ qq166)
                                                         have qq172 := HeckeWeil.Money.payLeaf 4000 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                         have qq173 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq172
                                                         have qq174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq173
                                                         have qq175 := HeckeWeil.Money.payRight _ _ _ qq125 _ (HeckeWeil.Money.payRight _ _ _ qq110 _ qq174)
                                                         let qq176 := qq125 + (qq110 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 8000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0)))))
                                                         have qq177 := HeckeWeil.Money.payScale 2000 2 (qq170 + (qq125 + (qq110 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) (qq170 + qq176) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq170 _ qq175)
                                                         have qq178 := HeckeWeil.Money.payLeaf 378393992016083571371272563464126251138994000 2000 (Real.log 1)
                                                         have qq179 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq62 _ qq178)
                                                         have qq180 := HeckeWeil.Money.payLeft _ _ _ qq169 _ (HeckeWeil.Money.payRight _ _ _ qq93 _ qq179)
                                                         have qq181 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq177 (HeckeWeil.Money.payLeft _ _ _ qq176 _ qq180)
                                                         have qq182 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq171 qq181 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 24 4 2 0 rfl))
                                                         have qq183 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq172
                                                         have qq184 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq183
                                                         have qq185 := HeckeWeil.Money.payRight _ _ _ qq125 _ (HeckeWeil.Money.payRight _ _ _ qq110 _ qq184)
                                                         let qq186 := qq93 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 378393992016083571371272563464126251138996000 (Real.log 1) + qq62)) + qq169
                                                         have qq187 := HeckeWeil.Money.payScale 4000 1 (qq186 + (qq125 + (qq110 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) (qq186 + (qq125 + (qq110 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 8000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq186 _ qq185)
                                                         have qq188 := HeckeWeil.Money.payLeaf 0 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))
                                                         have qq189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq188
                                                         have qq190 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq189
                                                         have qq191 := HeckeWeil.Money.payRight _ _ _ qq125 _ (HeckeWeil.Money.payRight _ _ _ qq110 _ qq190)
                                                         have qq192 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq187 (HeckeWeil.Money.payRight _ _ _ qq186 _ qq191)
                                                         have qq193 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq156
                                                         have qq194 := HeckeWeil.Money.payRight _ _ _ qq125 _ (HeckeWeil.Money.payRight _ _ _ qq110 _ qq193)
                                                         have qq195 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq192 (HeckeWeil.Money.payRight _ _ _ qq186 _ qq194) (@HeckeWeil.Money.flipEq _ _
                                                           (@HeckeWeil.Money.LogConst.splitLog 5242879 4 1 1048575 rfl))
                                                         have qq196 := HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823178000 80000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         let qq197 := HeckeWeil.Money.scale 378393992016083571371272563464126251138992000 (Real.log 1) + qq62
                                                         have qq198 := HeckeWeil.Money.payRight _ _ _ qq93 _ (HeckeWeil.Money.payLeft _ _ _ qq197 _ qq196)
                                                         let qq199 := qq125 + (qq110 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0)))))
                                                         have qq200 := HeckeWeil.Money.payLeft _ _ _ qq199 _ (HeckeWeil.Money.payLeft _ _ _ qq169 _ qq198)
                                                         let qq201 := qq93 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823178000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq197)
                                                         let qq202 := qq201 + qq169
                                                         have qq203 := HeckeWeil.Money.payScale 4000 20 (qq202 + qq199)
                                                           (qq93 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq197) + qq169 + qq199) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq200
                                                         have qq204 := HeckeWeil.Money.payLeaf 378393992016083571371272563464126251138992000 4000 (Real.log 1)
                                                         have qq205 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq62 _ qq204)
                                                         have qq206 := HeckeWeil.Money.payLeft _ _ _ qq169 _ (HeckeWeil.Money.payRight _ _ _ qq93 _ qq205)
                                                         have qq207 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq203 (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq206)
                                                         have qq208 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq188
                                                         have qq209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq208
                                                         have qq210 := HeckeWeil.Money.payRight _ _ _ qq125 _ (HeckeWeil.Money.payRight _ _ _ qq110 _ qq209)
                                                         have qq211 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq207 (HeckeWeil.Money.payRight _ _ _ qq202 _ qq210) (@HeckeWeil.Money.flipEq _ _
                                                           (@HeckeWeil.Money.LogConst.splitLog 1048575 1 20 0 rfl))
                                                         have qq212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 378393992016083571371272563464126251138992000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 10000 10000 qq9)
                                                         have qq213 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823178000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq212
                                                         let qq214 := HeckeWeil.Money.scale 4000 qq16 + qq75
                                                         have qq215 := HeckeWeil.Money.payLeft _ _ _ (qq15 + qq214 + qq168) _ (HeckeWeil.Money.payRight _ _ _ qq93 _ qq213)
                                                         have qq216 := HeckeWeil.Money.payLeft _ _ _ qq75 _ (HeckeWeil.Money.payLeaf 4000 10000 qq16)
                                                         have qq217 := HeckeWeil.Money.payLeft _ _ _ qq168 _ (HeckeWeil.Money.payRight _ _ _ qq15 _ qq216)
                                                         have qq218 := HeckeWeil.Money.payLeft _ _ _ qq127 _ (HeckeWeil.Money.payRight _ _ _ qq201 _ qq217)
                                                         have qq219 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq127 _ qq215) qq218
                                                         have qq220 := HeckeWeil.Money.payLeft _ _ _ qq214 _ (HeckeWeil.Money.payLeaf 14000 10000 qq14)
                                                         let qq221 := HeckeWeil.Money.scale 378393992016083571371272563464126251138992000 (Real.log 1) + qq10
                                                         let qq222 := HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823178000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq221
                                                         let qq223 := qq93 + qq222
                                                         have qq224 := HeckeWeil.Money.payRight _ _ _ qq223 _ (HeckeWeil.Money.payLeft _ _ _ qq168 _ qq220)
                                                         have qq225 := HeckeWeil.Money.DB.rpPos _ qq41 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                         have qq226 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq41)
                                                         have qq227 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq226
                                                         have qq228 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq227
                                                         have qq229 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) qq228
                                                         have qq230 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq229 (r_eq u))
                                                         have qq231 := HeckeWeil.Money.DB.evenPos _ 40 (HeckeWeil.Money.stepTL _ _ _ qq225 qq230)
                                                         have qq232 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq231 (scale_pos q))
                                                         have qq233 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq219 (HeckeWeil.Money.payLeft _ _ _ qq127 _ qq224) (HeckeWeil.Money.flipEq _ _ qq232)
                                                         have qq234 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq182 qq195) (HeckeWeil.Money.stepLL _ _ _ qq211 qq233)
                                                         have qq235 := HeckeWeil.Money.stepLL _ _ _ qq115 (HeckeWeil.Money.stepLL _ _ _ qq163 qq234)
                                                         let qq236 := HeckeWeil.Money.scale 0 qq16
                                                         have qq237 := HeckeWeil.Money.payRight _ _ _ qq236 _ (HeckeWeil.Money.payLeaf 4000 4000 qq18)
                                                         let qq238 := HeckeWeil.Money.scale 24000 qq14
                                                         have qq239 := HeckeWeil.Money.payLeft _ _ _ qq168 _ (HeckeWeil.Money.payRight _ _ _ qq238 _ qq237)
                                                         have qq240 := HeckeWeil.Money.payLeft _ _ _ qq127 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq239)
                                                         have qq241 := HeckeWeil.Money.payLeft _ _ _ qq75 _ (HeckeWeil.Money.payLeaf 0 4000 qq16)
                                                         have qq242 := HeckeWeil.Money.payLeft _ _ _ qq168 _ (HeckeWeil.Money.payRight _ _ _ qq238 _ qq241)
                                                         have qq243 := HeckeWeil.Money.payLeft _ _ _ qq127 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq242)
                                                         have qq244 := HeckeWeil.Money.payLeft _ _ _ qq24 _ (HeckeWeil.Money.payLeaf 4000 4000 qq20)
                                                         let qq245 := qq238 + (qq236 + HeckeWeil.Money.scale 4000 qq18)
                                                         have qq246 := HeckeWeil.Money.payRight _ _ _ qq245 _ (HeckeWeil.Money.payLeft _ _ _ qq167 _ qq244)
                                                         have qq247 := HeckeWeil.Money.payLeft _ _ _ qq127 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq246)
                                                         have qq248 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq5 19) (HeckeWeil.Money.stepTL _ _ _ qq225 qq230)
                                                         have qq249 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq248 (scale_pos q))
                                                         have qq250 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq240 qq243) qq247 (HeckeWeil.Money.flipEq _ _ qq249)
                                                         have qq251 := HeckeWeil.Money.payLeaf 4000 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0))
                                                         have qq252 := HeckeWeil.Money.payRight _ _ _ qq25 _ (HeckeWeil.Money.payLeft _ _ _ qq27 _ qq251)
                                                         have qq253 := HeckeWeil.Money.payRight _ _ _ qq223 _ (HeckeWeil.Money.payRight _ _ _ qq245 _ qq252)
                                                         have qq254 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq127 _ qq253) qq247
                                                         have qq255 := HeckeWeil.Money.payRight _ _ _ qq245 _ (@HeckeWeil.Money.payLeft 4000 qq25 _ qq28 qq23 (@HeckeWeil.Money.payRight 4000 qq24 _ qq21 qq23
                                                           (@HeckeWeil.Money.payLeaf 4000 4000 qq23)))
                                                         have qq256 := HeckeWeil.Money.payLeft _ _ _ qq127 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq255)
                                                         have qq257 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos _ qq22 (@HeckeWeil.Money.DB.scaleSame 499999999999999999999 0 _)
                                                           (HeckeWeil.Money.DB.mulPP _ _ qq248 (scale_pos q))))
                                                         have qq258 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq254 qq256 qq257
                                                         have qq259 := HeckeWeil.Money.payRight _ _ _ qq124 _ (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ qq45 qq40 _
                                                           (@HeckeWeil.Money.payLeft 189196996008041785685636281732063125569494000 _ _ qq44 _ (@HeckeWeil.Money.payLeaf 0 189196996008041785685636281732063125569494000 _)))
                                                         let qq260 := HeckeWeil.Money.scale 0 qq47 + (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 42000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0))) + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                         let qq261 := qq21 + HeckeWeil.Money.scale 8000 qq23
                                                         let qq262 := qq261 + qq28
                                                         let qq263 := qq223 + (qq245 + qq262)
                                                         have qq264 := HeckeWeil.Money.payRight _ _ _ qq263 _ (HeckeWeil.Money.payLeft _ _ _ qq260 _ qq259)
                                                         have qq265 := HeckeWeil.Money.payLeaf 0 189196996008041785685636281732063125569494000 qq47
                                                         have qq266 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 42000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq265
                                                         have qq267 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ qq266
                                                         have qq268 := HeckeWeil.Money.payRight _ _ _ qq263 _ (HeckeWeil.Money.payRight _ _ _ qq125 _ qq267)
                                                         have qq269 := HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569494000 189196996008041785685636281732063125569494000 qq43
                                                         have qq270 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq269
                                                         have qq271 := HeckeWeil.Money.payRight _ _ _ qq124 _ (HeckeWeil.Money.payRight _ _ _ qq40 _ qq270)
                                                         have qq272 := HeckeWeil.Money.payRight _ _ _ qq263 _ (HeckeWeil.Money.payLeft _ _ _ qq260 _ qq271)
                                                         have qq281 := fun (qq273 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq274 : HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq276 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                           (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq273 :); have qq277 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                           (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq274 :); have qq280 := (fun (qq275 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq278 := (HeckeWeil.Money.stepTL _ _ _ qq277
                                                           (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq275) :);
                                                           (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq276 qq278) :) :); (HeckeWeil.Money.refuteLe _ _ qq280 :)
                                                         have qq282 := HeckeWeil.Money.protectCut _ qq281 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                         have qq283 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                         have qq284 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                           (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                           (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                         have qq285 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq284
                                                         have qq286 := HeckeWeil.Money.NormLemma.tr _ _ _ qq285 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                         have qq287 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq286
                                                         have qq288 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq287) (HeckeWeil.Money.NormLemma.rr qq41)
                                                         have qq289 := HeckeWeil.Money.Translate.yes _ _ qq288 (t_big u)
                                                         have qq290 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq289
                                                         have qq291 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq282 qq290)
                                                         have qq292 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq264 qq268) qq272 (HeckeWeil.Money.flipEq _ _ qq291)
                                                         have qq293 := HeckeWeil.Money.stepLL _ _ _ qq250 (HeckeWeil.Money.stepLL _ _ _ qq258 qq292)
                                                         have qq294 := HeckeWeil.Money.payLeft _ _ _ qq123 _ (HeckeWeil.Money.payLeaf 42000 42000 qq33)
                                                         let qq295 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 qq43
                                                         let qq296 := qq40 + qq295
                                                         have qq297 := HeckeWeil.Money.payLeft 42000 (qq34 + qq123) qq124 qq296 qq33 qq294
                                                         have qq298 := HeckeWeil.Money.payRight _ _ _ qq263 _ (HeckeWeil.Money.payLeft _ _ _ qq260 _ qq297)
                                                         have qq299 := HeckeWeil.Money.payLeaf 0 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         have qq300 := HeckeWeil.Money.payRight _ _ _ qq34 _ (HeckeWeil.Money.payLeft _ _ _ qq80 _ qq299)
                                                         have qq301 := HeckeWeil.Money.payLeft _ _ _ qq260 _ (HeckeWeil.Money.payLeft _ _ _ qq296 _ qq300)
                                                         have qq302 := HeckeWeil.Money.payRight _ _ _ qq245 _ (@HeckeWeil.Money.payRight 42000 qq28 _ qq261 qq26 (@HeckeWeil.Money.payRight 42000 qq27 _ _ qq26
                                                           (@HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569536000 42000 qq26)))
                                                         have qq303 := HeckeWeil.Money.payLeft _ _ _ (qq84 + qq296 + qq260) _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq302)
                                                         have qq304 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq263 _ qq301) qq303
                                                         let qq306 := HeckeWeil.Money.scale 1 qq32
                                                         let qq307 := HeckeWeil.Money.scale 100 qq6
                                                         let qq309 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq41)
                                                         let qq313 := HeckeWeil.Money.scale 100 qq309
                                                         let qq314 := HeckeWeil.Money.scale 100 qq42 + qq313
                                                         let qq315 := qq65 + qq306 + qq314
                                                         let qq316 := qq307 + qq306 + qq314
                                                         have qq317 := HeckeWeil.Money.payScale 1 100 qq315 qq316 qq6 (@HeckeWeil.Money.payLeft 100 _ _ _ qq6 (@HeckeWeil.Money.payLeft 100 qq65 qq307 qq306 qq6
                                                           (@HeckeWeil.Money.payLeaf 0 100 qq6)))
                                                         let qq318 := qq65 + HeckeWeil.Money.scale 2 qq32
                                                         have qq319 := HeckeWeil.Money.payScale 1 1 qq315 (qq318 + qq314) qq32 (@HeckeWeil.Money.payLeft 1 _ _ qq314 qq32 (@HeckeWeil.Money.payRight 1 qq306 _ qq65 qq32
                                                           (@HeckeWeil.Money.payLeaf 1 1 qq32)))
                                                         have qq321 := HeckeWeil.Money.payLeft _ _ _ qq313 _ (HeckeWeil.Money.payLeaf 0 100 qq42)
                                                         let qq322 := HeckeWeil.Money.scale 0 qq42
                                                         have qq323 := HeckeWeil.Money.payRight _ _ _ qq322 _ (HeckeWeil.Money.payLeaf 100 100 qq309)
                                                         have qq326 := HeckeWeil.Money.payRight _ _ _ qq307 _ (HeckeWeil.Money.payLeaf 1 1 qq32)
                                                         have qq331 := fun (qq305 : qq306 = qq307) (qq308 : qq309 = qq42) (qq310 : qq309 ≤ qq6) (qq311 : 0 < qq42) => have qq320 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq317 qq319
                                                           (HeckeWeil.Money.flipEq _ _ qq305) :); have qq324 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq318 _ qq321) (HeckeWeil.Money.payRight _ _ _ qq318 _ qq323)
                                                           (HeckeWeil.Money.flipEq _ _ qq308) :); have qq325 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq318 _ qq323) (@HeckeWeil.Money.payLeft 100 qq318 _ _ qq6
                                                           (@HeckeWeil.Money.payLeft 100 qq65 qq307 _ qq6 (@HeckeWeil.Money.payLeaf 0 100 qq6))) qq310 :); have qq330 := (fun (qq312 : qq32 ≤ 0) =>
                                                           have qq327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq314 _ qq326) (HeckeWeil.Money.payZero 1 qq316) qq312 :);
                                                           have qq328 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ qq42 (@HeckeWeil.Money.payZero 100 _)
                                                           (@HeckeWeil.Money.payRight 100 _ qq314 _ qq42 qq321) qq311) qq327 :); have qq329 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq320 qq324)
                                                           (HeckeWeil.Money.stepLT _ _ _ qq325 qq328) :); (HeckeWeil.Money.crash _ qq329 :) :); (HeckeWeil.Money.refuteLe _ _ qq330 :)
                                                         have qq332 := HeckeWeil.Money.NormLemma.ticomm qq41 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq333 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                         have qq334 := HeckeWeil.Money.protectCut _ qq331 (HeckeWeil.Money.DB.mulScale 99 0 qq6) (HeckeWeil.Money.DB.rpLog _ _ _ qq332 qq333) (HeckeWeil.Money.DB.logPosLe _ _ qq225 qq230)
                                                           (HeckeWeil.Money.DB.mulPP _ _ qq282 qq290)
                                                         have qq335 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq334)
                                                         have qq336 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq298 qq304 qq335
                                                         have qq337 := HeckeWeil.Money.payLeft _ _ _ qq260 _ (@HeckeWeil.Money.payRight 14000 _ qq296 qq84 qq39 (@HeckeWeil.Money.payLeft 14000 _ qq40 qq295 qq39
                                                           (@HeckeWeil.Money.payLeaf 0 14000 qq39)))
                                                         let qq338 := qq261 + (HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0)) + HeckeWeil.Money.scale 189196996008041785685636281732063125569578000 qq26)
                                                         let qq339 := qq223 + (qq245 + qq338)
                                                         have qq340 := HeckeWeil.Money.payLeft _ _ _ qq338 _ (@HeckeWeil.Money.payRight 14000 _ qq19 qq238 qq16 (@HeckeWeil.Money.payLeft 14000 qq236 _ _ qq16
                                                           (@HeckeWeil.Money.payLeaf 0 14000 qq16)))
                                                         let qq341 := HeckeWeil.Money.scale 0 qq39
                                                         let qq342 := qq341 + qq295
                                                         let qq343 := qq37 + qq342
                                                         let qq344 := qq343 + qq260
                                                         have qq345 := HeckeWeil.Money.payLeft _ _ _ qq344 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq340)
                                                         have qq346 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 14000 _ _ qq339 qq36 (@HeckeWeil.Money.payLeft 14000 _ _ qq260 qq36
                                                           (@HeckeWeil.Money.payLeft 14000 qq84 qq37 _ qq36 (HeckeWeil.Money.payRight _ _ _ qq34 _ qq73)))) qq345
                                                         have qq347 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq32 1) qq334
                                                         have qq348 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq347 (scale_pos q))
                                                         have qq349 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq339 _ qq337) qq346 (HeckeWeil.Money.weakenEq _ _ qq348)
                                                         let qq350 := qq238 + qq19
                                                         let qq351 := qq350 + qq338
                                                         have qq352 := HeckeWeil.Money.payLeft _ _ _ qq351 _
                                                           (@HeckeWeil.Money.payLeft 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140016611472870560219980059073820599596524229988 _ qq93 qq222 _
                                                           (@HeckeWeil.Money.payLeft 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140016611472870560219980059073820599596524229988 _ _ qq66 _
                                                           (@HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569536000 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140016611472870560219980059073820599596524229988 _)))
                                                         let qq353 := HeckeWeil.Money.scale 189196996008041785685636281732063125569536000 1 + qq66
                                                         let qq354 := qq353 + qq222 + qq351 + qq344
                                                         have qq355 := HeckeWeil.Money.payScale 1891969960080417856856362817320631255694939999999999999999999999999999999999999999999999999999999983139520503747348226838837117165462501745278348 6931 qq354
                                                           (qq223 + qq351 + qq344) 1 (HeckeWeil.Money.payLeft _ _ _ qq344 _ qq352)
                                                         have qq356 := HeckeWeil.Money.payLeft _ _ _ qq351 _
                                                           (@HeckeWeil.Money.payRight 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831395205037473482268388371171654625017452783480000 qq222 _ qq353 _
                                                           (@HeckeWeil.Money.payLeft 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831395205037473482268388371171654625017452783480000 _ _ qq221 _
                                                           (@HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823178000 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831395205037473482268388371171654625017452783480000 _)))
                                                         let qq357 := qq353 + (HeckeWeil.Money.scale 37839399201608357137127256346412625113898799999999999999999999999999999999999999999999999999999999662815005684428009968915875059934418241229606658000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq221) + qq351 + qq344
                                                         have qq358 := HeckeWeil.Money.payScale 1891969960080417856856362817320631255694939999999999999999999999999999999999999999999999999999999983139520503747348226838837117165462501745278348 10000 qq354 qq357
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq344 _ qq356)
                                                         have qq359 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq355 qq358 HeckeWeil.Money.LogConst.lower
                                                         have qq360 := HeckeWeil.Money.stepLT _ _ _ qq336 (HeckeWeil.Money.stepLT _ _ _ qq349 qq359)
                                                         have qq361 := HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831395205037473482268388371171654625017452783568000 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823090000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq362 := HeckeWeil.Money.payRight _ _ _ qq353 _ (HeckeWeil.Money.payLeft _ _ _ qq221 _ qq361)
                                                         have qq363 := HeckeWeil.Money.payLeft _ _ _ qq344 _ (HeckeWeil.Money.payLeft _ _ _ qq351 _ qq362)
                                                         let qq364 := HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831395205037473482268388371171654625017452783568000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq221
                                                         let qq365 := qq353 + qq364 + qq351 + qq344
                                                         have qq366 := HeckeWeil.Money.payScale 1891969960080417856856362817320631255694939999999999999999999999999999999999999999999999999999999983141980064695452770052750388827979322377682309 10000 qq365 qq357
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq363
                                                         have qq367 := HeckeWeil.Money.payLeft _ _ _ qq351 _
                                                           (@HeckeWeil.Money.payLeft 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 qq353 _ qq364 _
                                                           (@HeckeWeil.Money.payLeft 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 _ _ qq66 _
                                                           (@HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569536000 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 _)))
                                                         let qq368 := HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140395005464886643791351331637284725847663301988 1 + qq66
                                                         let qq369 := qq368 + qq364
                                                         let qq370 := qq369 + qq351
                                                         have qq371 := HeckeWeil.Money.payScale 1891969960080417856856362817320631255694939999999999999999999999999999999999999999999999999999999983141980064695452770052750388827979322377682309 6932 qq365
                                                           (qq370 + qq344) 1 (HeckeWeil.Money.payLeft _ _ _ qq344 _ qq367)
                                                         have qq372 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq366 qq371 HeckeWeil.Money.LogConst.upper
                                                         have qq373 := HeckeWeil.Money.payRight _ _ _ qq370 _ (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ qq260 qq343 _
                                                           (@HeckeWeil.Money.payLeft 189196996008041785685636281732063125569494000 _ _ _ _ (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ _ _ _ qq103)))
                                                         have qq374 := HeckeWeil.Money.payRight _ _ _ qq370 _ (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ qq49 qq343 qq47
                                                           (@HeckeWeil.Money.payLeft 189196996008041785685636281732063125569494000 _ _ _ qq47 (@HeckeWeil.Money.payLeft 189196996008041785685636281732063125569494000 _ qq48 _ qq47 qq265)))
                                                         have qq375 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq373 qq374 (@HeckeWeil.Money.DB.logPosLe _ qq41 (@Real.exp_pos _) qq289)
                                                         have qq376 := HeckeWeil.Money.payRight _ _ _ qq370 _ (@HeckeWeil.Money.payLeft 189196996008041785685636281732063125569494000 _ qq343 qq49 qq43
                                                           (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ qq342 qq37 qq43
                                                           (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ qq295 qq341 qq43 qq270)))
                                                         have qq377 := HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569578000 189196996008041785685636281732063125569494000 qq26
                                                         have qq378 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0))) _ qq377
                                                         have qq379 := HeckeWeil.Money.payRight _ _ _ qq350 _ (HeckeWeil.Money.payRight _ _ _ qq261 _ qq378)
                                                         let qq380 := qq37 + (qq341 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq44)) + qq49
                                                         have qq381 := HeckeWeil.Money.payLeft _ _ _ qq380 _ (HeckeWeil.Money.payRight _ _ _ qq369 _ qq379)
                                                         have qq385 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq309) _ (HeckeWeil.Money.payLeaf 0 1 qq42)
                                                         have qq386 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq6) _ qq385
                                                         have qq387 := HeckeWeil.Money.payRight _ _ _ qq322 _ (HeckeWeil.Money.payLeaf 1 1 qq309)
                                                         have qq388 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq6) _ qq387
                                                         have qq393 := fun (qq382 : qq309 = qq42) (qq383 : qq309 ≤ qq6) => have qq389 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq386 qq388 (HeckeWeil.Money.flipEq _ _ qq382) :);
                                                           have qq392 := (fun (qq384 : qq6 < qq42) => have qq390 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq309 qq6 qq388 (@HeckeWeil.Money.payLeft 1 _ _ _ qq6
                                                           (@HeckeWeil.Money.payLeaf 1 1 qq6)) qq383) (@HeckeWeil.Money.payLt 0 _ _ _ qq6 qq42 (@HeckeWeil.Money.payLeft 1 _ _ _ qq6 (@HeckeWeil.Money.payLeaf 1 1 qq6)) qq386 qq384) :);
                                                           (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq389 qq390) :) :); (HeckeWeil.Money.refuteLt _ _ qq392 :)
                                                         have qq394 := HeckeWeil.Money.protectCut _ qq393 (HeckeWeil.Money.DB.rpLog _ _ _ qq332 qq333) (HeckeWeil.Money.DB.logPosLe _ _ qq225 qq230)
                                                         have qq395 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq42) _ _ _ (HeckeWeil.Money.Bridge.right qq6) (HeckeWeil.Money.DB.mulPP _ _ qq282 qq290) qq394
                                                         have qq396 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq376 qq381 qq395
                                                         have qq397 := HeckeWeil.Money.stepTL _ _ _ qq372 (HeckeWeil.Money.stepLL _ _ _ qq375 qq396)
                                                         have qq398 := HeckeWeil.Money.payRight _ _ _ qq350 _ (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569536000 qq28 _ qq261 qq26
                                                           (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569536000 qq27 _ _ qq26
                                                           (@HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569536000 189196996008041785685636281732063125569536000 qq26)))
                                                         let qq399 := HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419422252962511616956132615716329097525684176000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq221
                                                         let qq400 := qq67 + qq399
                                                         have qq401 := HeckeWeil.Money.payLeft _ _ _ qq380 _ (HeckeWeil.Money.payRight _ _ _ qq400 _ qq398)
                                                         have qq402 := HeckeWeil.Money.payLeaf 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 189196996008041785685636281732063125569536000 1
                                                         have qq403 := HeckeWeil.Money.payLeft _ _ _ qq399 _ (HeckeWeil.Money.payLeft _ _ _ qq66 _ qq402)
                                                         let qq404 := qq350 + (qq261 + (HeckeWeil.Money.scale 4000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0)) + HeckeWeil.Money.scale 378393992016083571371272563464126251139072000 qq26))
                                                         have qq405 := HeckeWeil.Money.payLeft _ _ _ qq380 _ (HeckeWeil.Money.payLeft _ _ _ qq404 _ qq403)
                                                         have qq406 := HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831395205037473482268388371171654625017452783568000 24217215489029348567761444061704080072900608000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq407 := HeckeWeil.Money.payRight _ _ _ qq368 _ (HeckeWeil.Money.payLeft _ _ _ qq221 _ qq406)
                                                         have qq408 := HeckeWeil.Money.payLeft _ _ _ qq380 _ (HeckeWeil.Money.payLeft _ _ _ qq404 _ qq407)
                                                         let qq409 := qq369 + qq404 + qq380
                                                         have qq410 := HeckeWeil.Money.payScale 189196996008041785685636281732063125569536000 128 qq409 (qq368 + qq399 + qq404 + qq380) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq408
                                                         have qq411 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq401 qq405) (HeckeWeil.Money.payNeg _ _ _ _ qq410)
                                                         let qq412 := qq350 + qq262
                                                         let qq413 := qq26 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq414 := HeckeWeil.Money.payScale 556000 340282366920938463463374607431768211456 (qq400 + qq412 + qq380) qq409 qq413 qq411
                                                         have qq415 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 189196996008041785685636281732063125569494000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 0 556000 qq6)
                                                         have qq416 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1) _ qq415
                                                         have qq417 := HeckeWeil.Money.payLeft _ _ _ qq412 _ (HeckeWeil.Money.payLeft _ _ _ qq399 _ qq416)
                                                         have qq422 := fun (qq418 : 0 < qq32) => have qq421 := (fun (qq419 : qq6 ≤ 0) => have qq420 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 qq6) qq419 :);
                                                           (HeckeWeil.Money.absurdLe _ _ qq420 qq418 :) :); (HeckeWeil.Money.refuteLe _ _ qq421 :)
                                                         have qq423 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right qq6) 128 (HeckeWeil.Money.protectCut _ qq422 qq334)
                                                         have qq424 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq414 (HeckeWeil.Money.payLeft _ _ _ qq380 _ qq417) qq423
                                                         have qq425 := HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569498000 189196996008041785685636281732063125569494000 (Real.log 1)
                                                         have qq426 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419422252962511616956132615716329097525684176000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq10 _ qq425)
                                                         have qq427 := HeckeWeil.Money.payLeft _ _ _ qq412 _ (HeckeWeil.Money.payRight _ _ _ qq52 _ qq426)
                                                         have qq428 := HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419422252962511616956132615716329097525684176000 378393992016083571371272563464126251138988000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq429 := HeckeWeil.Money.payRight _ _ _ qq52 _ (HeckeWeil.Money.payLeft _ _ _ qq11 _ qq428)
                                                         have qq430 := HeckeWeil.Money.payLeft _ _ _ qq380 _ (HeckeWeil.Money.payLeft _ _ _ qq412 _ qq429)
                                                         let qq431 := qq52 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823164000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq11)
                                                         let qq432 := qq431 + qq412
                                                         have qq433 := HeckeWeil.Money.payScale 189196996008041785685636281732063125569494000 2
                                                           (qq52 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419422252962511616956132615716329097525684176000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq11) + qq412 + qq380) (qq432 + qq380) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq430
                                                         have qq434 := HeckeWeil.Money.payRight _ _ _ qq37 _ (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ qq45 qq341 _
                                                           (@HeckeWeil.Money.payLeft 189196996008041785685636281732063125569494000 _ _ qq44 _ (@HeckeWeil.Money.payLeaf 0 189196996008041785685636281732063125569494000 _)))
                                                         have qq435 := HeckeWeil.Money.payRight _ _ _ qq432 _ (HeckeWeil.Money.payLeft _ _ _ qq49 _ qq434)
                                                         have qq436 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq442 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                         have qq446 := fun (qq437 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq438 : HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq440 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                                           (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq437 :); have qq441 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                           (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq438 :); have qq445 := (fun (qq439 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                           have qq443 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq442 qq439 :); have qq444 := (HeckeWeil.Money.stepTT _ _ _ qq440 (HeckeWeil.Money.stepTT _ _ _ qq441 qq443) :);
                                                           (HeckeWeil.Money.crash _ qq444 :) :); (HeckeWeil.Money.refuteLt _ _ qq445 :)
                                                         have qq447 := HeckeWeil.Money.protectCut _ qq446 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                         have qq448 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                           (HeckeWeil.Money.Bridge.dyadic _ _ _ qq436 2) HeckeWeil.Money.DB.onePos qq447
                                                         have qq449 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq380 _ qq427) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq433 qq435) qq448
                                                         have qq450 := HeckeWeil.Money.payRight _ _ _ qq431 _ (@HeckeWeil.Money.payLeft 14000 _ qq350 qq262 qq14 (@HeckeWeil.Money.payLeft 14000 _ qq238 qq19 qq14
                                                           (@HeckeWeil.Money.payLeaf 10000 14000 qq14)))
                                                         let qq451 := qq37 + (qq341 + qq45) + qq49
                                                         have qq452 := HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823164000 14000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq453 := HeckeWeil.Money.payRight _ _ _ qq52 _ (HeckeWeil.Money.payLeft _ _ _ qq11 _ qq452)
                                                         let qq454 := HeckeWeil.Money.scale 10000 qq14 + qq19
                                                         let qq455 := qq454 + qq262
                                                         have qq456 := HeckeWeil.Money.payLeft _ _ _ qq451 _ (HeckeWeil.Money.payLeft _ _ _ qq455 _ qq453)
                                                         let qq457 := qq52 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823178000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq11)
                                                         let qq458 := qq457 + qq455
                                                         have qq459 := HeckeWeil.Money.payScale 14000 1 (qq431 + qq455 + qq451) (qq458 + qq451) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq456
                                                         have qq460 := HeckeWeil.Money.payLeft _ _ _ qq49 _ (@HeckeWeil.Money.payRight 14000 _ qq46 qq37 qq39 (@HeckeWeil.Money.payLeft 14000 qq341 qq40 qq45 qq39
                                                           (@HeckeWeil.Money.payLeaf 0 14000 qq39)))
                                                         have qq461 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq459 (HeckeWeil.Money.payRight _ _ _ qq458 _ qq460)
                                                         let qq463 := qq22 + qq38
                                                         let qq466 := HeckeWeil.Money.scale 2 qq22
                                                         let qq468 := HeckeWeil.Money.scale 2 qq38
                                                         let qq469 := HeckeWeil.Money.scale 0 qq463
                                                         let qq470 := qq469 + HeckeWeil.Money.scale 2 qq13
                                                         have qq471 := HeckeWeil.Money.payLeft _ _ _ qq470 _ (@HeckeWeil.Money.payLeft 2 qq466 _ qq468 qq22 (@HeckeWeil.Money.payLeaf 2 2 qq22))
                                                         let qq472 := HeckeWeil.Money.scale 4 qq22
                                                         have qq473 := HeckeWeil.Money.payRight _ _ _ qq472 _ (HeckeWeil.Money.payLeaf 2 2 qq38)
                                                         have qq474 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq471 (HeckeWeil.Money.payLeft _ _ _ qq470 _ qq473)
                                                         have qq476 := HeckeWeil.Money.payRight _ _ _ qq469 _ (HeckeWeil.Money.payLeaf 0 2 qq13)
                                                         let qq477 := HeckeWeil.Money.scale 4 qq38
                                                         let qq478 := qq472 + qq477
                                                         let qq479 := HeckeWeil.Money.scale 0 qq13
                                                         have qq480 := HeckeWeil.Money.payLeft _ _ _ qq479 _ (HeckeWeil.Money.payLeaf 0 2 qq463)
                                                         let qq482 := qq466 + qq477
                                                         let qq483 := HeckeWeil.Money.scale 2 qq463
                                                         let qq484 := qq483 + qq479
                                                         have qq485 := HeckeWeil.Money.payScale 1 2 (qq482 + qq484) (qq478 + qq484) qq22 (@HeckeWeil.Money.payLeft 2 _ qq478 _ qq22 (@HeckeWeil.Money.payLeft 2 qq466 qq472 qq477 qq22
                                                           (@HeckeWeil.Money.payLeaf 2 2 qq22)))
                                                         have qq490 := fun (qq462 : qq463 = qq463) (qq464 : qq13 < qq463) (qq465 : qq466 < qq13) => have qq475 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ qq463
                                                           (@HeckeWeil.Money.payLeft 2 _ _ _ qq463 (@HeckeWeil.Money.payLeaf 0 2 qq463))) qq474 (HeckeWeil.Money.weakenEq _ _ qq462) :); have qq481 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                           (HeckeWeil.Money.payRight _ _ _ qq478 _ qq476) (HeckeWeil.Money.payRight _ _ _ qq478 _ qq480) qq464 :); have qq486 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq485
                                                           (@HeckeWeil.Money.payRight 1 qq484 _ qq482 qq13 (@HeckeWeil.Money.payRight 1 qq479 _ qq483 qq13 (@HeckeWeil.Money.payLeaf 0 1 qq13))) qq465 :); have qq489 := (fun
                                                           (qq467 : qq468 < qq13) => have qq487 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq38 (@HeckeWeil.Money.payLeft 2 _ qq482 _ qq38
                                                           (@HeckeWeil.Money.payRight 2 qq468 qq477 qq466 qq38 (HeckeWeil.Money.payLeaf 2 2 qq38)))) (@HeckeWeil.Money.payRight 1 _ _ _ qq13 (@HeckeWeil.Money.payRight 1 _ _ qq483 qq13
                                                           (@HeckeWeil.Money.payLeaf 1 1 qq13))) qq467 :); have qq488 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq475 qq481) (HeckeWeil.Money.stepTT _ _ _ qq486 qq487) :);
                                                           (HeckeWeil.Money.crash _ qq488 :) :); (HeckeWeil.Money.refuteLt _ _ qq489 :)
                                                         have qq491 := HeckeWeil.Money.Translate.rsub (2 * C0) (-3 * C0)
                                                         have qq492 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                         have qq493 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                         have qq494 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                         have qq495 := HeckeWeil.Money.NormLemma.tr _ _ _ qq492 (HeckeWeil.Money.NormLemma.tr _ _ _ qq493 qq494)
                                                         have qq496 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq495
                                                         have qq497 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq496
                                                         have qq498 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                         have qq499 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq497 qq498)
                                                         have qq500 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq499
                                                         have qq501 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
                                                         have qq502 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                         have qq503 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq502 qq499
                                                         have qq504 := HeckeWeil.Money.NormLemma.tr _ _ _ qq503 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tineg _ _) (@HeckeWeil.Money.NormLemma.co _ _ _
                                                           (@HeckeWeil.Money.NormLemma.qp_mul 2 0 99999999999999999999 0 299999999999999999999 0 rfl)))
                                                         have qq505 := HeckeWeil.Money.NormLemma.nene (HeckeWeil.Money.NormLemma.qp 299999999999999999999 0)
                                                         have qq506 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ qq504) qq505
                                                         have qq507 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq500 qq501) qq506
                                                         have qq508 := HeckeWeil.Money.NormLemma.qp_add 199999999999999999999 0 299999999999999999999 0 499999999999999999999 0 rfl
                                                         have qq509 := HeckeWeil.Money.NormLemma.tr _ (2 * OfScientific.ofScientific 1 false 20 + -(-3 * OfScientific.ofScientific 1 false 20)) _ qq491
                                                           (HeckeWeil.Money.NormLemma.tr _ _ _ qq507 qq508)
                                                         have qq510 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) (HeckeWeil.Money.NormLemma.qp_nat 38)
                                                         have qq511 := HeckeWeil.Money.NormLemma.tr _ _ _ qq510 (HeckeWeil.Money.NormLemma.rpnat qq5 38)
                                                         have qq512 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq5 (Nat.cast (OfNat.ofNat (nat_lit 39)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 39) qq511
                                                         have qq513 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq512
                                                         have qq514 := HeckeWeil.Money.NormLemma.tr _ _ _ qq513 (HeckeWeil.Money.NormLemma.ticomm qq4 qq17)
                                                         have qq515 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq509 qq514
                                                         have qq516 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq6) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                         have qq517 := HeckeWeil.Money.NormLemma.ticomm qq6 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                         have qq518 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq516 qq517) (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                         have qq519 := HeckeWeil.Money.NormLemma.tr _ _ _ qq518 (HeckeWeil.Money.NormLemma.rpnat qq32 2)
                                                         have qq520 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq6 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3)))) _ (HeckeWeil.Money.Translate.rpowN
                                                           (Param.L u) 3) qq519
                                                         have qq521 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq520
                                                         have qq522 := HeckeWeil.Money.NormLemma.tr _ _ _ qq521 (HeckeWeil.Money.NormLemma.ticomm qq4 qq35)
                                                         have qq523 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq515 qq522
                                                         have qq524 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) (HeckeWeil.Money.NormLemma.qp_nat 39)
                                                         have qq525 := HeckeWeil.Money.NormLemma.tr _ _ _ qq524 (HeckeWeil.Money.NormLemma.rpnat qq5 39)
                                                         have qq526 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq5 (Nat.cast (OfNat.ofNat (nat_lit 40)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 40) qq525
                                                         have qq527 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq526
                                                         have qq528 := HeckeWeil.Money.NormLemma.tr _ _ _ qq527 (HeckeWeil.Money.NormLemma.ticomm qq4 (qq5 ^ 40))
                                                         have qq529 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq523 qq528
                                                         let qq532 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq23
                                                         have qq537 := fun (qq531 : qq532 < qq14) (qq533 : 0 < qq13) => have qq536 := (fun (qq534 : qq13 ≤ qq466) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq13 qq14
                                                           (HeckeWeil.Money.Bridge.right qq13) _ qq466 qq532 (@HeckeWeil.Money.Bridge.dyadic _ qq22 qq23 (@HeckeWeil.Money.Bridge.right qq22) 1) qq533 qq534) qq531 :);
                                                           (HeckeWeil.Money.refuteLe _ _ qq536 :)
                                                         have qq559 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1) _
                                                           (HeckeWeil.Money.payLeaf 0 1638400000 qq6)
                                                         have qq560 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) _ qq559
                                                         let qq561 := HeckeWeil.Money.scale 40960000 qq9
                                                         let qq562 := HeckeWeil.Money.scale 40960000 qq14
                                                         let qq563 := HeckeWeil.Money.scale 40960000 qq16
                                                         let qq564 := HeckeWeil.Money.scale 40960000 qq20
                                                         let qq565 := qq563 + (HeckeWeil.Money.scale 40960000 qq18 + qq564)
                                                         let qq566 := qq561 + qq562 + qq565
                                                         let qq567 := HeckeWeil.Money.scale 40960000 qq23
                                                         let qq568 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 qq26
                                                         let qq569 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 qq43
                                                         let qq570 := qq568 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq569)
                                                         let qq571 := qq567 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0)) + qq570
                                                         let qq572 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 qq47
                                                         let qq573 := qq572 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 409600000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                         let qq574 := qq571 + (qq573 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 860160000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0)))))
                                                         have qq575 := HeckeWeil.Money.payLeft _ _ _ qq574 _ (HeckeWeil.Money.payLeft _ _ _ qq566 _ qq560)
                                                         let qq576 := HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1 + qq65 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1)))
                                                         let qq577 := HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1 + HeckeWeil.Money.scale 1638400000 qq6
                                                         let qq578 := qq577 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) + qq566 + qq574
                                                         have qq579 := HeckeWeil.Money.payScale 40960000 40 (qq576 + qq566 + qq574) qq578 qq6 qq575
                                                         have qq580 := HeckeWeil.Money.payRight _ _ _ qq576 _ (@HeckeWeil.Money.payLeft 40960000 _ _ qq565 qq9 (@HeckeWeil.Money.payLeft 40960000 qq561 _ qq562 qq9
                                                           (@HeckeWeil.Money.payLeaf 40960000 40960000 qq9)))
                                                         let qq582 := HeckeWeil.Money.scale 81920000 qq9 + qq562
                                                         have qq583 := HeckeWeil.Money.payRight _ _ _ qq582 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq563 qq18 (@HeckeWeil.Money.payLeft 40960000 _ _ qq564 qq18
                                                           (@HeckeWeil.Money.payLeaf 0 40960000 qq18)))
                                                         have qq584 := HeckeWeil.Money.payLeft _ _ _ qq574 _ (HeckeWeil.Money.payRight _ _ _ qq576 _ qq583)
                                                         have qq585 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1) _
                                                           (HeckeWeil.Money.payLeaf 0 1597440000 qq6)
                                                         have qq586 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) _ qq585
                                                         let qq587 := HeckeWeil.Money.scale 0 qq18 + qq564
                                                         let qq588 := qq582 + (qq563 + qq587)
                                                         have qq589 := HeckeWeil.Money.payLeft _ _ _ qq574 _ (HeckeWeil.Money.payLeft _ _ _ qq588 _ qq586)
                                                         let qq590 := HeckeWeil.Money.scale 1597440000 qq6
                                                         let qq591 := HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1 + qq590
                                                         let qq592 := qq591 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) + qq588 + qq574
                                                         have qq593 := HeckeWeil.Money.payScale 40960000 39 (qq576 + qq588 + qq574) qq592 qq6 qq589
                                                         have qq595 := HeckeWeil.Money.payLeaf 966040406068848431212400395923286209987189145599999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 139379657490816394634598239204052259412377600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                         have qq596 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq590 _ qq595)
                                                         have qq597 := HeckeWeil.Money.payLeft _ _ _ qq574 _ (HeckeWeil.Money.payLeft _ _ _ qq588 _ qq596)
                                                         let qq598 := HeckeWeil.Money.scale 966040406068848431212400395923286209987189145599999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1 + qq590
                                                         let qq599 := qq598 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) + qq588
                                                         let qq600 := qq599 + qq574
                                                         have qq601 := HeckeWeil.Money.payScale 13937965749081639463459823920405225941237760000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq600 qq592 1 qq597
                                                         have qq602 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                         have qq603 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1)) _ qq602
                                                         have qq604 := HeckeWeil.Money.payLeft _ _ _ qq588 _ (HeckeWeil.Money.payRight _ _ _ qq598 _ qq603)
                                                         have qq605 := HeckeWeil.Money.payScale 13937965749081639463459823920405225941237760000 1 qq600 (qq598 + (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) + qq588 + qq574)
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq574 _ qq604)
                                                         have qq607 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                         have qq608 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq607
                                                         have qq609 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 860160000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq572 _ qq608)
                                                         have qq610 := HeckeWeil.Money.payRight _ _ _ qq599 _ (HeckeWeil.Money.payRight _ _ _ qq571 _ qq609)
                                                         have qq612 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225940787200000 (Real.log 1)
                                                         have qq613 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq612
                                                         have qq614 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq613
                                                         have qq615 := HeckeWeil.Money.payLeft _ _ _ qq588 _ (HeckeWeil.Money.payRight _ _ _ qq598 _ qq614)
                                                         let qq616 := qq572 + (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 409600000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                         let qq617 := qq616 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 860160000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                         have qq618 := HeckeWeil.Money.payLeft _ _ _ (qq571 + qq617) _ qq615
                                                         have qq622 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0))
                                                         have qq623 := HeckeWeil.Money.payLeft _ _ _ qq570 _ (HeckeWeil.Money.payRight _ _ _ qq567 _ qq622)
                                                         let qq624 := qq598 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882024960000 (Real.log 1))) + qq588
                                                         have qq625 := HeckeWeil.Money.payRight _ _ _ qq624 _ (HeckeWeil.Money.payLeft _ _ _ qq617 _ qq623)
                                                         have qq626 := HeckeWeil.Money.payLeaf 409600000 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have qq627 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq626
                                                         have qq628 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 860160000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq572 _ qq627)
                                                         let qq629 := qq567 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0)) + qq570
                                                         have qq630 := HeckeWeil.Money.payRight _ _ _ qq624 _ (HeckeWeil.Money.payRight _ _ _ qq629 _ qq628)
                                                         let qq631 := qq572 + (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 819200000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                         have qq632 := HeckeWeil.Money.payScale 40960000 10 (qq624 + (qq629 + qq617)) (qq624 + (qq629 + (qq631 + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq630
                                                         have qq633 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))
                                                         have qq634 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq633
                                                         have qq635 := HeckeWeil.Money.payRight _ _ _ qq629 _ (HeckeWeil.Money.payRight _ _ _ qq631 _ qq634)
                                                         have qq636 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq632 (HeckeWeil.Money.payRight _ _ _ qq624 _ qq635)
                                                         have qq638 := HeckeWeil.Money.payLeaf 860160000 819200000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                         have qq639 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq638
                                                         have qq640 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq639
                                                         have qq641 := HeckeWeil.Money.payRight _ _ _ qq629 _ (HeckeWeil.Money.payRight _ _ _ qq616 _ qq640)
                                                         let qq642 := qq629 + (qq616 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1679360000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0)))))
                                                         have qq643 := HeckeWeil.Money.payScale 409600000 2 (qq624 + (qq629 + (qq616 + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) (qq624 + qq642) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq624 _ qq641)
                                                         have qq644 := HeckeWeil.Money.payLeaf 27875931498163278926919647840810451882024960000 409600000 (Real.log 1)
                                                         have qq645 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq644
                                                         have qq646 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq645
                                                         have qq647 := HeckeWeil.Money.payLeft _ _ _ qq588 _ (HeckeWeil.Money.payRight _ _ _ qq598 _ qq646)
                                                         have qq648 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq643 (HeckeWeil.Money.payLeft _ _ _ qq642 _ qq647)
                                                         have qq650 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1679360000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq633
                                                         have qq651 := HeckeWeil.Money.payRight _ _ _ qq629 _ (HeckeWeil.Money.payRight _ _ _ qq616 _ qq650)
                                                         let qq652 := qq598 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882434560000 (Real.log 1))) + qq588
                                                         have qq653 := HeckeWeil.Money.payLeaf 1679360000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                         have qq654 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq653
                                                         have qq655 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq654
                                                         have qq656 := HeckeWeil.Money.payRight _ _ _ qq629 _ (HeckeWeil.Money.payRight _ _ _ qq616 _ qq655)
                                                         let qq657 := qq616 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1720320000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                         let qq658 := qq629 + qq657
                                                         let qq659 := qq652 + qq658
                                                         have qq660 := HeckeWeil.Money.payScale 40960000 1 (qq652 + (qq629 + (qq616 + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1679360000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) qq659 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq652 _ qq656)
                                                         have qq661 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))
                                                         have qq662 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq661
                                                         have qq663 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq662
                                                         have qq664 := HeckeWeil.Money.payRight _ _ _ qq629 _ (HeckeWeil.Money.payRight _ _ _ qq616 _ qq663)
                                                         have qq665 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq660 (HeckeWeil.Money.payRight _ _ _ qq652 _ qq664)
                                                         have qq667 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000 819200000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq668 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27875931498163278926919647840810451882434560000 (Real.log 1)) _ qq667
                                                         have qq669 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq668
                                                         have qq670 := HeckeWeil.Money.payLeft _ _ _ qq588 _ (HeckeWeil.Money.payRight _ _ _ qq598 _ qq669)
                                                         have qq671 := HeckeWeil.Money.payScale 40960000 20 qq659 (qq598 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559114401830000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882434560000 (Real.log 1))) + qq588 + qq658) (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq658 _ qq670)
                                                         have qq672 := HeckeWeil.Money.payLeaf 27875931498163278926919647840810451882434560000 40960000 (Real.log 1)
                                                         have qq673 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559114401830000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq672
                                                         have qq674 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq673
                                                         have qq675 := HeckeWeil.Money.payLeft _ _ _ qq588 _ (HeckeWeil.Money.payRight _ _ _ qq598 _ qq674)
                                                         have qq676 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq671 (HeckeWeil.Money.payLeft _ _ _ qq658 _ qq675)
                                                         let qq678 := qq236 + qq587
                                                         have qq679 := HeckeWeil.Money.payLeft _ _ _ qq678 _ (@HeckeWeil.Money.payLeft 40960000 qq561 _ qq562 qq9 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq9))
                                                         let qq680 := qq598 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559114401830000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1)))
                                                         have qq681 := HeckeWeil.Money.payLeft _ _ _ qq658 _ (HeckeWeil.Money.payRight _ _ _ qq680 _ qq679)
                                                         have qq682 := HeckeWeil.Money.payLeft _ _ _ qq587 _ (HeckeWeil.Money.payLeaf 0 40960000 qq16)
                                                         have qq683 := HeckeWeil.Money.payRight 40960000 qq678 (qq563 + qq587) qq582 qq16 qq682
                                                         have qq684 := HeckeWeil.Money.payLeft _ _ _ qq658 _ (HeckeWeil.Money.payRight _ _ _ qq680 _ qq683)
                                                         have qq685 := HeckeWeil.Money.payRight _ _ _ qq561 _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq14)
                                                         have qq686 := HeckeWeil.Money.payRight _ _ _ qq680 _ (HeckeWeil.Money.payLeft _ _ _ qq678 _ qq685)
                                                         have qq690 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq18) _ (HeckeWeil.Money.payLeaf 0 40960000 qq20)
                                                         let qq691 := qq561 + HeckeWeil.Money.scale 81920000 qq14
                                                         have qq692 := HeckeWeil.Money.payRight _ _ _ qq691 _ (HeckeWeil.Money.payRight _ _ _ qq236 _ qq690)
                                                         have qq693 := HeckeWeil.Money.payLeft _ _ _ qq658 _ (HeckeWeil.Money.payRight _ _ _ qq680 _ qq692)
                                                         let qq694 := HeckeWeil.Money.scale 0 qq20
                                                         have qq695 := HeckeWeil.Money.payLeft _ _ _ qq694 _ (HeckeWeil.Money.payLeaf 0 40960000 qq18)
                                                         have qq696 := HeckeWeil.Money.payRight _ _ _ qq691 _ (HeckeWeil.Money.payRight _ _ _ qq236 _ qq695)
                                                         have qq697 := HeckeWeil.Money.payLeft _ _ _ qq658 _ (HeckeWeil.Money.payRight _ _ _ qq680 _ qq696)
                                                         let qq698 := HeckeWeil.Money.scale 40960000 qq18 + qq694
                                                         have qq699 := HeckeWeil.Money.payLeft _ _ _ qq698 _ (HeckeWeil.Money.payLeaf 0 40960000 qq16)
                                                         have qq700 := HeckeWeil.Money.payRight _ _ _ qq680 _ (HeckeWeil.Money.payRight _ _ _ qq691 _ qq699)
                                                         have qq701 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq697 (HeckeWeil.Money.payLeft _ _ _ qq658 _ qq700)
                                                         have qq703 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 40960000 qq23)
                                                         have qq704 := HeckeWeil.Money.payLeft _ _ _ qq657 _ (HeckeWeil.Money.payLeft _ _ _ qq570 _ qq703)
                                                         let qq705 := qq680 + (qq691 + (qq563 + qq698))
                                                         let qq706 := HeckeWeil.Money.scale 0 qq23
                                                         have qq707 := HeckeWeil.Money.payLeft _ _ _ qq570 _ (HeckeWeil.Money.payRight _ _ _ qq706 _ qq622)
                                                         have qq708 := HeckeWeil.Money.payRight _ _ _ qq705 _ (HeckeWeil.Money.payLeft _ _ _ qq657 _ qq707)
                                                         have qq709 := HeckeWeil.Money.payRight _ _ _ qq680 _ (@HeckeWeil.Money.payRight 40960000 _ qq565 qq691 qq20 (@HeckeWeil.Money.payRight 40960000 qq698 _ qq563 qq20
                                                           (@HeckeWeil.Money.payRight 40960000 qq694 qq564 _ qq20 (HeckeWeil.Money.payLeaf 0 40960000 qq20))))
                                                         let qq710 := qq706 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0))
                                                         let qq711 := qq710 + qq570
                                                         have qq712 := HeckeWeil.Money.payLeft _ _ _ (qq711 + qq657) _ qq709
                                                         have qq714 := HeckeWeil.Money.payLeaf 0 13937965749081639463459823920405225941237760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         have qq715 := HeckeWeil.Money.payRight _ _ _ qq568 _ (HeckeWeil.Money.payLeft _ _ _ qq569 _ qq714)
                                                         let qq716 := HeckeWeil.Money.scale 0 qq47 + (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 409600000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0))) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1720320000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                         have qq717 := HeckeWeil.Money.payLeft _ _ _ qq716 _ (HeckeWeil.Money.payRight _ _ _ qq710 _ qq715)
                                                         let qq718 := qq691 + qq565
                                                         let qq719 := qq680 + qq718
                                                         have qq720 := HeckeWeil.Money.payLeaf 0 13937965749081639463459823920405225941237760000 qq47
                                                         have qq721 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 409600000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq720
                                                         have qq722 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1720320000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ qq721
                                                         have qq723 := HeckeWeil.Money.payRight _ _ _ qq719 _ (HeckeWeil.Money.payRight _ _ _ qq711 _ qq722)
                                                         have qq724 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq719 _ qq717) qq723
                                                         have qq725 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000 qq43
                                                         have qq726 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq725
                                                         have qq727 := HeckeWeil.Money.payRight _ _ _ qq710 _ (HeckeWeil.Money.payRight _ _ _ qq568 _ qq726)
                                                         have qq728 := HeckeWeil.Money.payRight _ _ _ qq719 _ (HeckeWeil.Money.payLeft _ _ _ qq716 _ qq727)
                                                         have qq730 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 966040406068848431212400395923286209987189145599999999999999999999999999999999999999999999999999991391034317276850320407572631690042611064436297719116 1
                                                         have qq731 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559114401830000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq590 _ qq730)
                                                         let qq732 := qq710 + (qq568 + (HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 qq43))
                                                         let qq733 := qq732 + qq716
                                                         have qq734 := HeckeWeil.Money.payLeft _ _ _ qq733 _ (HeckeWeil.Money.payLeft _ _ _ qq718 _ qq731)
                                                         let qq735 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 1 + qq590
                                                         let qq736 := qq735 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559114401830000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) + qq718 + qq733
                                                         have qq737 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599999999999999999999999999999999999999999999999999999998757904244304840617574314331509167885018674981636 6931 qq736
                                                           (qq719 + qq733) 1 qq734
                                                         have qq738 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559114401830000 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987579042443048406175743143315091678850186749816360000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq739 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1)) _ qq738
                                                         have qq740 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq739
                                                         have qq741 := HeckeWeil.Money.payLeft _ _ _ qq718 _ (HeckeWeil.Money.payRight _ _ _ qq735 _ qq740)
                                                         let qq742 := qq735 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2787593149816327892691964784081045188247551999999999999999999999999999999999999999999999999999999975159896821644192964616536407293010379745864218190000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) + qq718 + qq733
                                                         have qq743 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599999999999999999999999999999999999999999999999999999998757904244304840617574314331509167885018674981636 10000 qq736 qq742
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq733 _ qq741)
                                                         have qq745 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987579042443048406175743143315091678850186750635560000 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq746 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1)) _ qq745
                                                         have qq747 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq746
                                                         have qq748 := HeckeWeil.Money.payLeft _ _ _ qq718 _ (HeckeWeil.Money.payRight _ _ _ qq735 _ qq747)
                                                         let qq749 := qq735 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987579042443048406175743143315091678850186750635560000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) + qq718 + qq733
                                                         have qq750 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599999999999999999999999999999999999999999999999999999998758085437859578678887339309220133152955911358263 10000 qq749 qq742
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq733 _ qq748)
                                                         have qq751 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1
                                                         have qq752 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987579042443048406175743143315091678850186750635560000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq590 _ qq751)
                                                         have qq753 := HeckeWeil.Money.payLeft _ _ _ qq733 _ (HeckeWeil.Money.payLeft _ _ _ qq718 _ qq752)
                                                         let qq754 := HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391062193208348483686499551337883421516318773239116 1 + qq590
                                                         let qq755 := qq754 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987579042443048406175743143315091678850186750635560000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) + qq718
                                                         have qq756 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599999999999999999999999999999999999999999999999999999998758085437859578678887339309220133152955911358263 6932 qq749
                                                           (qq755 + qq733) 1 qq753
                                                         have qq760 := HeckeWeil.Money.payRight _ _ _ qq755 _ (@HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 _ qq716 qq732 _
                                                           (@HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 _ _ _ _ (@HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 _ _ _ _ qq608)))
                                                         have qq761 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 409600000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq720
                                                         have qq762 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1720320000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ qq761
                                                         have qq763 := HeckeWeil.Money.payRight _ _ _ qq755 _ (HeckeWeil.Money.payRight _ _ _ qq732 _ qq762)
                                                         have qq765 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000 qq26
                                                         let qq766 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq569
                                                         have qq767 := HeckeWeil.Money.payRight _ _ _ qq710 _ (HeckeWeil.Money.payLeft _ _ _ qq766 _ qq765)
                                                         let qq768 := qq573 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1720320000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                         have qq769 := HeckeWeil.Money.payRight _ _ _ qq755 _ (HeckeWeil.Money.payLeft _ _ _ qq768 _ qq767)
                                                         have qq771 := HeckeWeil.Money.payLeaf 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 13937965749081639463459823920405225941237760000 1
                                                         have qq772 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq590 _ qq771)
                                                         let qq773 := qq710 + (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 qq26 + qq766) + qq768
                                                         have qq774 := HeckeWeil.Money.payLeft _ _ _ qq773 _ (HeckeWeil.Money.payLeft _ _ _ qq718 _ qq772)
                                                         have qq775 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 _ _ _ qq26
                                                           (HeckeWeil.Money.payLeft _ _ _ qq768 _ qq767)) qq774
                                                         have qq776 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987579042443048406175743143315091678850186750635560000 1784059615882449851322857461811868920478433280000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq777 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1)) _ qq776
                                                         have qq778 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq777
                                                         have qq779 := HeckeWeil.Money.payLeft _ _ _ qq718 _ (HeckeWeil.Money.payRight _ _ _ qq754 _ qq778)
                                                         let qq780 := qq755 + qq773
                                                         have qq781 := HeckeWeil.Money.payScale 13937965749081639463459823920405225941237760000 128 qq780 (qq754 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) + qq718 + qq773) (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq773 _ qq779)
                                                         have qq782 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq775 (HeckeWeil.Money.payNeg _ _ _ _ qq781)
                                                         let qq783 := qq710 + (qq568 + qq766) + qq768
                                                         have qq784 := HeckeWeil.Money.payScale 40960000 340282366920938463463374607431768211456 (qq591 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) + qq718 + qq783) qq780 qq413 qq782
                                                         have qq785 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1) _
                                                           (HeckeWeil.Money.payLeaf 1597440000 40960000 qq6)
                                                         have qq786 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) _ qq785
                                                         have qq787 := HeckeWeil.Money.payLeft _ _ _ qq783 _ (HeckeWeil.Money.payLeft _ _ _ qq718 _ qq786)
                                                         have qq790 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000 (Real.log 1)
                                                         have qq791 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq790
                                                         have qq792 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq791
                                                         have qq793 := HeckeWeil.Money.payLeft _ _ _ qq718 _ (HeckeWeil.Money.payRight _ _ _ qq577 _ qq792)
                                                         have qq794 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000 27875931498163278926919647840810451882475520000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq795 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1)) _ qq794
                                                         have qq796 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq795
                                                         have qq797 := HeckeWeil.Money.payLeft _ _ _ qq718 _ (HeckeWeil.Money.payRight _ _ _ qq577 _ qq796)
                                                         let qq798 := qq577 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559111544360000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1)))
                                                         have qq799 := HeckeWeil.Money.payScale 13937965749081639463459823920405225941237760000 2 (qq577 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) + qq718 + qq783) (qq798 + qq718 + qq783)
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq783 _ qq797)
                                                         have qq800 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq799 (@HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 qq783 _ _ _
                                                           (@HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 _ qq711 qq768 _ (HeckeWeil.Money.payRight _ _ _ qq710 _ qq715)))
                                                         have qq802 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559111544360000 40960000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq803 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1)) _ qq802
                                                         have qq804 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq803
                                                         have qq805 := HeckeWeil.Money.payLeft _ _ _ qq566 _ (HeckeWeil.Money.payRight _ _ _ qq577 _ qq804)
                                                         let qq806 := qq711 + qq768
                                                         let qq807 := qq577 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559111585320000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) + qq566
                                                         have qq808 := HeckeWeil.Money.payScale 40960000 1 (qq798 + qq566 + qq806) (qq807 + qq806) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq806 _ qq805)
                                                         have qq809 := HeckeWeil.Money.payLeft _ _ _ qq768 _ (@HeckeWeil.Money.payLeft 40960000 qq710 _ qq570 qq23 (@HeckeWeil.Money.payLeft 40960000 qq706 qq567 _ qq23
                                                           (HeckeWeil.Money.payLeaf 0 40960000 qq23)))
                                                         have qq810 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq808 (HeckeWeil.Money.payRight _ _ _ qq807 _ qq809)
                                                         have qq812 := HeckeWeil.Money.payLeaf 860160000 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                         have qq813 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq812
                                                         have qq814 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq813
                                                         have qq815 := HeckeWeil.Money.payRight _ _ _ qq571 _ (HeckeWeil.Money.payRight _ _ _ qq573 _ qq814)
                                                         let qq816 := qq807 + qq574
                                                         have qq817 := HeckeWeil.Money.payScale 210000 4096 qq816 (qq807 + (qq571 + qq768)) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq807 _ qq815)
                                                         have qq818 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559111585320000 1997310000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have qq819 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1)) _ qq818
                                                         have qq820 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq819
                                                         have qq821 := HeckeWeil.Money.payLeft _ _ _ qq566 _ (HeckeWeil.Money.payRight _ _ _ qq577 _ qq820)
                                                         have qq822 := HeckeWeil.Money.payScale 210000 9511 qq816 qq578 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq574 _ qq821)
                                                         have qq828 := fun (qq538 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           (qq539 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq413 ≤ qq6) (qq540 : qq43 ≤ qq26) (qq541 : qq43 = Real.log (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + qq47) (qq542 : qq23 = Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0) + qq20) (qq543 : qq20 = qq18 + qq16)
                                                           (qq544 : qq14 = qq9 + qq16) (qq545 : Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq47) (qq546 : HeckeWeil.Money.scale 4096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq547 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1048575 0) = HeckeWeil.Money.scale 20 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq548 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 5242879 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))
                                                           (qq549 : Real.log (HeckeWeil.Money.NormLemma.qp 24 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log 1) (qq550 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))
                                                           (qq551 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                                           (qq552 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq553 : Real.log 1 = 0) (qq554 : Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                           (qq555 : HeckeWeil.Money.scale 1
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                           (qq556 : qq18 = HeckeWeil.Money.scale 39 qq6) (qq557 : qq9 = HeckeWeil.Money.scale 40 qq6) => have qq581 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq579
                                                           (HeckeWeil.Money.payLeft _ _ _ qq574 _ qq580) (HeckeWeil.Money.flipEq _ _ qq557) :); have qq594 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq584 qq593
                                                           (HeckeWeil.Money.weakenEq _ _ qq556) :); have qq606 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq601 qq605 (@HeckeWeil.Money.flipEq _ _ qq555) :);
                                                           have qq611 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq574 _ qq604) qq610 (@HeckeWeil.Money.flipEq _ _ qq554) :);
                                                           have qq619 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 13937965749081639463459823920405225940787200000 _) qq618 (HeckeWeil.Money.flipEq _ _ qq553) :);
                                                           have qq620 := (HeckeWeil.Money.stepLL _ _ _ qq606 (HeckeWeil.Money.stepLL _ _ _ qq611 qq619) :); have qq621 := (HeckeWeil.Money.stepLL _ _ _
                                                           (HeckeWeil.Money.stepLL _ _ _ qq581 qq594) qq620 :); have qq637 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq625 qq636 (@HeckeWeil.Money.weakenEq _ _ qq550) :);
                                                           have qq649 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 409600000 _ _ qq624 _ (@HeckeWeil.Money.payRight 409600000 _ _ qq629 _
                                                           (@HeckeWeil.Money.payLeft 409600000 qq616 qq631 _ _ (HeckeWeil.Money.payRight _ _ _ qq572 _ qq627)))) qq648 (@HeckeWeil.Money.weakenEq _ _ qq549) :);
                                                           have qq666 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq652 _ qq651) qq665 (@HeckeWeil.Money.weakenEq _ _ qq548) :);
                                                           have qq677 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq652 _ qq664) qq676 (@HeckeWeil.Money.weakenEq _ _ qq547) :);
                                                           have qq687 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq681 qq684) (HeckeWeil.Money.payLeft _ _ _ qq658 _ qq686)
                                                           (@HeckeWeil.Money.flipEq qq14 _ qq544) :); have qq688 := (HeckeWeil.Money.stepLL _ _ _ qq666 (HeckeWeil.Money.stepLL _ _ _ qq677 qq687) :);
                                                           have qq689 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq637 qq649) qq688 :); have qq702 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq693 qq701
                                                           (@HeckeWeil.Money.weakenEq qq20 _ qq543) :); have qq713 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq705 _ qq704)
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq708 qq712) (@HeckeWeil.Money.weakenEq qq23 _ qq542) :); have qq729 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq724 qq728
                                                           (@HeckeWeil.Money.flipEq qq43 _ qq541) :); have qq744 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq737 qq743 qq552 :);
                                                           have qq757 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq750 qq756 qq551 :); have qq758 := (HeckeWeil.Money.stepLT _ _ _ qq729 (HeckeWeil.Money.stepTT _ _ _ qq744 qq757) :);
                                                           have qq759 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq702 qq713) qq758 :); have qq764 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq760 qq763 qq545 :);
                                                           have qq770 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 _ _ qq755 qq43
                                                           (@HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 _ qq732 _ qq43 qq727)) qq769 qq540 :);
                                                           have qq788 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq784 qq787 qq539 :); have qq789 := (HeckeWeil.Money.stepLL _ _ _ qq764 (HeckeWeil.Money.stepLL _ _ _ qq770 qq788) :);
                                                           have qq801 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq783 _ qq793) qq800 qq538 :); have qq823 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq817 qq822 qq546 :);
                                                           have qq827 := (fun (qq558 : qq14 ≤ qq532) => have qq811 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 40960000 _ _ _ qq14
                                                           (@HeckeWeil.Money.payRight 40960000 qq566 qq718 qq798 qq14 (@HeckeWeil.Money.payLeft 40960000 _ qq691 qq565 qq14 qq685))) qq810 qq558 :);
                                                           have qq824 := (HeckeWeil.Money.stepLL _ _ _ qq801 (HeckeWeil.Money.stepLL _ _ _ qq811 qq823) :); have qq825 := (HeckeWeil.Money.stepTL _ _ _ qq759
                                                           (HeckeWeil.Money.stepLL _ _ _ qq789 qq824) :); have qq826 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq621 qq689) qq825 :); (HeckeWeil.Money.crash _ qq826 :) :);
                                                           (HeckeWeil.Money.refuteLe _ _ qq827 :)
                                                         have qq829 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
                                                         have qq830 := HeckeWeil.Money.LogConst.splitLog 1048575 1 20 0 rfl
                                                         have qq831 := HeckeWeil.Money.LogConst.splitLog 5242879 4 1 1048575 rfl
                                                         have qq832 := HeckeWeil.Money.LogConst.splitLog 499999999999999999999 24 10 5242879 rfl
                                                         have qq833 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                         have qq834 := HeckeWeil.Money.protectCut _ qq828 qq448 qq423 qq395 qq291 (@HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos _ qq22
                                                           (@HeckeWeil.Money.DB.scaleSame 499999999999999999999 0 _) (HeckeWeil.Money.DB.mulPP _ _ qq248 (scale_pos q)))) qq249 qq232 (@HeckeWeil.Money.DB.logPosLe _ qq41
                                                           (@Real.exp_pos _) qq289) qq829 qq830 qq831 (HeckeWeil.Money.LogConst.splitLog 24 4 2 0 rfl) qq832 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one
                                                           (@Real.log_exp _) qq833 (HeckeWeil.Money.DB.powLog qq5 39) (HeckeWeil.Money.DB.powLog qq5 40)
                                                         have qq835 := HeckeWeil.Money.protectCut _ qq537 qq834 (HeckeWeil.Money.DB.mulPP _ _ qq231 (scale_pos q))
                                                         let qq839 := qq454 + qq29
                                                         have qq840 := HeckeWeil.Money.payLeft _ _ _ qq839 _ (@HeckeWeil.Money.payRight 4000 qq12 _ qq52 _ (@HeckeWeil.Money.payLeft 4000 _ _ qq11 _
                                                           (@HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000 4000 _)))
                                                         have qq841 := HeckeWeil.Money.payScale 4000 1 (qq53 + qq839 + qq50) (qq457 + qq839 + qq50) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq840)
                                                         have qq842 := HeckeWeil.Money.payLeft _ _ _ qq28 _ (@HeckeWeil.Money.payRight 4000 qq24 _ qq21 qq23 (@HeckeWeil.Money.payLeaf 4000 4000 qq23))
                                                         have qq843 := HeckeWeil.Money.payRight _ _ _ qq457 _ (HeckeWeil.Money.payRight _ _ _ qq454 _ qq842)
                                                         have qq844 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq841 (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq843)
                                                         have qq845 := HeckeWeil.Money.payRight _ _ _ qq53 _ (@HeckeWeil.Money.payLeft 4000 qq454 _ qq29 qq14 (@HeckeWeil.Money.payLeft 4000 _ qq15 qq19 qq14
                                                           (@HeckeWeil.Money.payLeaf 10000 4000 qq14)))
                                                         have qq846 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq844 (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq845) qq834
                                                         have qq850 := fun (qq1 : ¬(2 * C0 - -3 * C0) * (qq4 * X u ^ 39) + qq4 * Param.L u ^ 3 ≤ qq4 * X u ^ 40) => have qq530 := (HeckeWeil.Money.refuteLe _ _
                                                           (HeckeWeil.Money.Translate.no _ _ qq529 qq1) :); have qq836 := (HeckeWeil.Money.protectCut _ qq490 (HeckeWeil.Money.NormLemma.rr qq463) qq530 qq835 :);
                                                           have qq837 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq13) _ qq468 _ (@HeckeWeil.Money.Bridge.dyadic _ qq38 qq39 (@HeckeWeil.Money.Bridge.right qq38) 1)
                                                           (HeckeWeil.Money.DB.mulPP _ _ qq231 (scale_pos q)) qq836 :); have qq838 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq451 _ qq450) qq461 qq837 :);
                                                           have qq847 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq424 qq449) (HeckeWeil.Money.stepLT _ _ _ qq838 qq846) :); have qq848 := (HeckeWeil.Money.stepTT _ _ _
                                                           (HeckeWeil.Money.stepLT _ _ _ qq293 qq360) (HeckeWeil.Money.stepTT _ _ _ qq397 qq847) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq235 qq848) :)
                                                         exact Classical.byContradiction qq850)))

end Activation
end OAI.NumberTheory.ShaFiniteness
