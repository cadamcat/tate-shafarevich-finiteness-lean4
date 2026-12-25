-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Interest
public import OAI.NumberTheory.ShaFiniteness.Activation.Launch

/- Modified from ShaFiniteness.Activation.Launch; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 4096

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Stage Obj OAI.NumberTheory.RankCircuits EC ParamV Function Filter Activation MeasureTheory

namespace Activation

variable {u : ParamV} {D : ActDataV u}
variable {M : Type} {q : ℚ}
variable {W : WC D.script.wt} [W.Sound]
variable (P : Plate D.script W (actSlot q))

private lemma rrV (D : Script) (q r) : (actSlot q).ram D r = 6 * diffLog D.K r := by
  rw [OAI.NumberTheory.RankCircuits.Square.Stamp.ram, actSlot_t, actSlot_a,
    mul_right_comm, mul_div_cancel_right₀ _ (scale_pos q).ne']

/-- The canonical lattice shrunk per the extra rows. -/
structure HarnessV (g : Gauge D.script) (L : P.Bases) : Prop where
  ok : g.OK
  fin : ∀ᶠ v in cofinite, L v = P.base v
  le (v) : L v ≤ P.base v
  ram (v) : (P.enf v).down ((actSlot q).ram D.script v.1) ≤ L v
  extra (v) : ∀ i ∈ rows D.script, (P.hot v (g.extra i)).Sends (L v) (P.base v)

variable [FlagTheory.{1}]

/-- Comparison hypotheses at nonexceptional ramified places.
The indicated `X` witnesses path-invariance up to a small error. -/
def BridgeV (S : SwitchV D.arena M) (g : Gauge D.script) (B : D.script.Bop)
    (Ω : F P.obj.Cut) : Prop :=
  ∀ (v : FinPlace D.K), D.arena.Hot v.1 →
    ∃ X : D.script.Bop, X.Rat ∧ X.IntegralAt v.2 ∧ Bijective (P.act X) ∧
      (¬S.Involved v.2 → X = B) ∧
      gap (unwarp (P.act B) Ω) (unwarp (P.act X) Ω) ≤ fringeV u q ∧
      ∃ C : ℕ → D.script.Bop, (∀ i, (C i).Local v.2 ∧ (C i).BlockConst v.2) ∧
        (∑ i ∈ rows D.script, C i * g.G i) * X = g.G 0

variable {S : SwitchV D.arena M} {g : Gauge D.script} {B : D.script.Bop}
variable {L : P.Bases} {Ω : F P.obj.Cut}

open Classical in
private lemma local_tallyV
    (full : P.Full) (vol : P.obj.vol ≤ scale q)
    (hl : HarnessV P g L)
    (br : BridgeV P S g B Ω)
    {x y : F P.obj.Cut}
    (hx : Simple x) (hy : Simple y)
    (ox : x = warp (P.act (g.G 0)) (unwarp (P.act B) Ω))
    (oy : y = warp (P.act (g.G 0)) Ω)
    (v : FinPlace D.K) :
    (∫ t in Set.Ioc (-3*C0) (2*C0),
      (P.gainAt v (P.base v) (cut x t) - P.gainAt v (L v) (cut y t))) ≤ interestV q S v := by
  let δ := (actSlot q).ram D.script v.1
  have hr : δ = 6 * diffLog D.K v.1 := rrV _ _ _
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
      _ ≤ interestV q S v := by
        rw [interest_hotV _ _ hot, ← hr, ox, gap_warp]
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

      _ = interestV q S v := by
        have vI : volume.real I = 5*C0 := by
          rw [Real.volume_real_Ioc]; norm_num [C0]
        rw [setIntegral_const, vI, smul_eq_mul, hr]
        by_cases h : v.1 ∈ D.arena.exc
        · rw [interest_excV _ _ h]; ring
        · have unram : Unram D.K v.1 := by_contra fun e => hot ⟨h,e⟩
          rw [interest_unramV _ _ unram, unram.diffLog_eq]; ring

set_option maxHeartbeats 4000000 in
/-- Canonical tally transfer through the gauge and the actual switch. -/
theorem launchV
    (full : P.Full) (vol : P.obj.vol ≤ scale q)
    (hl : HarnessV P g L)
    (br : BridgeV P S g B Ω)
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
         exact Classical.byContradiction qq22)) (interestV q S)
    (fun v _ => local_tallyV P full vol hl br hx tin.simple e rfl v)).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl
    ((add_le_add le_rfl (interest_sumV q S I)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                          have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                          let qq4 := scale q
                                                          let qq5 : ℝ := Nat.cast (Param.r u.base)
                                                          let qq6 := Real.log qq5
                                                          have qq7 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 189196996008041785685636281732063125569494000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 156000 400000 qq6)
                                                          have qq8 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1) _ qq7
                                                          let qq9 := qq5 ^ 40
                                                          let qq10 := Real.log qq9
                                                          let qq11 := HeckeWeil.Money.scale 10000 qq10
                                                          let qq12 := HeckeWeil.Money.scale 189196996008041785685636281732063125569498000 (Real.log 1) + qq11
                                                          let qq13 := HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq12
                                                          let qq14 := qq9 * qq4
                                                          let qq15 := Real.log qq14
                                                          let qq16 := HeckeWeil.Money.scale 14000 qq15
                                                          let qq17 := Real.log qq4
                                                          let qq18 := qq5 ^ 39
                                                          let qq19 := Real.log qq18
                                                          let qq20 := HeckeWeil.Money.scale 4000 qq19
                                                          let qq21 := HeckeWeil.Money.scale 14000 qq17 + qq20
                                                          let qq22 := qq18 * qq4
                                                          let qq23 := Real.log qq22
                                                          let qq24 := HeckeWeil.Money.scale 4000 qq23
                                                          let qq25 := HeckeWeil.Money.NormLemma.qp 499999999999999999999 0 * qq22
                                                          let qq26 := Real.log qq25
                                                          let qq27 := HeckeWeil.Money.scale 4000 qq26
                                                          let qq28 := qq24 + qq27
                                                          let qq29 := Real.log qq6
                                                          let qq30 := HeckeWeil.Money.scale 189196996008041785685636281732063125569536000 qq29
                                                          let qq31 := HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0)) + qq30
                                                          let qq32 := qq28 + qq31
                                                          let qq33 := qq16 + qq21 + qq32
                                                          have qq34 := HeckeWeil.Money.payLeft _ _ _ qq33 _ (HeckeWeil.Money.payLeft _ _ _ qq13 _ qq8)
                                                          let qq35 := HeckeWeil.Money.NormLemma.qp 99 0 * qq6
                                                          let qq36 := Real.log qq35
                                                          let qq37 := HeckeWeil.Money.scale 42000 qq36
                                                          let qq38 := qq35 ^ 3
                                                          let qq39 := Real.log qq38
                                                          let qq40 := qq37 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 14000 qq39)
                                                          let qq41 := qq38 * qq4
                                                          let qq42 := Real.log qq41
                                                          let qq43 := HeckeWeil.Money.scale 14000 qq42
                                                          let qq44 : ℝ := Nat.cast u.base.t
                                                          let qq45 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq44
                                                          let qq46 := Real.log qq45
                                                          let qq47 := HeckeWeil.Money.scale 189196996008041785685636281732063125569494000 qq46
                                                          let qq48 := HeckeWeil.Money.scale 189196996008041785685636281732063125569494000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq47
                                                          let qq49 := qq43 + qq48
                                                          let qq50 := Real.log qq44
                                                          let qq51 := HeckeWeil.Money.scale 189196996008041785685636281732063125569494000 qq50
                                                          let qq52 := qq51 + (HeckeWeil.Money.scale 189196996008041785685636281732063125569494000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 42000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 24 0))) + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                          let qq53 := qq40 + qq49 + qq52
                                                          let qq54 := HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1 + (HeckeWeil.Money.scale 156000 qq6 + HeckeWeil.Money.scale 189196996008041785685636281732063125569494000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                          let qq55 := HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1 + (HeckeWeil.Money.scale 556000 qq6 + HeckeWeil.Money.scale 189196996008041785685636281732063125569494000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                          let qq56 := qq55 + qq13
                                                          have qq57 := HeckeWeil.Money.payScale 10000 40 (qq54 + qq13 + qq33 + qq53) (qq56 + qq33 + qq53) qq6 (HeckeWeil.Money.payLeft _ _ _ qq53 _ qq34)
                                                          have qq58 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 189196996008041785685636281732063125569498000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 10000 10000 qq10)
                                                          have qq59 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq58
                                                          have qq60 := HeckeWeil.Money.payLeft _ _ _ qq33 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq59)
                                                          have qq61 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq5 40)
                                                          have qq62 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq57 (HeckeWeil.Money.payLeft _ _ _ qq53 _ qq60) qq61
                                                          have qq63 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 189196996008041785685636281732063125569494000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 0 156000 qq6)
                                                          have qq64 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1) _ qq63
                                                          let qq65 := HeckeWeil.Money.scale 20000 qq10
                                                          let qq66 := HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 189196996008041785685636281732063125569498000 (Real.log 1) + qq65)
                                                          have qq67 := HeckeWeil.Money.payLeft _ _ _ qq33 _ (HeckeWeil.Money.payLeft _ _ _ qq66 _ qq64)
                                                          let qq68 := HeckeWeil.Money.scale 0 qq6
                                                          let qq69 := qq68 + HeckeWeil.Money.scale 189196996008041785685636281732063125569494000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                          let qq70 := HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1 + qq69
                                                          let qq71 := qq70 + qq66
                                                          have qq72 := HeckeWeil.Money.payScale 4000 39 (qq71 + qq33 + qq53) (qq54 + qq66 + qq33 + qq53) qq6 (HeckeWeil.Money.payLeft _ _ _ qq53 _ qq67)
                                                          have qq73 := HeckeWeil.Money.payLeft _ _ _ qq32 _ (@HeckeWeil.Money.payRight 4000 qq21 _ qq16 qq19 (@HeckeWeil.Money.payRight 4000 qq20 _ _ qq19
                                                            (@HeckeWeil.Money.payLeaf 4000 4000 qq19)))
                                                          have qq74 := HeckeWeil.Money.payLeft _ _ _ qq53 _ (HeckeWeil.Money.payRight _ _ _ qq71 _ qq73)
                                                          have qq75 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq5 39)
                                                          have qq76 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 14000 qq39)
                                                          have qq77 := HeckeWeil.Money.payLeft _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq37 _ qq76)
                                                          let qq78 := HeckeWeil.Money.scale 8000 qq19
                                                          let qq79 := qq16 + (HeckeWeil.Money.scale 14000 qq17 + qq78)
                                                          let qq80 := qq79 + qq32
                                                          let qq81 := qq71 + qq80
                                                          have qq82 := HeckeWeil.Money.payRight _ _ _ qq81 _ (HeckeWeil.Money.payLeft _ _ _ qq52 _ qq77)
                                                          let qq83 := HeckeWeil.Money.scale 0 qq39
                                                          let qq84 := HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq83
                                                          have qq85 := HeckeWeil.Money.payLeft _ _ _ qq84 _ (HeckeWeil.Money.payLeaf 42000 42000 qq36)
                                                          have qq86 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (HeckeWeil.Money.payLeft _ _ _ qq49 _ qq85)
                                                          let qq87 := qq37 + qq84
                                                          let qq88 := HeckeWeil.Money.scale 84000 qq36
                                                          let qq89 := qq88 + qq84 + qq49
                                                          let qq90 := qq89 + qq52
                                                          let qq91 := qq81 + qq90
                                                          have qq92 := HeckeWeil.Money.payScale 14000 3 (qq81 + (qq87 + qq49 + qq52)) qq91 qq36 (HeckeWeil.Money.payRight _ _ _ qq81 _ qq86)
                                                          have qq93 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq82 qq92 (@HeckeWeil.Money.weakenEq qq39 _ (@HeckeWeil.Money.DB.powLog qq35 3))
                                                          have qq94 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq72 qq74 qq75) qq93
                                                          have qq95 := HeckeWeil.Money.payLeft _ _ _ qq80 _
                                                            (@HeckeWeil.Money.payLeft 1891969960080417856856362817320631255694940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq70 qq66 _
                                                            (@HeckeWeil.Money.payLeft 1891969960080417856856362817320631255694940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq69 _
                                                            (@HeckeWeil.Money.payLeaf 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1891969960080417856856362817320631255694940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                                          let qq96 := HeckeWeil.Money.scale 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1 + qq69
                                                          let qq97 := qq96 + qq66 + qq80
                                                          let qq98 := qq97 + qq90
                                                          have qq99 := HeckeWeil.Money.payScale 189196996008041785685636281732063125569494000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq98 qq91 1
                                                            (HeckeWeil.Money.payLeft _ _ _ qq90 _ qq95)
                                                          have qq100 := HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569494000 189196996008041785685636281732063125569494000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                          have qq101 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1) _
                                                            (HeckeWeil.Money.payRight _ _ _ qq68 _ qq100)
                                                          have qq102 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payLeft _ _ _ qq66 _ qq101)
                                                          have qq103 := HeckeWeil.Money.payScale 189196996008041785685636281732063125569494000 1 qq98
                                                            (HeckeWeil.Money.scale 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1 + (qq68 + HeckeWeil.Money.scale 378393992016083571371272563464126251138988000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq66 + qq80 + qq90)
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq90 _ qq102)
                                                          have qq104 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq99 qq103 (@HeckeWeil.Money.flipEq _ _
                                                            (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                          have qq105 := HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569494000 189196996008041785685636281732063125569494000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                          have qq106 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq105
                                                          have qq107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq106)
                                                          have qq108 := HeckeWeil.Money.payRight _ _ _ qq97 _ (HeckeWeil.Money.payRight _ _ _ qq89 _ qq107)
                                                          have qq109 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq90 _ qq102) qq108 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                          have qq110 := HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569498000 189196996008041785685636281732063125569454000 (Real.log 1)
                                                          have qq111 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq110)
                                                          have qq112 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payRight _ _ _ qq96 _ qq111)
                                                          let qq113 := qq51 + (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 42000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                          let qq114 := qq113 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                          have qq115 := HeckeWeil.Money.payLeft _ _ _ (qq89 + qq114) _ qq112
                                                          have qq116 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 189196996008041785685636281732063125569454000 _) qq115 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                          have qq117 := HeckeWeil.Money.stepLL _ _ _ qq104 (HeckeWeil.Money.stepLL _ _ _ qq109 qq116)
                                                          have qq118 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq62 qq94) qq117
                                                          have qq119 := HeckeWeil.Money.payLeft _ _ _ qq49 _ (@HeckeWeil.Money.payRight 42000 _ qq84 qq88 _ (@HeckeWeil.Money.payLeft 42000 _ _ qq83 _ (@HeckeWeil.Money.payLeaf 0 42000 _)))
                                                          let qq120 := HeckeWeil.Money.scale 378393992016083571371272563464126251138952000 (Real.log 1) + qq65
                                                          let qq121 := qq96 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq120) + qq80
                                                          have qq122 := HeckeWeil.Money.payRight _ _ _ qq121 _ (HeckeWeil.Money.payLeft _ _ _ qq114 _ qq119)
                                                          have qq123 := HeckeWeil.Money.payLeaf 42000 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                          have qq124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq123
                                                          have qq125 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq124)
                                                          let qq126 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq83
                                                          let qq127 := qq88 + qq126
                                                          let qq128 := qq127 + qq49
                                                          have qq129 := HeckeWeil.Money.payRight _ _ _ qq121 _ (HeckeWeil.Money.payRight _ _ _ qq128 _ qq125)
                                                          let qq130 := qq128 + qq114
                                                          let qq131 := qq51 + (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 84000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                          let qq132 := qq128 + (qq131 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0)))))
                                                          let qq133 := qq121 + qq132
                                                          have qq134 := HeckeWeil.Money.payScale 42000 1 (qq121 + qq130) qq133 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq129
                                                          have qq135 := HeckeWeil.Money.payLeaf 42000 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                          have qq136 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq135
                                                          have qq137 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq136
                                                          have qq138 := HeckeWeil.Money.payRight _ _ _ qq128 _ (HeckeWeil.Money.payRight _ _ _ qq131 _ qq137)
                                                          have qq139 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq134 (HeckeWeil.Money.payRight _ _ _ qq121 _ qq138)
                                                          have qq140 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq122 qq139 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                          have qq141 := HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000 84000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq142 := HeckeWeil.Money.payRight _ _ _ qq96 _ (HeckeWeil.Money.payLeft _ _ _ qq120 _ qq141)
                                                          have qq143 := HeckeWeil.Money.payLeft _ _ _ qq132 _ (HeckeWeil.Money.payLeft _ _ _ qq80 _ qq142)
                                                          have qq144 := HeckeWeil.Money.payScale 42000 2 qq133
                                                            (qq96 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq120) + qq80 + qq132) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq143
                                                          have qq145 := HeckeWeil.Money.payLeaf 378393992016083571371272563464126251138952000 42000 (Real.log 1)
                                                          have qq146 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq145)
                                                          have qq147 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payRight _ _ _ qq96 _ qq146)
                                                          have qq148 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq144 (HeckeWeil.Money.payLeft _ _ _ qq132 _ qq147)
                                                          have qq149 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq121 _ qq138) qq148 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                          have qq150 := HeckeWeil.Money.payLeaf 44000 40000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                          have qq151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq150
                                                          have qq152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq151)
                                                          let qq153 := qq96 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 378393992016083571371272563464126251138994000 (Real.log 1) + qq65))
                                                          let qq154 := qq153 + qq80
                                                          have qq155 := HeckeWeil.Money.payRight _ _ _ qq154 _ (HeckeWeil.Money.payRight _ _ _ qq128 _ qq152)
                                                          let qq156 := qq128 + (qq51 + (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 44000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 24 0))) + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0)))))
                                                          have qq157 := HeckeWeil.Money.payScale 4000 10 (qq154 + qq156) (qq154 + (qq128 + (qq131 + (HeckeWeil.Money.scale 42000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq155
                                                          have qq158 := HeckeWeil.Money.payLeaf 0 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))
                                                          have qq159 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq158
                                                          have qq160 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq159
                                                          have qq161 := HeckeWeil.Money.payRight _ _ _ qq128 _ (HeckeWeil.Money.payRight _ _ _ qq131 _ qq160)
                                                          have qq162 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq157 (HeckeWeil.Money.payRight _ _ _ qq154 _ qq161)
                                                          have qq163 := HeckeWeil.Money.payRight _ _ _ qq79 _ (@HeckeWeil.Money.payRight 4000 qq31 _ qq28 _ (@HeckeWeil.Money.payLeft 4000 _ _ qq30 _ (@HeckeWeil.Money.payLeaf 4000 4000 _)))
                                                          have qq164 := HeckeWeil.Money.payLeft _ _ _ qq156 _ (HeckeWeil.Money.payRight _ _ _ qq153 _ qq163)
                                                          have qq165 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq162 qq164 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 499999999999999999999 24 10 5242879 rfl))
                                                          have qq166 := HeckeWeil.Money.stepLL _ _ _ qq140 (HeckeWeil.Money.stepLL _ _ _ qq149 qq165)
                                                          have qq167 := HeckeWeil.Money.payLeaf 42000 2000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                          have qq168 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq167
                                                          have qq169 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq168)
                                                          let qq170 := HeckeWeil.Money.scale 8000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0)) + qq30
                                                          let qq171 := qq28 + qq170
                                                          let qq172 := qq79 + qq171
                                                          let qq173 := qq153 + qq172
                                                          have qq174 := HeckeWeil.Money.payRight _ _ _ qq173 _ (HeckeWeil.Money.payRight _ _ _ qq128 _ qq169)
                                                          have qq175 := HeckeWeil.Money.payLeaf 4000 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                          have qq176 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq175
                                                          have qq177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq176
                                                          have qq178 := HeckeWeil.Money.payRight _ _ _ qq128 _ (HeckeWeil.Money.payRight _ _ _ qq113 _ qq177)
                                                          let qq179 := qq128 + (qq113 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 8000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0)))))
                                                          have qq180 := HeckeWeil.Money.payScale 2000 2 (qq173 + (qq128 + (qq113 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) (qq173 + qq179) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq173 _ qq178)
                                                          have qq181 := HeckeWeil.Money.payLeaf 378393992016083571371272563464126251138994000 2000 (Real.log 1)
                                                          have qq182 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq181)
                                                          have qq183 := HeckeWeil.Money.payLeft _ _ _ qq172 _ (HeckeWeil.Money.payRight _ _ _ qq96 _ qq182)
                                                          have qq184 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq180 (HeckeWeil.Money.payLeft _ _ _ qq179 _ qq183)
                                                          have qq185 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq174 qq184 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 24 4 2 0 rfl))
                                                          have qq186 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq175
                                                          have qq187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq186
                                                          have qq188 := HeckeWeil.Money.payRight _ _ _ qq128 _ (HeckeWeil.Money.payRight _ _ _ qq113 _ qq187)
                                                          let qq189 := qq96 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 378393992016083571371272563464126251138996000 (Real.log 1) + qq65)) + qq172
                                                          have qq190 := HeckeWeil.Money.payScale 4000 1 (qq189 + (qq128 + (qq113 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) (qq189 + (qq128 + (qq113 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 8000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq189 _ qq188)
                                                          have qq191 := HeckeWeil.Money.payLeaf 0 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))
                                                          have qq192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq191
                                                          have qq193 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq192
                                                          have qq194 := HeckeWeil.Money.payRight _ _ _ qq128 _ (HeckeWeil.Money.payRight _ _ _ qq113 _ qq193)
                                                          have qq195 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq190 (HeckeWeil.Money.payRight _ _ _ qq189 _ qq194)
                                                          have qq196 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq159
                                                          have qq197 := HeckeWeil.Money.payRight _ _ _ qq128 _ (HeckeWeil.Money.payRight _ _ _ qq113 _ qq196)
                                                          have qq198 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq195 (HeckeWeil.Money.payRight _ _ _ qq189 _ qq197) (@HeckeWeil.Money.flipEq _ _
                                                            (@HeckeWeil.Money.LogConst.splitLog 5242879 4 1 1048575 rfl))
                                                          have qq199 := HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823178000 80000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          let qq200 := HeckeWeil.Money.scale 378393992016083571371272563464126251138992000 (Real.log 1) + qq65
                                                          have qq201 := HeckeWeil.Money.payRight _ _ _ qq96 _ (HeckeWeil.Money.payLeft _ _ _ qq200 _ qq199)
                                                          let qq202 := qq128 + (qq113 + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0)))))
                                                          have qq203 := HeckeWeil.Money.payLeft _ _ _ qq202 _ (HeckeWeil.Money.payLeft _ _ _ qq172 _ qq201)
                                                          let qq204 := qq96 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823178000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq200)
                                                          let qq205 := qq204 + qq172
                                                          have qq206 := HeckeWeil.Money.payScale 4000 20 (qq205 + qq202)
                                                            (qq96 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq200) + qq172 + qq202) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq203
                                                          have qq207 := HeckeWeil.Money.payLeaf 378393992016083571371272563464126251138992000 4000 (Real.log 1)
                                                          have qq208 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823258000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq207)
                                                          have qq209 := HeckeWeil.Money.payLeft _ _ _ qq172 _ (HeckeWeil.Money.payRight _ _ _ qq96 _ qq208)
                                                          have qq210 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq206 (HeckeWeil.Money.payLeft _ _ _ qq202 _ qq209)
                                                          have qq211 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq191
                                                          have qq212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq211
                                                          have qq213 := HeckeWeil.Money.payRight _ _ _ qq128 _ (HeckeWeil.Money.payRight _ _ _ qq113 _ qq212)
                                                          have qq214 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq210 (HeckeWeil.Money.payRight _ _ _ qq205 _ qq213) (@HeckeWeil.Money.flipEq _ _
                                                            (@HeckeWeil.Money.LogConst.splitLog 1048575 1 20 0 rfl))
                                                          have qq215 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 378393992016083571371272563464126251138992000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 10000 10000 qq10)
                                                          have qq216 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823178000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq215
                                                          let qq217 := HeckeWeil.Money.scale 4000 qq17 + qq78
                                                          have qq218 := HeckeWeil.Money.payLeft _ _ _ (qq16 + qq217 + qq171) _ (HeckeWeil.Money.payRight _ _ _ qq96 _ qq216)
                                                          have qq219 := HeckeWeil.Money.payLeft _ _ _ qq171 _ (@HeckeWeil.Money.payRight 10000 qq217 _ qq16 qq17 (@HeckeWeil.Money.payLeft 10000 _ _ qq78 qq17
                                                            (@HeckeWeil.Money.payLeaf 4000 10000 qq17)))
                                                          have qq220 := HeckeWeil.Money.payLeft _ _ _ qq130 _ (HeckeWeil.Money.payRight _ _ _ qq204 _ qq219)
                                                          have qq221 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq218) qq220
                                                          have qq222 := HeckeWeil.Money.payLeft _ _ _ qq217 _ (HeckeWeil.Money.payLeaf 14000 10000 qq15)
                                                          let qq223 := HeckeWeil.Money.scale 378393992016083571371272563464126251138992000 (Real.log 1) + qq11
                                                          let qq224 := HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823178000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq223
                                                          let qq225 := qq96 + qq224
                                                          have qq226 := HeckeWeil.Money.payRight _ _ _ qq225 _ (HeckeWeil.Money.payLeft _ _ _ qq171 _ qq222)
                                                          have qq227 := HeckeWeil.Money.DB.rpPos _ qq44 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                          have qq228 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                            (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq44 qq44 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr qq44)))
                                                          have qq229 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) qq228
                                                          have qq230 := HeckeWeil.Money.Translate.yes _ _ qq229 (Param.r_eq u.base)
                                                          have qq231 := HeckeWeil.Money.stepTL _ _ _ qq227 (HeckeWeil.Money.flipEq _ _ qq230)
                                                          have qq232 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 40 qq231) (scale_pos q)
                                                          have qq233 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq232)
                                                          have qq234 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq221 (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq226) qq233
                                                          have qq235 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq185 qq198) (HeckeWeil.Money.stepLL _ _ _ qq214 qq234)
                                                          have qq236 := HeckeWeil.Money.stepLL _ _ _ qq118 (HeckeWeil.Money.stepLL _ _ _ qq166 qq235)
                                                          let qq237 := HeckeWeil.Money.scale 0 qq17
                                                          have qq238 := HeckeWeil.Money.payRight _ _ _ qq237 _ (HeckeWeil.Money.payLeaf 4000 4000 qq19)
                                                          let qq239 := HeckeWeil.Money.scale 24000 qq15
                                                          have qq240 := HeckeWeil.Money.payLeft _ _ _ qq171 _ (HeckeWeil.Money.payRight _ _ _ qq239 _ qq238)
                                                          have qq241 := HeckeWeil.Money.payLeft _ _ _ qq130 _ (HeckeWeil.Money.payRight _ _ _ qq225 _ qq240)
                                                          have qq242 := HeckeWeil.Money.payLeft _ _ _ qq171 _ (@HeckeWeil.Money.payRight 4000 _ qq217 qq239 qq17 (@HeckeWeil.Money.payLeft 4000 qq237 _ qq78 qq17
                                                            (@HeckeWeil.Money.payLeaf 0 4000 qq17)))
                                                          have qq243 := HeckeWeil.Money.payLeft _ _ _ qq130 _ (HeckeWeil.Money.payRight _ _ _ qq225 _ qq242)
                                                          have qq244 := HeckeWeil.Money.payLeft _ _ _ qq27 _ (HeckeWeil.Money.payLeaf 4000 4000 qq23)
                                                          let qq245 := qq239 + (qq237 + qq20)
                                                          have qq246 := HeckeWeil.Money.payRight _ _ _ qq245 _ (HeckeWeil.Money.payLeft _ _ _ qq170 _ qq244)
                                                          have qq247 := HeckeWeil.Money.payLeft _ _ _ qq130 _ (HeckeWeil.Money.payRight _ _ _ qq225 _ qq246)
                                                          have qq248 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq5 19) qq231
                                                          have qq249 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq248 (scale_pos q))
                                                          have qq250 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq241 qq243) qq247 (HeckeWeil.Money.flipEq _ _ qq249)
                                                          have qq251 := HeckeWeil.Money.payLeaf 4000 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0))
                                                          have qq252 := HeckeWeil.Money.payRight _ _ _ qq28 _ (HeckeWeil.Money.payLeft _ _ _ qq30 _ qq251)
                                                          have qq253 := HeckeWeil.Money.payRight _ _ _ qq225 _ (HeckeWeil.Money.payRight _ _ _ qq245 _ qq252)
                                                          have qq254 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq253) qq247
                                                          have qq255 := HeckeWeil.Money.payRight _ _ _ qq245 _ (@HeckeWeil.Money.payLeft 4000 qq28 _ qq31 qq26 (@HeckeWeil.Money.payRight 4000 qq27 _ qq24 qq26
                                                            (@HeckeWeil.Money.payLeaf 4000 4000 qq26)))
                                                          have qq256 := HeckeWeil.Money.payLeft _ _ _ qq130 _ (HeckeWeil.Money.payRight _ _ _ qq225 _ qq255)
                                                          have qq257 := HeckeWeil.Money.DB.scaleSame 499999999999999999999 0 qq22
                                                          have qq258 := HeckeWeil.Money.DB.Same.pos qq257 (HeckeWeil.Money.DB.mulPP _ _ qq248 (scale_pos q))
                                                          have qq259 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq258)
                                                          have qq260 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq254 qq256 qq259
                                                          have qq261 := HeckeWeil.Money.payRight _ _ _ qq127 _ (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ qq48 qq43 _
                                                            (@HeckeWeil.Money.payLeft 189196996008041785685636281732063125569494000 _ _ qq47 _ (@HeckeWeil.Money.payLeaf 0 189196996008041785685636281732063125569494000 _)))
                                                          let qq262 := HeckeWeil.Money.scale 0 qq50 + (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 42000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 24 0))) + (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                          let qq263 := qq24 + HeckeWeil.Money.scale 8000 qq26
                                                          let qq264 := qq263 + qq31
                                                          let qq265 := qq225 + (qq245 + qq264)
                                                          have qq266 := HeckeWeil.Money.payRight _ _ _ qq265 _ (HeckeWeil.Money.payLeft _ _ _ qq262 _ qq261)
                                                          have qq267 := HeckeWeil.Money.payLeaf 0 189196996008041785685636281732063125569494000 qq50
                                                          have qq268 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 42000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq267
                                                          have qq269 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ qq268
                                                          have qq270 := HeckeWeil.Money.payRight _ _ _ qq265 _ (HeckeWeil.Money.payRight _ _ _ qq128 _ qq269)
                                                          have qq271 := HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569494000 189196996008041785685636281732063125569494000 qq46
                                                          have qq272 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq271
                                                          have qq273 := HeckeWeil.Money.payRight _ _ _ qq127 _ (HeckeWeil.Money.payRight _ _ _ qq43 _ qq272)
                                                          have qq274 := HeckeWeil.Money.payRight _ _ _ qq265 _ (HeckeWeil.Money.payLeft _ _ _ qq262 _ qq273)
                                                          have qq283 := fun (qq275 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq276 : HeckeWeil.Money.scale 10000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq278 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                            (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                            (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq275 :); have qq279 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                            (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                            (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq276 :); have qq282 := (fun (qq277 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                            have qq280 := (HeckeWeil.Money.stepTL _ _ _ qq279 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                                                            (@HeckeWeil.Money.payZero 10000 _) qq277) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq278 qq280) :) :); (HeckeWeil.Money.refuteLe _ _ qq282 :)
                                                          have qq284 := HeckeWeil.Money.protectCut _ qq283 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                          have qq285 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                          have qq286 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                            (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                            (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                          have qq287 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq286
                                                          have qq288 := HeckeWeil.Money.NormLemma.tr _ _ _ qq287 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                          have qq289 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq288
                                                          have qq290 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq289) (HeckeWeil.Money.NormLemma.rr qq44)
                                                          have qq291 := HeckeWeil.Money.Translate.yes _ _ qq290 (Param.t_big u.base)
                                                          have qq292 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq291
                                                          have qq293 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq284 qq292)
                                                          have qq294 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq266 qq270) qq274 (HeckeWeil.Money.flipEq _ _ qq293)
                                                          have qq295 := HeckeWeil.Money.stepLL _ _ _ qq250 (HeckeWeil.Money.stepLL _ _ _ qq260 qq294)
                                                          have qq296 := HeckeWeil.Money.payLeft _ _ _ qq126 _ (HeckeWeil.Money.payLeaf 42000 42000 qq36)
                                                          let qq297 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 378393992016083571371272563464126251138988000 qq46
                                                          let qq298 := qq43 + qq297
                                                          have qq299 := HeckeWeil.Money.payLeft 42000 (qq37 + qq126) qq127 qq298 qq36 qq296
                                                          have qq300 := HeckeWeil.Money.payRight _ _ _ qq265 _ (HeckeWeil.Money.payLeft _ _ _ qq262 _ qq299)
                                                          have qq301 := HeckeWeil.Money.payLeaf 0 42000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                          have qq302 := HeckeWeil.Money.payRight _ _ _ qq37 _ (HeckeWeil.Money.payLeft _ _ _ qq83 _ qq301)
                                                          have qq303 := HeckeWeil.Money.payLeft _ _ _ qq262 _ (HeckeWeil.Money.payLeft _ _ _ qq298 _ qq302)
                                                          have qq304 := HeckeWeil.Money.payRight _ _ _ qq245 _ (@HeckeWeil.Money.payRight 42000 qq31 _ qq263 qq29 (@HeckeWeil.Money.payRight 42000 qq30 _ _ qq29
                                                            (@HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569536000 42000 qq29)))
                                                          have qq305 := HeckeWeil.Money.payLeft _ _ _ (qq87 + qq298 + qq262) _ (HeckeWeil.Money.payRight _ _ _ qq225 _ qq304)
                                                          have qq306 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq265 _ qq303) qq305
                                                          let qq308 := HeckeWeil.Money.scale 1 qq35
                                                          let qq309 := HeckeWeil.Money.scale 100 qq6
                                                          let qq311 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq44)
                                                          let qq315 := HeckeWeil.Money.scale 100 qq311
                                                          let qq316 := HeckeWeil.Money.scale 100 qq45 + qq315
                                                          let qq317 := qq68 + qq308 + qq316
                                                          let qq318 := qq309 + qq308 + qq316
                                                          have qq319 := HeckeWeil.Money.payScale 1 100 qq317 qq318 qq6 (@HeckeWeil.Money.payLeft 100 _ _ _ qq6 (@HeckeWeil.Money.payLeft 100 qq68 qq309 qq308 qq6
                                                            (@HeckeWeil.Money.payLeaf 0 100 qq6)))
                                                          let qq320 := qq68 + HeckeWeil.Money.scale 2 qq35
                                                          have qq321 := HeckeWeil.Money.payScale 1 1 qq317 (qq320 + qq316) qq35 (@HeckeWeil.Money.payLeft 1 _ _ qq316 qq35 (@HeckeWeil.Money.payRight 1 qq308 _ qq68 qq35
                                                            (@HeckeWeil.Money.payLeaf 1 1 qq35)))
                                                          have qq323 := HeckeWeil.Money.payLeft _ _ _ qq315 _ (HeckeWeil.Money.payLeaf 0 100 qq45)
                                                          let qq324 := HeckeWeil.Money.scale 0 qq45
                                                          have qq325 := HeckeWeil.Money.payRight _ _ _ qq324 _ (HeckeWeil.Money.payLeaf 100 100 qq311)
                                                          have qq328 := HeckeWeil.Money.payRight _ _ _ qq309 _ (HeckeWeil.Money.payLeaf 1 1 qq35)
                                                          have qq333 := fun (qq307 : qq308 = qq309) (qq310 : qq311 = qq45) (qq312 : qq311 ≤ qq6) (qq313 : 0 < qq45) => have qq322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq319 qq321
                                                            (HeckeWeil.Money.flipEq _ _ qq307) :); have qq326 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq320 _ qq323)
                                                            (HeckeWeil.Money.payRight _ _ _ qq320 _ qq325) (HeckeWeil.Money.flipEq _ _ qq310) :); have qq327 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (HeckeWeil.Money.payRight _ _ _ qq320 _ qq325) (@HeckeWeil.Money.payLeft 100 qq320 _ _ qq6 (@HeckeWeil.Money.payLeft 100 qq68 qq309 _ qq6
                                                            (@HeckeWeil.Money.payLeaf 0 100 qq6))) qq312 :); have qq332 := (fun (qq314 : qq35 ≤ 0) => have qq329 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (HeckeWeil.Money.payLeft _ _ _ qq316 _ qq328) (HeckeWeil.Money.payZero 1 qq318) qq314 :); have qq330 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ qq45
                                                            (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ qq316 _ qq45 qq323) qq313) qq329 :); have qq331 := (HeckeWeil.Money.stepLT _ _ _
                                                            (HeckeWeil.Money.stepLL _ _ _ qq322 qq326) (HeckeWeil.Money.stepLT _ _ _ qq327 qq330) :); (HeckeWeil.Money.crash _ qq331 :) :); (HeckeWeil.Money.refuteLe _ _ qq332 :)
                                                          have qq334 := HeckeWeil.Money.NormLemma.ticomm qq44 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq335 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                          have qq336 := HeckeWeil.Money.DB.logPosLe _ _ qq227 (HeckeWeil.Money.flipEq _ _ qq230)
                                                          have qq337 := HeckeWeil.Money.protectCut _ qq333 (HeckeWeil.Money.DB.mulScale 99 0 qq6) (HeckeWeil.Money.DB.rpLog _ _ _ qq334 qq335) qq336 (HeckeWeil.Money.DB.mulPP _ _ qq284 qq292)
                                                          have qq338 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq337)
                                                          have qq339 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq300 qq306 qq338
                                                          have qq340 := HeckeWeil.Money.payLeft _ _ _ qq262 _ (@HeckeWeil.Money.payRight 14000 _ qq298 qq87 qq42 (@HeckeWeil.Money.payLeft 14000 _ qq43 qq297 qq42
                                                            (@HeckeWeil.Money.payLeaf 0 14000 qq42)))
                                                          let qq341 := qq263 + (HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0)) + HeckeWeil.Money.scale 189196996008041785685636281732063125569578000 qq29)
                                                          let qq342 := qq225 + (qq245 + qq341)
                                                          have qq343 := HeckeWeil.Money.payLeft _ _ _ qq341 _ (@HeckeWeil.Money.payRight 14000 _ qq21 qq239 qq17 (@HeckeWeil.Money.payLeft 14000 qq237 _ qq20 qq17
                                                            (@HeckeWeil.Money.payLeaf 0 14000 qq17)))
                                                          let qq344 := HeckeWeil.Money.scale 0 qq42
                                                          let qq345 := qq344 + qq297
                                                          let qq346 := qq40 + qq345
                                                          let qq347 := qq346 + qq262
                                                          have qq348 := HeckeWeil.Money.payLeft _ _ _ qq347 _ (HeckeWeil.Money.payRight _ _ _ qq225 _ qq343)
                                                          have qq349 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 14000 _ _ qq342 qq39 (@HeckeWeil.Money.payLeft 14000 _ _ qq262 qq39
                                                            (@HeckeWeil.Money.payLeft 14000 qq87 qq40 _ qq39 (HeckeWeil.Money.payRight _ _ _ qq37 _ qq76)))) qq348
                                                          have qq350 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq35 1) qq337
                                                          have qq351 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq350 (scale_pos q))
                                                          have qq352 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq342 _ qq340) qq349 (HeckeWeil.Money.weakenEq _ _ qq351)
                                                          let qq353 := qq239 + qq21
                                                          let qq354 := qq353 + qq341
                                                          have qq355 := HeckeWeil.Money.payLeft _ _ _ qq354 _
                                                            (@HeckeWeil.Money.payLeft 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140016611472870560219980059073820599596524229988 _ qq96 qq224 _
                                                            (@HeckeWeil.Money.payLeft 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140016611472870560219980059073820599596524229988 _ _ qq69 _
                                                            (@HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569536000 13113243793317376165871450686849295233221629139999999999999999999999999999999999999999999999999999883140016611472870560219980059073820599596524229988 _)))
                                                          let qq356 := HeckeWeil.Money.scale 189196996008041785685636281732063125569536000 1 + qq69
                                                          let qq357 := qq356 + qq224 + qq354 + qq347
                                                          have qq358 := HeckeWeil.Money.payScale 1891969960080417856856362817320631255694939999999999999999999999999999999999999999999999999999999983139520503747348226838837117165462501745278348 6931 qq357
                                                            (qq225 + qq354 + qq347) 1 (HeckeWeil.Money.payLeft _ _ _ qq347 _ qq355)
                                                          have qq359 := HeckeWeil.Money.payLeft _ _ _ qq354 _
                                                            (@HeckeWeil.Money.payRight 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831395205037473482268388371171654625017452783480000 qq224 _ qq356 _
                                                            (@HeckeWeil.Money.payLeft 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831395205037473482268388371171654625017452783480000 _ _ qq223 _
                                                            (@HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823178000 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831395205037473482268388371171654625017452783480000 _)))
                                                          let qq360 := qq356 + (HeckeWeil.Money.scale 37839399201608357137127256346412625113898799999999999999999999999999999999999999999999999999999999662815005684428009968915875059934418241229606658000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq223) + qq354 + qq347
                                                          have qq361 := HeckeWeil.Money.payScale 1891969960080417856856362817320631255694939999999999999999999999999999999999999999999999999999999983139520503747348226838837117165462501745278348 10000 qq357 qq360
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq347 _ qq359)
                                                          have qq362 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq358 qq361 HeckeWeil.Money.LogConst.lower
                                                          have qq363 := HeckeWeil.Money.stepLT _ _ _ qq339 (HeckeWeil.Money.stepLT _ _ _ qq352 qq362)
                                                          have qq364 := HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831395205037473482268388371171654625017452783568000 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823090000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq365 := HeckeWeil.Money.payRight _ _ _ qq356 _ (HeckeWeil.Money.payLeft _ _ _ qq223 _ qq364)
                                                          have qq366 := HeckeWeil.Money.payLeft _ _ _ qq347 _ (HeckeWeil.Money.payLeft _ _ _ qq354 _ qq365)
                                                          let qq367 := HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831395205037473482268388371171654625017452783568000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq223
                                                          let qq368 := qq356 + qq367 + qq354 + qq347
                                                          have qq369 := HeckeWeil.Money.payScale 1891969960080417856856362817320631255694939999999999999999999999999999999999999999999999999999999983141980064695452770052750388827979322377682309 10000 qq368 qq360
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq366
                                                          have qq370 := HeckeWeil.Money.payLeft _ _ _ qq354 _
                                                            (@HeckeWeil.Money.payLeft 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 qq356 _ qq367 _
                                                            (@HeckeWeil.Money.payLeft 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 _ _ qq69 _
                                                            (@HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569536000 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 _)))
                                                          let qq371 := HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140395005464886643791351331637284725847663301988 1 + qq69
                                                          let qq372 := qq371 + qq367
                                                          let qq373 := qq372 + qq354
                                                          have qq374 := HeckeWeil.Money.payScale 1891969960080417856856362817320631255694939999999999999999999999999999999999999999999999999999999983141980064695452770052750388827979322377682309 6932 qq368
                                                            (qq373 + qq347) 1 (HeckeWeil.Money.payLeft _ _ _ qq347 _ qq370)
                                                          have qq375 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq369 qq374 HeckeWeil.Money.LogConst.upper
                                                          have qq376 := HeckeWeil.Money.payRight _ _ _ qq373 _ (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ qq262 qq346 _
                                                            (@HeckeWeil.Money.payLeft 189196996008041785685636281732063125569494000 _ _ _ _ (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ _ _ _ qq106)))
                                                          have qq377 := HeckeWeil.Money.payRight _ _ _ qq373 _ (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ qq52 qq346 qq50
                                                            (@HeckeWeil.Money.payLeft 189196996008041785685636281732063125569494000 _ _ _ qq50 (@HeckeWeil.Money.payLeft 189196996008041785685636281732063125569494000 _ qq51 _ qq50 qq267)))
                                                          have qq378 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq376 qq377 (@HeckeWeil.Money.DB.logPosLe _ qq44 (@Real.exp_pos _) qq291)
                                                          have qq379 := HeckeWeil.Money.payRight _ _ _ qq373 _ (@HeckeWeil.Money.payLeft 189196996008041785685636281732063125569494000 _ qq346 qq52 qq46
                                                            (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ qq345 qq40 qq46
                                                            (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ qq297 qq344 qq46 qq272)))
                                                          have qq380 := HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569578000 189196996008041785685636281732063125569494000 qq29
                                                          have qq381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0))) _ qq380
                                                          have qq382 := HeckeWeil.Money.payRight _ _ _ qq353 _ (HeckeWeil.Money.payRight _ _ _ qq263 _ qq381)
                                                          let qq383 := qq40 + (qq344 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq47)) + qq52
                                                          have qq384 := HeckeWeil.Money.payLeft _ _ _ qq383 _ (HeckeWeil.Money.payRight _ _ _ qq372 _ qq382)
                                                          have qq388 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq311) _ (HeckeWeil.Money.payLeaf 0 1 qq45)
                                                          have qq389 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq6) _ qq388
                                                          have qq390 := HeckeWeil.Money.payRight _ _ _ qq324 _ (HeckeWeil.Money.payLeaf 1 1 qq311)
                                                          have qq391 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq6) _ qq390
                                                          have qq396 := fun (qq385 : qq311 = qq45) (qq386 : qq311 ≤ qq6) => have qq392 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq389 qq391 (HeckeWeil.Money.flipEq _ _ qq385) :);
                                                            have qq395 := (fun (qq387 : qq6 < qq45) => have qq393 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq311 qq6 qq391 (@HeckeWeil.Money.payLeft 1 _ _ _ qq6
                                                            (@HeckeWeil.Money.payLeaf 1 1 qq6)) qq386) (@HeckeWeil.Money.payLt 0 _ _ _ qq6 qq45 (@HeckeWeil.Money.payLeft 1 _ _ _ qq6 (@HeckeWeil.Money.payLeaf 1 1 qq6)) qq389 qq387) :);
                                                            (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq392 qq393) :) :); (HeckeWeil.Money.refuteLt _ _ qq395 :)
                                                          have qq397 := HeckeWeil.Money.protectCut _ qq396 (HeckeWeil.Money.DB.rpLog _ _ _ qq334 qq335) qq336
                                                          have qq398 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq45) _ _ _ (HeckeWeil.Money.Bridge.right qq6) (HeckeWeil.Money.DB.mulPP _ _ qq284 qq292) qq397
                                                          have qq399 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq379 qq384 qq398
                                                          have qq400 := HeckeWeil.Money.stepTL _ _ _ qq375 (HeckeWeil.Money.stepLL _ _ _ qq378 qq399)
                                                          have qq401 := HeckeWeil.Money.payRight _ _ _ qq353 _ (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569536000 qq31 _ qq263 qq29
                                                            (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569536000 qq30 _ _ qq29
                                                            (@HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569536000 189196996008041785685636281732063125569536000 qq29)))
                                                          let qq402 := HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419422252962511616956132615716329097525684176000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq223
                                                          let qq403 := qq70 + qq402
                                                          have qq404 := HeckeWeil.Money.payLeft _ _ _ qq383 _ (HeckeWeil.Money.payRight _ _ _ qq403 _ qq401)
                                                          have qq405 := HeckeWeil.Money.payLeaf 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 189196996008041785685636281732063125569536000 1
                                                          have qq406 := HeckeWeil.Money.payLeft _ _ _ qq402 _ (HeckeWeil.Money.payLeft _ _ _ qq69 _ qq405)
                                                          let qq407 := qq353 + (qq263 + (HeckeWeil.Money.scale 4000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0)) + HeckeWeil.Money.scale 378393992016083571371272563464126251139072000 qq29))
                                                          have qq408 := HeckeWeil.Money.payLeft _ _ _ qq383 _ (HeckeWeil.Money.payLeft _ _ _ qq407 _ qq406)
                                                          have qq409 := HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831395205037473482268388371171654625017452783568000 24217215489029348567761444061704080072900608000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq410 := HeckeWeil.Money.payRight _ _ _ qq371 _ (HeckeWeil.Money.payLeft _ _ _ qq223 _ qq409)
                                                          have qq411 := HeckeWeil.Money.payLeft _ _ _ qq383 _ (HeckeWeil.Money.payLeft _ _ _ qq407 _ qq410)
                                                          let qq412 := qq372 + qq407 + qq383
                                                          have qq413 := HeckeWeil.Money.payScale 189196996008041785685636281732063125569536000 128 qq412 (qq371 + qq402 + qq407 + qq383) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq411
                                                          have qq414 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq404 qq408) (HeckeWeil.Money.payNeg _ _ _ _ qq413)
                                                          let qq415 := qq353 + qq264
                                                          let qq416 := qq29 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq417 := HeckeWeil.Money.payScale 556000 340282366920938463463374607431768211456 (qq403 + qq415 + qq383) qq412 qq416 qq414
                                                          have qq418 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 189196996008041785685636281732063125569494000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 0 556000 qq6)
                                                          have qq419 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 13115135763277456583728307049666615864477324079999999999999999999999999999999999999999999999999999883140205808468878602005665695355552662722093765988 1) _ qq418
                                                          have qq420 := HeckeWeil.Money.payLeft _ _ _ qq415 _ (HeckeWeil.Money.payLeft _ _ _ qq402 _ qq419)
                                                          have qq425 := fun (qq421 : 0 < qq35) => have qq424 := (fun (qq422 : qq6 ≤ 0) => have qq423 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 qq6) qq422 :);
                                                            (HeckeWeil.Money.absurdLe _ _ qq423 qq421 :) :); (HeckeWeil.Money.refuteLe _ _ qq424 :)
                                                          have qq426 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right qq6) 128 (HeckeWeil.Money.protectCut _ qq425 qq337)
                                                          have qq427 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq417 (HeckeWeil.Money.payLeft _ _ _ qq383 _ qq420) qq426
                                                          have qq428 := HeckeWeil.Money.payLeaf 189196996008041785685636281732063125569498000 189196996008041785685636281732063125569494000 (Real.log 1)
                                                          have qq429 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419422252962511616956132615716329097525684176000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq11 _ qq428)
                                                          have qq430 := HeckeWeil.Money.payLeft _ _ _ qq415 _ (HeckeWeil.Money.payRight _ _ _ qq55 _ qq429)
                                                          have qq431 := HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419422252962511616956132615716329097525684176000 378393992016083571371272563464126251138988000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq432 := HeckeWeil.Money.payRight _ _ _ qq55 _ (HeckeWeil.Money.payLeft _ _ _ qq12 _ qq431)
                                                          have qq433 := HeckeWeil.Money.payLeft _ _ _ qq383 _ (HeckeWeil.Money.payLeft _ _ _ qq415 _ qq432)
                                                          let qq434 := qq55 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823164000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq12)
                                                          let qq435 := qq434 + qq415
                                                          have qq436 := HeckeWeil.Money.payScale 189196996008041785685636281732063125569494000 2
                                                            (qq55 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419422252962511616956132615716329097525684176000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq12) + qq415 + qq383) (qq435 + qq383) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq433
                                                          have qq437 := HeckeWeil.Money.payRight _ _ _ qq40 _ (@HeckeWeil.Money.payRight 189196996008041785685636281732063125569494000 _ qq48 qq344 _
                                                            (@HeckeWeil.Money.payLeft 189196996008041785685636281732063125569494000 _ _ qq47 _ (@HeckeWeil.Money.payLeaf 0 189196996008041785685636281732063125569494000 _)))
                                                          have qq438 := HeckeWeil.Money.payRight _ _ _ qq435 _ (HeckeWeil.Money.payLeft _ _ _ qq52 _ qq437)
                                                          have qq439 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq445 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                          have qq449 := fun (qq440 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq441 : HeckeWeil.Money.scale 10000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq443 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                                            (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                            (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq440 :); have qq444 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                            (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
                                                            (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq441 :); have qq448 := (fun (qq442 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                            have qq446 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                            (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq445 qq442 :); have qq447 := (HeckeWeil.Money.stepTT _ _ _ qq443 (HeckeWeil.Money.stepTT _ _ _ qq444 qq446) :);
                                                            (HeckeWeil.Money.crash _ qq447 :) :); (HeckeWeil.Money.refuteLt _ _ qq448 :)
                                                          have qq450 := HeckeWeil.Money.protectCut _ qq449 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                          have qq451 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                            (HeckeWeil.Money.Bridge.dyadic _ _ _ qq439 2) HeckeWeil.Money.DB.onePos qq450
                                                          have qq452 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq383 _ qq430) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq436 qq438) qq451
                                                          have qq453 := HeckeWeil.Money.payRight _ _ _ qq434 _ (@HeckeWeil.Money.payLeft 14000 _ qq353 qq264 qq15 (@HeckeWeil.Money.payLeft 14000 _ qq239 qq21 qq15
                                                            (@HeckeWeil.Money.payLeaf 10000 14000 qq15)))
                                                          let qq454 := qq40 + (qq344 + qq48) + qq52
                                                          have qq455 := HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823164000 14000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq456 := HeckeWeil.Money.payRight _ _ _ qq55 _ (HeckeWeil.Money.payLeft _ _ _ qq12 _ qq455)
                                                          let qq457 := HeckeWeil.Money.scale 10000 qq15 + qq21
                                                          let qq458 := qq457 + qq264
                                                          have qq459 := HeckeWeil.Money.payLeft _ _ _ qq454 _ (HeckeWeil.Money.payLeft _ _ _ qq458 _ qq456)
                                                          let qq460 := qq55 + (HeckeWeil.Money.scale 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823178000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq12)
                                                          let qq461 := qq460 + qq458
                                                          have qq462 := HeckeWeil.Money.payScale 14000 1 (qq434 + qq458 + qq454) (qq461 + qq454) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq459
                                                          have qq463 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (@HeckeWeil.Money.payRight 14000 _ qq49 qq40 qq42 (@HeckeWeil.Money.payLeft 14000 qq344 qq43 qq48 qq42
                                                            (@HeckeWeil.Money.payLeaf 0 14000 qq42)))
                                                          have qq464 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq462 (HeckeWeil.Money.payRight _ _ _ qq461 _ qq463)
                                                          let qq466 := qq25 + qq41
                                                          let qq469 := HeckeWeil.Money.scale 2 qq25
                                                          let qq471 := HeckeWeil.Money.scale 2 qq41
                                                          let qq472 := HeckeWeil.Money.scale 0 qq466
                                                          let qq473 := qq472 + HeckeWeil.Money.scale 2 qq14
                                                          have qq474 := HeckeWeil.Money.payLeft _ _ _ qq473 _ (@HeckeWeil.Money.payLeft 2 qq469 _ qq471 qq25 (@HeckeWeil.Money.payLeaf 2 2 qq25))
                                                          let qq475 := HeckeWeil.Money.scale 4 qq25
                                                          have qq476 := HeckeWeil.Money.payRight _ _ _ qq475 _ (HeckeWeil.Money.payLeaf 2 2 qq41)
                                                          have qq477 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq474 (HeckeWeil.Money.payLeft _ _ _ qq473 _ qq476)
                                                          have qq479 := HeckeWeil.Money.payRight _ _ _ qq472 _ (HeckeWeil.Money.payLeaf 0 2 qq14)
                                                          let qq480 := HeckeWeil.Money.scale 4 qq41
                                                          let qq481 := qq475 + qq480
                                                          let qq482 := HeckeWeil.Money.scale 0 qq14
                                                          have qq483 := HeckeWeil.Money.payLeft _ _ _ qq482 _ (HeckeWeil.Money.payLeaf 0 2 qq466)
                                                          let qq485 := qq469 + qq480
                                                          let qq486 := HeckeWeil.Money.scale 2 qq466
                                                          let qq487 := qq486 + qq482
                                                          have qq488 := HeckeWeil.Money.payScale 1 2 (qq485 + qq487) (qq481 + qq487) qq25 (@HeckeWeil.Money.payLeft 2 _ qq481 _ qq25 (@HeckeWeil.Money.payLeft 2 qq469 qq475 qq480 qq25
                                                            (@HeckeWeil.Money.payLeaf 2 2 qq25)))
                                                          have qq493 := fun (qq465 : qq466 = qq466) (qq467 : qq14 < qq466) (qq468 : qq469 < qq14) => have qq478 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ qq466
                                                            (@HeckeWeil.Money.payLeft 2 _ _ _ qq466 (@HeckeWeil.Money.payLeaf 0 2 qq466))) qq477 (HeckeWeil.Money.weakenEq _ _ qq465) :); have qq484 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                            (HeckeWeil.Money.payRight _ _ _ qq481 _ qq479) (HeckeWeil.Money.payRight _ _ _ qq481 _ qq483) qq467 :); have qq489 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq488
                                                            (@HeckeWeil.Money.payRight 1 qq487 _ qq485 qq14 (@HeckeWeil.Money.payRight 1 qq482 _ qq486 qq14 (@HeckeWeil.Money.payLeaf 0 1 qq14))) qq468 :); have qq492 := (fun
                                                            (qq470 : qq471 < qq14) => have qq490 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq41 (@HeckeWeil.Money.payLeft 2 _ qq485 _ qq41
                                                            (@HeckeWeil.Money.payRight 2 qq471 qq480 qq469 qq41 (HeckeWeil.Money.payLeaf 2 2 qq41)))) (@HeckeWeil.Money.payRight 1 _ _ _ qq14 (@HeckeWeil.Money.payRight 1 _ _ qq486 qq14
                                                            (@HeckeWeil.Money.payLeaf 1 1 qq14))) qq470 :); have qq491 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq478 qq484)
                                                            (HeckeWeil.Money.stepTT _ _ _ qq489 qq490) :); (HeckeWeil.Money.crash _ qq491 :) :); (HeckeWeil.Money.refuteLt _ _ qq492 :)
                                                          have qq494 := HeckeWeil.Money.Translate.rsub (2 * C0) (-3 * C0)
                                                          have qq495 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                          have qq496 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                          have qq497 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                          have qq498 := HeckeWeil.Money.NormLemma.tr _ _ _ qq495 (HeckeWeil.Money.NormLemma.tr _ _ _ qq496 qq497)
                                                          have qq499 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq498
                                                          have qq500 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq499
                                                          have qq501 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                          have qq502 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq500 qq501)
                                                          have qq503 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq502
                                                          have qq504 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
                                                          have qq505 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                          have qq506 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq505 qq502
                                                          have qq507 := HeckeWeil.Money.NormLemma.tr _ _ _ qq506 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tineg _ _) (@HeckeWeil.Money.NormLemma.co _ _ _
                                                            (@HeckeWeil.Money.NormLemma.qp_mul 2 0 99999999999999999999 0 299999999999999999999 0 rfl)))
                                                          have qq508 := HeckeWeil.Money.NormLemma.nene (HeckeWeil.Money.NormLemma.qp 299999999999999999999 0)
                                                          have qq509 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ qq507) qq508
                                                          have qq510 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq503 qq504) qq509
                                                          have qq511 := HeckeWeil.Money.NormLemma.qp_add 199999999999999999999 0 299999999999999999999 0 499999999999999999999 0 rfl
                                                          have qq512 := HeckeWeil.Money.NormLemma.tr _ (2 * OfScientific.ofScientific 1 false 20 + -(-3 * OfScientific.ofScientific 1 false 20)) _ qq494
                                                            (HeckeWeil.Money.NormLemma.tr _ _ _ qq510 qq511)
                                                          have qq513 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq5 (Nat.cast (OfNat.ofNat (nat_lit 39)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 39)
                                                            (@HeckeWeil.Money.NormLemma.tr _ _ qq18 (@HeckeWeil.Money.NormLemma.co₂ _ qq5 qq5 _ _ (HeckeWeil.Money.NormLemma.rr qq5) (@HeckeWeil.Money.NormLemma.qp_nat 38))
                                                            (@HeckeWeil.Money.NormLemma.rpnat qq5 38))
                                                          have qq514 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq513
                                                          have qq515 := HeckeWeil.Money.NormLemma.tr _ _ _ qq514 (HeckeWeil.Money.NormLemma.ticomm qq4 qq18)
                                                          have qq516 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq512 qq515
                                                          have qq517 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq35 (@HeckeWeil.Money.NormLemma.co₂ _ qq6 qq6 _ _
                                                            (@HeckeWeil.Money.NormLemma.rr qq6) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq6 _)) (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                          have qq518 := HeckeWeil.Money.NormLemma.tr _ _ _ qq517 (HeckeWeil.Money.NormLemma.rpnat qq35 2)
                                                          have qq519 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq6 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3)))) _ (HeckeWeil.Money.Translate.rpowN
                                                            (ParamV.L u) 3) qq518
                                                          have qq520 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq519
                                                          have qq521 := HeckeWeil.Money.NormLemma.tr _ _ _ qq520 (HeckeWeil.Money.NormLemma.ticomm qq4 qq38)
                                                          have qq522 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq516 qq521
                                                          have qq523 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq5 (Nat.cast (OfNat.ofNat (nat_lit 40)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 40)
                                                            (@HeckeWeil.Money.NormLemma.tr _ _ qq9 (@HeckeWeil.Money.NormLemma.co₂ _ qq5 qq5 _ _ (HeckeWeil.Money.NormLemma.rr qq5) (@HeckeWeil.Money.NormLemma.qp_nat 39))
                                                            (@HeckeWeil.Money.NormLemma.rpnat qq5 39))
                                                          have qq524 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq523
                                                          have qq525 := HeckeWeil.Money.NormLemma.tr _ _ _ qq524 (HeckeWeil.Money.NormLemma.ticomm qq4 qq9)
                                                          have qq526 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq522 qq525
                                                          let qq529 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq26
                                                          have qq534 := fun (qq528 : qq529 < qq15) (qq530 : 0 < qq14) => have qq533 := (fun (qq531 : qq14 ≤ qq469) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq14 qq15
                                                            (HeckeWeil.Money.Bridge.right qq14) _ qq469 qq529 (@HeckeWeil.Money.Bridge.dyadic _ qq25 qq26 (@HeckeWeil.Money.Bridge.right qq25) 1) qq530 qq531) qq528 :);
                                                            (HeckeWeil.Money.refuteLe _ _ qq533 :)
                                                          have qq556 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1) _
                                                            (HeckeWeil.Money.payLeaf 0 1638400000 qq6)
                                                          have qq557 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) _ qq556
                                                          let qq558 := HeckeWeil.Money.scale 40960000 qq10
                                                          let qq559 := HeckeWeil.Money.scale 40960000 qq15
                                                          let qq560 := HeckeWeil.Money.scale 40960000 qq17
                                                          let qq561 := HeckeWeil.Money.scale 40960000 qq19
                                                          let qq562 := HeckeWeil.Money.scale 40960000 qq23
                                                          let qq563 := qq560 + (qq561 + qq562)
                                                          let qq564 := qq558 + qq559 + qq563
                                                          let qq565 := HeckeWeil.Money.scale 40960000 qq26
                                                          let qq566 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 qq29
                                                          let qq567 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 qq46
                                                          let qq568 := qq566 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq567)
                                                          let qq569 := qq565 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0)) + qq568
                                                          let qq570 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 qq50
                                                          let qq571 := qq570 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 409600000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                          let qq572 := qq569 + (qq571 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 860160000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0)))))
                                                          have qq573 := HeckeWeil.Money.payLeft _ _ _ qq572 _ (HeckeWeil.Money.payLeft _ _ _ qq564 _ qq557)
                                                          let qq574 := HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1 + qq68 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1)))
                                                          let qq575 := HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1 + HeckeWeil.Money.scale 1638400000 qq6
                                                          let qq576 := qq575 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) + qq564 + qq572
                                                          have qq577 := HeckeWeil.Money.payScale 40960000 40 (qq574 + qq564 + qq572) qq576 qq6 qq573
                                                          have qq578 := HeckeWeil.Money.payRight _ _ _ qq574 _ (@HeckeWeil.Money.payLeft 40960000 _ _ qq563 qq10 (@HeckeWeil.Money.payLeft 40960000 qq558 _ qq559 qq10
                                                            (@HeckeWeil.Money.payLeaf 40960000 40960000 qq10)))
                                                          let qq580 := HeckeWeil.Money.scale 81920000 qq10 + qq559
                                                          have qq581 := HeckeWeil.Money.payRight _ _ _ qq580 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq560 qq19 (@HeckeWeil.Money.payLeft 40960000 _ qq561 qq562 qq19
                                                            (@HeckeWeil.Money.payLeaf 0 40960000 qq19)))
                                                          have qq582 := HeckeWeil.Money.payLeft _ _ _ qq572 _ (HeckeWeil.Money.payRight _ _ _ qq574 _ qq581)
                                                          have qq583 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1) _
                                                            (HeckeWeil.Money.payLeaf 0 1597440000 qq6)
                                                          have qq584 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) _ qq583
                                                          let qq585 := HeckeWeil.Money.scale 0 qq19 + qq562
                                                          let qq586 := qq580 + (qq560 + qq585)
                                                          have qq587 := HeckeWeil.Money.payLeft _ _ _ qq572 _ (HeckeWeil.Money.payLeft _ _ _ qq586 _ qq584)
                                                          let qq588 := HeckeWeil.Money.scale 1597440000 qq6
                                                          let qq589 := HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1 + qq588
                                                          let qq590 := qq589 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) + qq586 + qq572
                                                          have qq591 := HeckeWeil.Money.payScale 40960000 39 (qq574 + qq586 + qq572) qq590 qq6 qq587
                                                          have qq593 := HeckeWeil.Money.payLeaf 966040406068848431212400395923286209987189145599999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 139379657490816394634598239204052259412377600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                          have qq594 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq588 _ qq593)
                                                          have qq595 := HeckeWeil.Money.payLeft _ _ _ qq572 _ (HeckeWeil.Money.payLeft _ _ _ qq586 _ qq594)
                                                          let qq596 := HeckeWeil.Money.scale 966040406068848431212400395923286209987189145599999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1 + qq588
                                                          let qq597 := qq596 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) + qq586
                                                          let qq598 := qq597 + qq572
                                                          have qq599 := HeckeWeil.Money.payScale 13937965749081639463459823920405225941237760000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq598 qq590 1 qq595
                                                          have qq600 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                          have qq601 := HeckeWeil.Money.payLeft _ _ _
                                                            (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1)) _ qq600
                                                          have qq602 := HeckeWeil.Money.payLeft _ _ _ qq586 _ (HeckeWeil.Money.payRight _ _ _ qq596 _ qq601)
                                                          have qq603 := HeckeWeil.Money.payScale 13937965749081639463459823920405225941237760000 1 qq598 (qq596 + (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) + qq586 + qq572)
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq572 _ qq602)
                                                          have qq605 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                          have qq606 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq605
                                                          have qq607 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 860160000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq570 _ qq606)
                                                          have qq608 := HeckeWeil.Money.payRight _ _ _ qq597 _ (HeckeWeil.Money.payRight _ _ _ qq569 _ qq607)
                                                          have qq610 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225940787200000 (Real.log 1)
                                                          have qq611 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq610
                                                          have qq612 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq611
                                                          have qq613 := HeckeWeil.Money.payLeft _ _ _ qq586 _ (HeckeWeil.Money.payRight _ _ _ qq596 _ qq612)
                                                          let qq614 := qq570 + (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 409600000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                          let qq615 := qq614 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 860160000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                          have qq616 := HeckeWeil.Money.payLeft _ _ _ (qq569 + qq615) _ qq613
                                                          have qq620 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0))
                                                          have qq621 := HeckeWeil.Money.payLeft _ _ _ qq568 _ (HeckeWeil.Money.payRight _ _ _ qq565 _ qq620)
                                                          let qq622 := qq596 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882024960000 (Real.log 1))) + qq586
                                                          have qq623 := HeckeWeil.Money.payRight _ _ _ qq622 _ (HeckeWeil.Money.payLeft _ _ _ qq615 _ qq621)
                                                          have qq624 := HeckeWeil.Money.payLeaf 409600000 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                          have qq625 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq624
                                                          have qq626 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 860160000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq570 _ qq625)
                                                          let qq627 := qq565 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0)) + qq568
                                                          have qq628 := HeckeWeil.Money.payRight _ _ _ qq622 _ (HeckeWeil.Money.payRight _ _ _ qq627 _ qq626)
                                                          let qq629 := qq570 + (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 819200000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                          have qq630 := HeckeWeil.Money.payScale 40960000 10 (qq622 + (qq627 + qq615)) (qq622 + (qq627 + (qq629 + (HeckeWeil.Money.scale 40960000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq628
                                                          have qq631 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))
                                                          have qq632 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq631
                                                          have qq633 := HeckeWeil.Money.payRight _ _ _ qq627 _ (HeckeWeil.Money.payRight _ _ _ qq629 _ qq632)
                                                          have qq634 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq630 (HeckeWeil.Money.payRight _ _ _ qq622 _ qq633)
                                                          have qq636 := HeckeWeil.Money.payLeaf 860160000 819200000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                          have qq637 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq636
                                                          have qq638 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq637
                                                          have qq639 := HeckeWeil.Money.payRight _ _ _ qq627 _ (HeckeWeil.Money.payRight _ _ _ qq614 _ qq638)
                                                          let qq640 := qq627 + (qq614 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1679360000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0)))))
                                                          have qq641 := HeckeWeil.Money.payScale 409600000 2 (qq622 + (qq627 + (qq614 + (HeckeWeil.Money.scale 81920000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) (qq622 + qq640) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq622 _ qq639)
                                                          have qq642 := HeckeWeil.Money.payLeaf 27875931498163278926919647840810451882024960000 409600000 (Real.log 1)
                                                          have qq643 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq642
                                                          have qq644 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq643
                                                          have qq645 := HeckeWeil.Money.payLeft _ _ _ qq586 _ (HeckeWeil.Money.payRight _ _ _ qq596 _ qq644)
                                                          have qq646 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq641 (HeckeWeil.Money.payLeft _ _ _ qq640 _ qq645)
                                                          have qq648 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1679360000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq631
                                                          have qq649 := HeckeWeil.Money.payRight _ _ _ qq627 _ (HeckeWeil.Money.payRight _ _ _ qq614 _ qq648)
                                                          let qq650 := qq596 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882434560000 (Real.log 1))) + qq586
                                                          have qq651 := HeckeWeil.Money.payLeaf 1679360000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                          have qq652 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq651
                                                          have qq653 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq652
                                                          have qq654 := HeckeWeil.Money.payRight _ _ _ qq627 _ (HeckeWeil.Money.payRight _ _ _ qq614 _ qq653)
                                                          let qq655 := qq614 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1720320000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                          let qq656 := qq627 + qq655
                                                          let qq657 := qq650 + qq656
                                                          have qq658 := HeckeWeil.Money.payScale 40960000 1 (qq650 + (qq627 + (qq614 + (HeckeWeil.Money.scale 40960000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1679360000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0))))))) qq657 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq650 _ qq654)
                                                          have qq659 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))
                                                          have qq660 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq659
                                                          have qq661 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq660
                                                          have qq662 := HeckeWeil.Money.payRight _ _ _ qq627 _ (HeckeWeil.Money.payRight _ _ _ qq614 _ qq661)
                                                          have qq663 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq658 (HeckeWeil.Money.payRight _ _ _ qq650 _ qq662)
                                                          have qq665 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000 819200000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq666 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27875931498163278926919647840810451882434560000 (Real.log 1)) _ qq665
                                                          have qq667 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq666
                                                          have qq668 := HeckeWeil.Money.payLeft _ _ _ qq586 _ (HeckeWeil.Money.payRight _ _ _ qq596 _ qq667)
                                                          have qq669 := HeckeWeil.Money.payScale 40960000 20 qq657 (qq596 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559114401830000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882434560000 (Real.log 1))) + qq586 + qq656) (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq656 _ qq668)
                                                          have qq670 := HeckeWeil.Money.payLeaf 27875931498163278926919647840810451882434560000 40960000 (Real.log 1)
                                                          have qq671 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559114401830000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq670
                                                          have qq672 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq671
                                                          have qq673 := HeckeWeil.Money.payLeft _ _ _ qq586 _ (HeckeWeil.Money.payRight _ _ _ qq596 _ qq672)
                                                          have qq674 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq669 (HeckeWeil.Money.payLeft _ _ _ qq656 _ qq673)
                                                          let qq676 := qq237 + qq585
                                                          have qq677 := HeckeWeil.Money.payLeft _ _ _ qq676 _ (@HeckeWeil.Money.payLeft 40960000 qq558 _ qq559 qq10 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq10))
                                                          let qq678 := qq596 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559114401830000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1)))
                                                          have qq679 := HeckeWeil.Money.payLeft _ _ _ qq656 _ (HeckeWeil.Money.payRight _ _ _ qq678 _ qq677)
                                                          have qq680 := HeckeWeil.Money.payLeft _ _ _ qq585 _ (HeckeWeil.Money.payLeaf 0 40960000 qq17)
                                                          have qq681 := HeckeWeil.Money.payRight 40960000 qq676 (qq560 + qq585) qq580 qq17 qq680
                                                          have qq682 := HeckeWeil.Money.payLeft _ _ _ qq656 _ (HeckeWeil.Money.payRight _ _ _ qq678 _ qq681)
                                                          have qq683 := HeckeWeil.Money.payLeft _ _ _ qq676 _ (@HeckeWeil.Money.payRight 40960000 qq559 _ qq558 qq15 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq15))
                                                          have qq684 := HeckeWeil.Money.payLeft _ _ _ qq656 _ (HeckeWeil.Money.payRight _ _ _ qq678 _ qq683)
                                                          have qq688 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq19) _ (HeckeWeil.Money.payLeaf 0 40960000 qq23)
                                                          let qq689 := qq558 + HeckeWeil.Money.scale 81920000 qq15
                                                          have qq690 := HeckeWeil.Money.payRight _ _ _ qq689 _ (HeckeWeil.Money.payRight _ _ _ qq237 _ qq688)
                                                          have qq691 := HeckeWeil.Money.payLeft _ _ _ qq656 _ (HeckeWeil.Money.payRight _ _ _ qq678 _ qq690)
                                                          let qq692 := HeckeWeil.Money.scale 0 qq23
                                                          have qq693 := HeckeWeil.Money.payLeft _ _ _ qq692 _ (HeckeWeil.Money.payLeaf 0 40960000 qq19)
                                                          have qq694 := HeckeWeil.Money.payRight _ _ _ qq689 _ (HeckeWeil.Money.payRight _ _ _ qq237 _ qq693)
                                                          have qq695 := HeckeWeil.Money.payLeft _ _ _ qq656 _ (HeckeWeil.Money.payRight _ _ _ qq678 _ qq694)
                                                          let qq696 := qq561 + qq692
                                                          have qq697 := HeckeWeil.Money.payLeft _ _ _ qq696 _ (HeckeWeil.Money.payLeaf 0 40960000 qq17)
                                                          have qq698 := HeckeWeil.Money.payRight _ _ _ qq678 _ (HeckeWeil.Money.payRight _ _ _ qq689 _ qq697)
                                                          have qq699 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq695 (HeckeWeil.Money.payLeft _ _ _ qq656 _ qq698)
                                                          have qq701 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 40960000 qq26)
                                                          have qq702 := HeckeWeil.Money.payLeft _ _ _ qq655 _ (HeckeWeil.Money.payLeft _ _ _ qq568 _ qq701)
                                                          let qq703 := qq678 + (qq689 + (qq560 + qq696))
                                                          let qq704 := HeckeWeil.Money.scale 0 qq26
                                                          have qq705 := HeckeWeil.Money.payLeft _ _ _ qq568 _ (HeckeWeil.Money.payRight _ _ _ qq704 _ qq620)
                                                          have qq706 := HeckeWeil.Money.payRight _ _ _ qq703 _ (HeckeWeil.Money.payLeft _ _ _ qq655 _ qq705)
                                                          have qq707 := HeckeWeil.Money.payRight _ _ _ qq678 _ (@HeckeWeil.Money.payRight 40960000 _ qq563 qq689 qq23 (@HeckeWeil.Money.payRight 40960000 qq696 _ qq560 qq23
                                                            (@HeckeWeil.Money.payRight 40960000 qq692 qq562 qq561 qq23 (HeckeWeil.Money.payLeaf 0 40960000 qq23))))
                                                          let qq708 := qq704 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0))
                                                          let qq709 := qq708 + qq568
                                                          have qq710 := HeckeWeil.Money.payLeft _ _ _ (qq709 + qq655) _ qq707
                                                          have qq712 := HeckeWeil.Money.payLeaf 0 13937965749081639463459823920405225941237760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          have qq713 := HeckeWeil.Money.payRight _ _ _ qq566 _ (HeckeWeil.Money.payLeft _ _ _ qq567 _ qq712)
                                                          let qq714 := HeckeWeil.Money.scale 0 qq50 + (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 409600000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 24 0))) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1720320000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                          have qq715 := HeckeWeil.Money.payLeft _ _ _ qq714 _ (HeckeWeil.Money.payRight _ _ _ qq708 _ qq713)
                                                          let qq716 := qq689 + qq563
                                                          let qq717 := qq678 + qq716
                                                          have qq718 := HeckeWeil.Money.payLeaf 0 13937965749081639463459823920405225941237760000 qq50
                                                          have qq719 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 409600000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq718
                                                          have qq720 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1720320000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ qq719
                                                          have qq721 := HeckeWeil.Money.payRight _ _ _ qq717 _ (HeckeWeil.Money.payRight _ _ _ qq709 _ qq720)
                                                          have qq722 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq717 _ qq715) qq721
                                                          have qq723 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000 qq46
                                                          have qq724 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq723
                                                          have qq725 := HeckeWeil.Money.payRight _ _ _ qq708 _ (HeckeWeil.Money.payRight _ _ _ qq566 _ qq724)
                                                          have qq726 := HeckeWeil.Money.payRight _ _ _ qq717 _ (HeckeWeil.Money.payLeft _ _ _ qq714 _ qq725)
                                                          have qq728 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 966040406068848431212400395923286209987189145599999999999999999999999999999999999999999999999999991391034317276850320407572631690042611064436297719116 1
                                                          have qq729 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559114401830000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq588 _ qq728)
                                                          let qq730 := qq708 + (qq566 + (HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 qq46))
                                                          let qq731 := qq730 + qq714
                                                          have qq732 := HeckeWeil.Money.payLeft _ _ _ qq731 _ (HeckeWeil.Money.payLeft _ _ _ qq716 _ qq729)
                                                          let qq733 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 1 + qq588
                                                          let qq734 := qq733 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559114401830000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) + qq716 + qq731
                                                          have qq735 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599999999999999999999999999999999999999999999999999999998757904244304840617574314331509167885018674981636 6931 qq734
                                                            (qq717 + qq731) 1 qq732
                                                          have qq736 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559114401830000 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987579042443048406175743143315091678850186749816360000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq737 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1)) _ qq736
                                                          have qq738 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq737
                                                          have qq739 := HeckeWeil.Money.payLeft _ _ _ qq716 _ (HeckeWeil.Money.payRight _ _ _ qq733 _ qq738)
                                                          let qq740 := qq733 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2787593149816327892691964784081045188247551999999999999999999999999999999999999999999999999999999975159896821644192964616536407293010379745864218190000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) + qq716 + qq731
                                                          have qq741 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599999999999999999999999999999999999999999999999999999998757904244304840617574314331509167885018674981636 10000 qq734 qq740
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq731 _ qq739)
                                                          have qq743 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987579042443048406175743143315091678850186750635560000 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559113582630000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq744 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1)) _ qq743
                                                          have qq745 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq744
                                                          have qq746 := HeckeWeil.Money.payLeft _ _ _ qq716 _ (HeckeWeil.Money.payRight _ _ _ qq733 _ qq745)
                                                          let qq747 := qq733 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987579042443048406175743143315091678850186750635560000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) + qq716 + qq731
                                                          have qq748 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599999999999999999999999999999999999999999999999999999998758085437859578678887339309220133152955911358263 10000 qq747 qq740
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq731 _ qq746)
                                                          have qq749 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1
                                                          have qq750 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987579042443048406175743143315091678850186750635560000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq588 _ qq749)
                                                          have qq751 := HeckeWeil.Money.payLeft _ _ _ qq731 _ (HeckeWeil.Money.payLeft _ _ _ qq716 _ qq750)
                                                          let qq752 := HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391062193208348483686499551337883421516318773239116 1 + qq588
                                                          let qq753 := qq752 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987579042443048406175743143315091678850186750635560000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) + qq716
                                                          have qq754 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599999999999999999999999999999999999999999999999999999998758085437859578678887339309220133152955911358263 6932 qq747
                                                            (qq753 + qq731) 1 qq751
                                                          have qq758 := HeckeWeil.Money.payRight _ _ _ qq753 _ (@HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 _ qq714 qq730 _
                                                            (@HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 _ _ _ _ (@HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 _ _ _ _ qq606)))
                                                          have qq759 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 409600000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq718
                                                          have qq760 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1720320000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0)))) _ qq759
                                                          have qq761 := HeckeWeil.Money.payRight _ _ _ qq753 _ (HeckeWeil.Money.payRight _ _ _ qq730 _ qq760)
                                                          have qq763 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000 qq29
                                                          let qq764 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq567
                                                          have qq765 := HeckeWeil.Money.payRight _ _ _ qq708 _ (HeckeWeil.Money.payLeft _ _ _ qq764 _ qq763)
                                                          let qq766 := qq571 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0)) + (HeckeWeil.Money.scale 1720320000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))))
                                                          have qq767 := HeckeWeil.Money.payRight _ _ _ qq753 _ (HeckeWeil.Money.payLeft _ _ _ qq766 _ qq765)
                                                          have qq769 := HeckeWeil.Money.payLeaf 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 13937965749081639463459823920405225941237760000 1
                                                          have qq770 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq588 _ qq769)
                                                          let qq771 := qq708 + (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 qq29 + qq764) + qq766
                                                          have qq772 := HeckeWeil.Money.payLeft _ _ _ qq771 _ (HeckeWeil.Money.payLeft _ _ _ qq716 _ qq770)
                                                          have qq773 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 _ _ _ qq29
                                                            (HeckeWeil.Money.payLeft _ _ _ qq766 _ qq765)) qq772
                                                          have qq774 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987579042443048406175743143315091678850186750635560000 1784059615882449851322857461811868920478433280000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq775 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1)) _ qq774
                                                          have qq776 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq775
                                                          have qq777 := HeckeWeil.Money.payLeft _ _ _ qq716 _ (HeckeWeil.Money.payRight _ _ _ qq752 _ qq776)
                                                          let qq778 := qq753 + qq771
                                                          have qq779 := HeckeWeil.Money.payScale 13937965749081639463459823920405225941237760000 128 qq778 (qq752 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) + qq716 + qq771) (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq771 _ qq777)
                                                          have qq780 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq773 (HeckeWeil.Money.payNeg _ _ _ _ qq779)
                                                          let qq781 := qq708 + (qq566 + qq764) + qq766
                                                          have qq782 := HeckeWeil.Money.payScale 40960000 340282366920938463463374607431768211456 (qq589 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) + qq716 + qq781) qq778 qq416 qq780
                                                          have qq783 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 966179785726339247607034994162490262246601523199999999999999999999999999999999999999999999999999991391048255242599402047036091513963016290377535479116 1) _
                                                            (HeckeWeil.Money.payLeaf 1597440000 40960000 qq6)
                                                          have qq784 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 (Real.log 1))) _ qq783
                                                          have qq785 := HeckeWeil.Money.payLeft _ _ _ qq781 _ (HeckeWeil.Money.payLeft _ _ _ qq716 _ qq784)
                                                          have qq788 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000 (Real.log 1)
                                                          have qq789 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq788
                                                          have qq790 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq789
                                                          have qq791 := HeckeWeil.Money.payLeft _ _ _ qq716 _ (HeckeWeil.Money.payRight _ _ _ qq575 _ qq790)
                                                          have qq792 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000 27875931498163278926919647840810451882475520000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq793 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1)) _ qq792
                                                          have qq794 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq793
                                                          have qq795 := HeckeWeil.Money.payLeft _ _ _ qq716 _ (HeckeWeil.Money.payRight _ _ _ qq575 _ qq794)
                                                          let qq796 := qq575 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559111544360000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1)))
                                                          have qq797 := HeckeWeil.Money.payScale 13937965749081639463459823920405225941237760000 2 (qq575 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580826502664288625594466172553490719107229068840000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) + qq716 + qq781) (qq796 + qq716 + qq781)
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq781 _ qq795)
                                                          have qq798 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq797 (@HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 qq781 _ _ _
                                                            (@HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 _ qq709 qq766 _ (HeckeWeil.Money.payRight _ _ _ qq708 _ qq713)))
                                                          have qq800 := HeckeWeil.Money.payRight _ _ _ qq796 _ (@HeckeWeil.Money.payLeft 40960000 _ qq689 qq563 qq15 (@HeckeWeil.Money.payRight 40960000 qq559 _ qq558 qq15
                                                            (@HeckeWeil.Money.payLeaf 40960000 40960000 qq15)))
                                                          let qq801 := qq709 + qq766
                                                          have qq802 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559111544360000 40960000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq803 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1)) _ qq802
                                                          have qq804 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq803
                                                          have qq805 := HeckeWeil.Money.payLeft _ _ _ qq564 _ (HeckeWeil.Money.payRight _ _ _ qq575 _ qq804)
                                                          let qq806 := qq575 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559111585320000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1))) + qq564
                                                          have qq807 := HeckeWeil.Money.payScale 40960000 1 (qq796 + qq564 + qq801) (qq806 + qq801) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq801 _ qq805)
                                                          have qq808 := HeckeWeil.Money.payLeft _ _ _ qq766 _ (@HeckeWeil.Money.payLeft 40960000 qq708 _ qq568 qq26 (@HeckeWeil.Money.payLeft 40960000 qq704 qq565 _ qq26
                                                            (HeckeWeil.Money.payLeaf 0 40960000 qq26)))
                                                          have qq809 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq807 (HeckeWeil.Money.payRight _ _ _ qq806 _ qq808)
                                                          have qq811 := HeckeWeil.Money.payLeaf 860160000 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                          have qq812 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))) _ qq811
                                                          have qq813 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 5242879 0))) _ qq812
                                                          have qq814 := HeckeWeil.Money.payRight _ _ _ qq569 _ (HeckeWeil.Money.payRight _ _ _ qq571 _ qq813)
                                                          let qq815 := qq806 + qq572
                                                          have qq816 := HeckeWeil.Money.payScale 210000 4096 qq815 (qq806 + (qq569 + qq766)) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq806 _ qq814)
                                                          have qq817 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999999999999999999999999999999999999999999999999999999987580854378595786788873393092201331529559111585320000 1997310000
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have qq818 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 (Real.log 1)) _ qq817
                                                          have qq819 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq818
                                                          have qq820 := HeckeWeil.Money.payLeft _ _ _ qq564 _ (HeckeWeil.Money.payRight _ _ _ qq575 _ qq819)
                                                          have qq821 := HeckeWeil.Money.payScale 210000 9511 qq815 qq576 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq572 _ qq820)
                                                          have qq827 := fun (qq535 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                            (qq536 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq416 ≤ qq6) (qq537 : qq46 ≤ qq29) (qq538 : qq46 = Real.log (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + qq50) (qq539 : qq26 = Real.log (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0) + qq23) (qq540 : qq23 = qq19 + qq17)
                                                            (qq541 : qq15 = qq10 + qq17) (qq542 : Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq50) (qq543 : HeckeWeil.Money.scale 4096
                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq544 : Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1048575 0) = HeckeWeil.Money.scale 20 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq545 : Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1048575 0))
                                                            (qq546 : Real.log (HeckeWeil.Money.NormLemma.qp 24 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log 1) (qq547 : Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 499999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 5242879 0)) (qq548 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                                            (qq549 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq550 : Real.log 1 = 0) (qq551 : Real.log (Real.exp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                            (qq552 : HeckeWeil.Money.scale 1
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                            (qq553 : qq19 = HeckeWeil.Money.scale 39 qq6) (qq554 : qq10 = HeckeWeil.Money.scale 40 qq6) => have qq579 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq577
                                                            (HeckeWeil.Money.payLeft _ _ _ qq572 _ qq578) (HeckeWeil.Money.flipEq _ _ qq554) :); have qq592 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq582 qq591
                                                            (HeckeWeil.Money.weakenEq _ _ qq553) :); have qq604 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq599 qq603 (@HeckeWeil.Money.flipEq _ _ qq552) :);
                                                            have qq609 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq572 _ qq602) qq608 (@HeckeWeil.Money.flipEq _ _ qq551) :);
                                                            have qq617 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 13937965749081639463459823920405225940787200000 _) qq616 (HeckeWeil.Money.flipEq _ _ qq550) :);
                                                            have qq618 := (HeckeWeil.Money.stepLL _ _ _ qq604 (HeckeWeil.Money.stepLL _ _ _ qq609 qq617) :); have qq619 := (HeckeWeil.Money.stepLL _ _ _
                                                            (HeckeWeil.Money.stepLL _ _ _ qq579 qq592) qq618 :); have qq635 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq623 qq634 (@HeckeWeil.Money.weakenEq _ _ qq547) :);
                                                            have qq647 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 409600000 _ _ qq622 _ (@HeckeWeil.Money.payRight 409600000 _ _ qq627 _
                                                            (@HeckeWeil.Money.payLeft 409600000 qq614 qq629 _ _ (HeckeWeil.Money.payRight _ _ _ qq570 _ qq625)))) qq646 (@HeckeWeil.Money.weakenEq _ _ qq546) :);
                                                            have qq664 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq650 _ qq649) qq663 (@HeckeWeil.Money.weakenEq _ _ qq545) :);
                                                            have qq675 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq650 _ qq662) qq674 (@HeckeWeil.Money.weakenEq _ _ qq544) :);
                                                            have qq685 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq679 qq682) qq684 (@HeckeWeil.Money.flipEq qq15 _ qq541) :);
                                                            have qq686 := (HeckeWeil.Money.stepLL _ _ _ qq664 (HeckeWeil.Money.stepLL _ _ _ qq675 qq685) :); have qq687 := (HeckeWeil.Money.stepLL _ _ _
                                                            (HeckeWeil.Money.stepLL _ _ _ qq635 qq647) qq686 :); have qq700 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq691 qq699 (@HeckeWeil.Money.weakenEq qq23 _ qq540) :);
                                                            have qq711 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq703 _ qq702) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq706 qq710)
                                                            (@HeckeWeil.Money.weakenEq qq26 _ qq539) :); have qq727 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq722 qq726 (@HeckeWeil.Money.flipEq qq46 _ qq538) :);
                                                            have qq742 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq735 qq741 qq549 :); have qq755 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq748 qq754 qq548 :);
                                                            have qq756 := (HeckeWeil.Money.stepLT _ _ _ qq727 (HeckeWeil.Money.stepTT _ _ _ qq742 qq755) :); have qq757 := (HeckeWeil.Money.stepLT _ _ _
                                                            (HeckeWeil.Money.stepLL _ _ _ qq700 qq711) qq756 :); have qq762 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq758 qq761 qq542 :); have qq768 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (@HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 _ _ qq753 qq46
                                                            (@HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 _ qq730 _ qq46 qq725)) qq767 qq537 :);
                                                            have qq786 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq782 qq785 qq536 :); have qq787 := (HeckeWeil.Money.stepLL _ _ _ qq762 (HeckeWeil.Money.stepLL _ _ _ qq768 qq786) :);
                                                            have qq799 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq781 _ qq791) qq798 qq535 :);
                                                            have qq822 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq816 qq821 qq543 :); have qq826 := (fun (qq555 : qq15 ≤ qq529) => have qq810 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (HeckeWeil.Money.payLeft _ _ _ qq801 _ qq800) qq809 qq555 :); have qq823 := (HeckeWeil.Money.stepLL _ _ _ qq799 (HeckeWeil.Money.stepLL _ _ _ qq810 qq822) :);
                                                            have qq824 := (HeckeWeil.Money.stepTL _ _ _ qq757 (HeckeWeil.Money.stepLL _ _ _ qq787 qq823) :); have qq825 := (HeckeWeil.Money.stepLT _ _ _
                                                            (HeckeWeil.Money.stepLL _ _ _ qq619 qq687) qq824 :); (HeckeWeil.Money.crash _ qq825 :) :); (HeckeWeil.Money.refuteLe _ _ qq826 :)
                                                          have qq828 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
                                                          have qq829 := HeckeWeil.Money.LogConst.splitLog 1048575 1 20 0 rfl
                                                          have qq830 := HeckeWeil.Money.LogConst.splitLog 5242879 4 1 1048575 rfl
                                                          have qq831 := HeckeWeil.Money.LogConst.splitLog 499999999999999999999 24 10 5242879 rfl
                                                          have qq832 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                          have qq833 := HeckeWeil.Money.protectCut _ qq827 qq451 qq426 qq398 qq293 (HeckeWeil.Money.DB.mulLogP _ _ qq258) qq249 (HeckeWeil.Money.DB.mulLogP _ _ qq232)
                                                            (@HeckeWeil.Money.DB.logPosLe _ qq44 (@Real.exp_pos _) qq291) qq828 qq829 qq830
                                                            (HeckeWeil.Money.LogConst.splitLog 24 4 2 0 rfl) qq831 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) qq832
                                                            (HeckeWeil.Money.DB.powLog qq5 39) (HeckeWeil.Money.DB.powLog qq5 40)
                                                          let qq837 := qq457 + qq32
                                                          have qq838 := HeckeWeil.Money.payLeft _ _ _ qq837 _ (@HeckeWeil.Money.payRight 4000 qq13 _ qq55 _ (@HeckeWeil.Money.payLeft 4000 _ _ qq12 _
                                                            (@HeckeWeil.Money.payLeaf 18919699600804178568563628173206312556949399999999999999999999999999999999999999999999999999999999831419800646954527700527503888279793223776823174000 4000 _)))
                                                          have qq839 := HeckeWeil.Money.payScale 4000 1 (qq56 + qq837 + qq53) (qq460 + qq837 + qq53) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq53 _ qq838)
                                                          have qq840 := HeckeWeil.Money.payLeft _ _ _ qq31 _ (@HeckeWeil.Money.payRight 4000 qq27 _ qq24 qq26 (@HeckeWeil.Money.payLeaf 4000 4000 qq26))
                                                          have qq841 := HeckeWeil.Money.payRight _ _ _ qq460 _ (HeckeWeil.Money.payRight _ _ _ qq457 _ qq840)
                                                          have qq842 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq839 (HeckeWeil.Money.payLeft _ _ _ qq53 _ qq841)
                                                          have qq843 := HeckeWeil.Money.payRight _ _ _ qq56 _ (@HeckeWeil.Money.payLeft 4000 qq457 _ qq32 qq15 (@HeckeWeil.Money.payLeft 4000 _ qq16 qq21 qq15
                                                            (@HeckeWeil.Money.payLeaf 10000 4000 qq15)))
                                                          have qq844 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq842 (HeckeWeil.Money.payLeft _ _ _ qq53 _ qq843) qq833
                                                          have qq848 := fun (qq1 : ¬(2 * C0 - -3 * C0) * (qq4 * X u ^ 39) + qq4 * ParamV.L u ^ 3 ≤ qq4 * X u ^ 40) => have qq527 := (HeckeWeil.Money.refuteLe _ _
                                                            (HeckeWeil.Money.Translate.no _ _ qq526 qq1) :); have qq834 := (HeckeWeil.Money.protectCut _ qq493 (HeckeWeil.Money.NormLemma.rr qq466) qq527
                                                            (HeckeWeil.Money.protectCut _ qq534 qq833 qq232) :); have qq835 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq14) _ qq471 _
                                                            (@HeckeWeil.Money.Bridge.dyadic _ qq41 qq42 (@HeckeWeil.Money.Bridge.right qq41) 1) qq232 qq834 :); have qq836 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (HeckeWeil.Money.payLeft _ _ _ qq454 _ qq453) qq464 qq835 :); have qq845 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq427 qq452)
                                                            (HeckeWeil.Money.stepLT _ _ _ qq836 qq844) :); have qq846 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq295 qq363) (HeckeWeil.Money.stepTT _ _ _ qq400 qq845) :);
                                                            (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq236 qq846) :)
                                                          exact Classical.byContradiction qq848)))

end Activation
end OAI.NumberTheory.ShaFiniteness
