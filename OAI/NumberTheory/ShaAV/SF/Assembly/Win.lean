-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Assembly.CashOut

/- Modified from ShaFiniteness.Assembly.Win; see also credits in ShaFiniteness. -/

/-!
# Putting the simultaneous choices together

One width d serves the *whole finite request* by taking d small enough.
For each good requested leaf, activate its scene by the tensor assumption
and the bill bound. Use that activation at width d to win that leaf at every
projection (other than the single excluded prime).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Activation Terminal
open Filter Topology

private lemma narrowV (s : Finset ℚ) :
    ∃ d, 0 < d ∧ ∀ t ∈ s, d ≤ scale t / 10 :=
  Eventually.exists (f := 𝓝[>] (0 : ℝ))
    (Eventually.and self_mem_nhdsWithin ((eventually_all_finset s).mpr fun t _ =>
      eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 := scale t
                                                                 have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                 have q8 := fun (q4 : HeckeWeil.Money.NormLemma.qp 0 9 * q2 ≤ 0) => have q7 := (fun (q5 : 0 < q2) => have q6 := (HeckeWeil.Money.DB.Same.pos
                                                                   (HeckeWeil.Money.DB.scaleSame 0 9 q2) q5 :); (HeckeWeil.Money.absurdLt _ _ q6 q4 :) :); (HeckeWeil.Money.refuteLt _ _ q7 :)
                                                                 have q9 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
                                                                 have q10 := HeckeWeil.Money.NormLemma.tr _ _ _ q9 (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                                 have q11 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q10
                                                                 have q12 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
                                                                 have q13 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv q2 10) (HeckeWeil.Money.NormLemma.tr _ _ _ q11 q12)
                                                                 have q14 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q13
                                                                 have q17 := fun (q1 : ¬0 < q2 / 10) => have q15 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q14 q1) :);
                                                                   (HeckeWeil.Money.badPair _ _ (scale_pos t) (HeckeWeil.Money.protectCut _ q8 q15) :)
                                                                 exact Classical.byContradiction q17)))))

variable [TapeTheory] [FlagTheory.{1}] [PriceTheory] [CrossTheory] [ActivationTheoryV]

instance : AccessV where
  activate a kit := by
    obtain ⟨ac,h⟩ := ActivationTheoryV.activate a kit
    refine ⟨ac,fun S menu T _ prep => ExperimentV.ready prep ?_⟩
    intro n k x req
    obtain ⟨d,hd,thin⟩ := narrowV req
    refine ⟨x.family S hd, ?_⟩
    intro t ht low
    let y : LeafV a n k := {x with S,menu,T,time := t}
    rw [bill_hereV] at low
    have act := h y.scene T low
    filter_upwards [eventually_cofinite_ne a.arena.p] with q hq
    exact y.won hd (thin t ht) act hq

end Assembly
end OAI.NumberTheory.ShaFiniteness
