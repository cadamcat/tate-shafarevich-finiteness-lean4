-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Batch
public import OAI.NumberTheory.ShaFiniteness.Assembly.Joint
public import OAI.NumberTheory.ShaAV.SF.Assembly.Geometry
public import OAI.NumberTheory.ShaAV.SF.Assembly.Schedule
public import OAI.NumberTheory.ShaAV.SF.Edge.Interface

/- Modified from ShaFiniteness.Assembly.Identity; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : ParamV} {n k : ℕ}
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace CodeV
variable {s : Site w B} (c : CodeV u k) (T : TensorModel s)
  (q : V → Fin u.d → u.Γ) (e : Fin u.d → ℤ)

/-- Endpoint pairing: ignore y and cancel signal, then scale. -/
lemma endpoint_pair (l : LayoutV u (WordV u n k))
    (hb : ∀ v, Balanced (tagsV (q v) e ∘ l.mark)) (j) :
    pair (T.phi (testRV s q l e)) (c.endpoint s l j) =
      (multiplierV u * normerV u) *
        pair (T.phi (fun v => s.meter.read (tagsV (q v) e ∘ l.mark)))
          (s.meter.read (c.r l j)) := by
  have hD := Finset.disjoint_coe.mpr l.disj.symm
  have hA : T.block.On l.mark.bits (c.base s l j) :=
    T.ch_on ((s.meter.ch_read (c.balanced_r l j) (c.dep_r l j)).dil _)

  have split := T.block.pair_rect hD (T.phi_on (ch_testRV s hb)) (T.block.on_zero _)
    hA (T.ch_on (ch_signalV ..))
  rw [len_signalV, len_zero, pair_zero_left, cadd_zero, mul_zero, zero_mul, add_zero,
    add_zero, add_zero] at split
  rw [endpoint_add, split]
  unfold testRV base
  rw [T.dilate, pair_dil_left (by (set_option backward.isDefEq.respectTransparency false in
                                   let qq3 := Real.log (Nat.cast (Param.r u.base))
                                   let qq4 := √qq3
                                   let qq5 := qq4⁻¹
                                   have qq9 := fun (qq2 : 0 < qq5) => have qq8 := (fun (qq6 : qq4 ≤ 0) => have qq7 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame qq4) qq6 :); (HeckeWeil.Money.absurdLe _ _ qq7 qq2 :) :);
                                     (HeckeWeil.Money.refuteLe _ _ qq8 :)
                                   let qq11 := qq3 * ParamV.P u
                                   let qq12 := qq5 * qq11
                                   have qq17 := fun (qq10 : qq12 < 0) (qq13 : qq11 ≤ 0) => have qq16 := (fun (qq14 : qq5 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBB _ _ qq14 qq13) qq10 :);
                                     (HeckeWeil.Money.refuteLe _ _ qq16 :)
                                   have qq22 := fun (qq18 : HeckeWeil.Money.NormLemma.qp 99 0 * qq12 < 0) => have qq21 := (fun (qq19 : 0 ≤ qq12) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn qq12 _
                                     (@HeckeWeil.Money.DB.scaleSame 99 0 qq12) qq19) qq18 :); (HeckeWeil.Money.refuteLe _ _ qq21 :)
                                   have qq23 := HeckeWeil.Money.Translate.rdiv (ParamV.P u * ParamV.L u) (√(ParamV.h u))
                                   have qq24 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ qq3 qq3 _ _
                                     (@HeckeWeil.Money.NormLemma.rr qq3) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq3 _))
                                   have qq25 := HeckeWeil.Money.NormLemma.tr _ _ _ qq24 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ qq3 _))
                                   have qq26 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq25 (HeckeWeil.Money.NormLemma.rr qq5)
                                   have qq27 := HeckeWeil.Money.NormLemma.tr _ _ _ qq26 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ qq11 qq5) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq12
                                     (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm qq11 qq5)))
                                   have qq28 := HeckeWeil.Money.NormLemma.tr _ (ParamV.P u * (qq3 * 100) * qq5) _ qq23 qq27
                                   have qq29 := HeckeWeil.Money.Translate.r_le _ (multiplierV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) qq28
                                   have qq36 := fun (qq31 : qq12 < 0) (qq32 : 0 ≤ qq5) => have qq35 := (fun (qq33 : 0 ≤ qq11) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq32 qq33) qq31 :);
                                     (HeckeWeil.Money.refuteLe _ _ qq35 :)
                                   have qq37 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq4) (Real.sqrt_nonneg qq3)
                                   have qq45 := fun (qq40 : qq11 < 0) (qq41 : 0 ≤ ParamV.P u) => have qq44 := (fun (qq42 : 0 ≤ qq3) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq42 qq41) qq40 :);
                                     (HeckeWeil.Money.refuteLe _ _ qq44 :)
                                   have qq46 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                                   have qq47 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                                     (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                   have qq48 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq47 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                   have qq49 := HeckeWeil.Money.Translate.yes _ _ qq48 (@And.left _ _ (@ParamV.P_bounds u))
                                   have qq53 := fun (qq1 : ¬0 ≤ multiplierV u) => have qq30 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq29 qq1) :); have qq38 := (HeckeWeil.Money.protectCut _ qq36
                                     (HeckeWeil.Money.protectCut _ qq22 qq30) qq37 :); have qq39 := (HeckeWeil.Money.protectCut _ qq17 (HeckeWeil.Money.protectCut _ qq22 qq30) (HeckeWeil.Money.relax _ _ qq38) :);
                                     have qq50 := (HeckeWeil.Money.protectCut _ qq45 qq38 (HeckeWeil.Money.stepLL _ _ _ qq46 qq49) :); have qq51 := (HeckeWeil.Money.DB.sqrtB _ (HeckeWeil.Money.relax _ _ qq50) :);
                                     (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ qq9 qq39) qq51 :)
                                   exact Classical.byContradiction qq53)), pair_dil_right normer_posV.le,
    mul_assoc]

variable (b : BatchV u n k)

lemma start_read :
    s.meter.read (c.r b.l 0) = s.meter.read (fun x i => (b.packet i).m x) :=
  s.meter.read_congr (c.balanced_r _ _) b.m_bal fun x y => by
    simp [r, pref_zero_iff, b.locs_eq]

lemma stop_read :
    s.meter.read (c.r b.l (Fin.last n)) = s.meter.read (fun x i => (b.packet i).full x) :=
  s.meter.read_congr (c.balanced_r _ _) b.full_bal fun x y => by
    simp [r, pref_last, b.mark]

theorem identity [EdgeCollisionV] (p : PacketV u) :
    pair (T.phi (testRV s q b.l e)) (c.endpoint s b.l (Fin.last n)) -
      pair (T.phi (testRV s q b.l e)) (c.endpoint s b.l 0) =
    (multiplierV u * normerV u) * (n * k * T.digitV q p e) := by
  have ep := c.endpoint_pair T q e b.l (fun _ => b.balanced ..)
  rw [ep, ep, ← mul_sub, stop_read, start_read]
  congr 1
  simp_rw [b.tag_eq]
  rw [T.pair_phi_joint b.bits b.disjoint _ _ (fun _ _ => PacketV.balanced_tag ..)
        (fun _ _ => PacketV.tag_dep ..) (fun _ => Reg.balanced _) (fun _ => Reg.dep _),
    T.pair_phi_joint b.bits b.disjoint _ _ (fun _ _ => PacketV.balanced_tag ..)
        (fun _ _ => PacketV.tag_dep ..) (fun _ => Reg.balanced _) b.m_dep,
    ← Finset.sum_sub_distrib]
  change ∑ i, T.digitV q (b.packet i) e = _
  simp_rw [fun i => EdgeCollisionV.digit_eq T q (b.packet i) p e]
  simp [Step]

end CodeV
end Assembly
end OAI.NumberTheory.ShaFiniteness
