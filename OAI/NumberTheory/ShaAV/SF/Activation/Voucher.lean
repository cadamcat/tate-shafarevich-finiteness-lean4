-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Account
public import OAI.NumberTheory.ShaFiniteness.Activation.Eligible
public import OAI.NumberTheory.ShaFiniteness.Gauge.Proof
public import OAI.NumberTheory.ShaAV.SF.Jets.Pool

/- Modified from ShaFiniteness.Activation.Voucher; see also credits in ShaFiniteness. -/

/-!
# Simultaneous choice of probe and budget
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation

open OAI.NumberTheory.RankCircuits EC NSA Growth
open Gauge.Ramp ParamV

variable {u : ParamV}

/-- The probe, ordinary ports, Fekete port, and mesh. -/
structure VoucherV (d : ActDataV u) (q : ℚ) where
  w : Jets.WorkshopV d (scale q)
  N : ℕ
  [pos : NeZero N]
  many : 64 ∣ N
  dvd : std N ∣ w.gauge.J
  fine : u.P ^ (100 * A) ≤ (N : ℝ) * slack d.script

attribute [instance] VoucherV.pos

namespace VoucherV

variable (d : ActDataV u) (q : ℚ)

lemma sized : Sized d.n (u.k d.n (scale q)) (scale q * u.L ^ 2) :=
  u.k_sized d.large (scale_pos q)

instance : Nonempty (VoucherV d q) := by
  obtain ⟨w⟩ := Jets.WorkshopV.nonempty d (scale_pos q)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
    (u.P ^ (100 * A) / slack d.script) (show (1:ℝ)<2 by norm_num)
  let N := 64 * 2 ^ m
  have hp : PowTwo (std N) := PowTwo.std
    ⟨6 + m, by rw [pow_add]; rfl⟩
  have : NeZero N := ⟨by dsimp [N]; positivity⟩
  refine ⟨⟨w, N, dvd_mul_right .., ?_, ?_⟩⟩
  · refine hp.dvd (sized d q).dyadic ?_
    change std N ≤ u.k d.n (scale q)
    suffices h : std (N : ℝ) ≤ (u.k d.n (scale q) : ℝˢ) by
      (suffices qqq0 : ∀ (capture : ℕ), LE.le (α := ℝ) (Nat.cast N) (Nat.cast (upDy (Nat.cast capture * (scale q * L u ^ OfNat.ofNat (nat_lit 2))))) → N ≤ upDy (Nat.cast capture * (scale q * L u ^ OfNat.ofNat (nat_lit 2))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let qq5 := k u d.n (scale q)
          have qq23 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Nat.cast N)) _ (fun i => Nat.cast N) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℝ (Nat.cast N)) :);
            have qq21 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 d.n qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d.n _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :);
            have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 d.n (scale q * L u ^ 2 :)) _ qq6 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq5 _ (fun i => upDy (Nat.cast
            (qq2 i) * (scale q * L u ^ 2)) :) (@Transfer.Prog.models_empty qq1) qq7 :); have qq9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast qq5) _ qq8 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ =>
            ℝ) (fixed ℝ) _ (hnatCast qq5) _ ((fun i => Nat.cast (upDy (Nat.cast (qq2 i) * (scale q * L u ^ 2))) : (ShelfModel.Sample → ℝ)) :) qq4 qq9 :); have qq11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq10 :);
            have qq20 := (fun (qq12 : Reidx qq1) (qq13 : (∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast N) (Nat.cast (upDy (Nat.cast (qq2 (qq12.run i)) * (scale q * L u ^ OfNat.ofNat (nat_lit 2))))) :)) =>
            have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std N) _ (fun i => N) (@Transfer.Prog.models_empty qq12.stage) (@Transfer.tr_std qq12.stage ℕ N) :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ qq5 _ (fun i => upDy (Nat.cast (qq2 (qq12.run i)) * (scale q * L u ^ 2)) :) qq14 (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 d.n (scale q * L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
            (@Transfer.Prog.models_empty qq12.stage) (@Rep.reidx qq1 _ _ _ qq2 qq3 qq12))) :); have qq16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq15 :); have qq18 := (fun (qq17 : ShelfModel.Sample) => qqq0 _
            (qq13 qq17) :); (Transfer.doneBase qq12.stage _ (Transfer.finish _ _ qq16 qq18) :) :); (Transfer.dischargeProof _ _ _ h _ qq11 qq20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq21 :)
          exact Transfer.doneClose _ _ qq23); clear h; intro capture h)
      exact_mod_cast h
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 : (Hy ℝ) := hnatCast (k u d.n (scale q))
     have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
     have qq7 := fun (qq3 : Tropic.Good qq5 false false (Tropic.Step.one qq5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq3)
     have qq9 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => qq2) (Tropic.fork qq5 2 (fun h => std (Nat.cast N)) fun h => Tropic.Op.sub qq5 (std
       (Nat.cast N)) qq2) }) 3 (Tropic.Op.sub qq5 (std (Nat.cast N)) qq2) 7 rfl rfl
     have qq10 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => qq2) (Tropic.fork qq5 2 (fun h => std (Nat.cast N)) fun h => Tropic.Op.sub qq5 (std
       (Nat.cast N)) qq2) }) 1 qq2 7 rfl rfl
     have qq11 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => qq2) (Tropic.fork qq5 2 (fun h => std (Nat.cast N)) fun h => Tropic.Op.sub qq5 (std
       (Nat.cast N)) qq2) }) 2 (std (Nat.cast N)) 7 rfl rfl
     have qq12 := Tropic.Lin.radd _ _ _ _ qq9 _ _ qq10 _ _ qq11 (Tropic.Op.subRow qq5 (std (Nat.cast N)) qq2)
     have qq13 := Tropic.Lin.ofZero _ _ true qq2 _ (Tropic.Lin.rzNeg _ _ _ qq12)
     let qq21 := Tropic.Step.two qq5
     have qq22 := @Iff.mp _ (¬Tropic.Cmp qq5 qq21 qq2 (Tropic.Step.one qq5)) (@Iff.refl _) (@Sized.large _ _ _ (@sized u d q))
     have qq23 := fun (qq19 : Tropic.Good qq5 true true qq2) => have qq20 := (Tropic.Step.sign_zero qq5 qq2 (@trop_hnatCast _) qq19 :); (Tropic.Step.cmp_z _ _ _ _ qq22 qq20 :)
     have qq28 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => qq2) (Tropic.fork qq5 2 (fun h => std (Nat.cast N)) fun h => Tropic.Op.sub qq5 (std
       (Nat.cast N)) qq2) }) 0 (Tropic.Step.one qq5) 7 rfl rfl
     have qq31 := Tropic.checked qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => qq2) (Tropic.fork qq5 2 (fun h => std (Nat.cast N)) fun h => Tropic.Op.sub qq5 (std (Nat.cast N)) qq2) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have qq33 := fun (qq1 : ¬std (Nat.cast N) ≤ qq2) => have qq16 := (fun (qq14 : ¬Tropic.Good qq5 true false (Tropic.Op.sub qq5 (std (Nat.cast N)) qq2)) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq5 _ qq2)
       (@Tropic.Step.sign_cover qq5 _ qq14)) :); have qq17 := (Tropic.Lin.ofGood _ _ _ qq2 _ _ _ qq9 (Classical.byContradiction qq16) :); have qq25 := (fun (qq8 : ¬Tropic.Promo qq5 true qq2 (std (Nat.cast N))) =>
       have qq18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (@Tropic.Lin.ofNotPromo qq5 _ qq2 _ _ _ qq11 qq8) (Tropic.Pack.spot (Nat.pow 7 3)) qq17 :); (Tropic.Lin.finish qq5
       ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => qq2) (Tropic.fork qq5 2 (fun h => std (Nat.cast N)) fun h => Tropic.Op.sub qq5 (std (Nat.cast N)) qq2) }) true qq2 true
       (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro qq5 _ 1 qq2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ qq13 _ qq18) 0 (@Tropic.checked qq5 _ _ 7 rfl rfl) qq23 :) :);
       have qq26 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq25) :); have qq27 := (Tropic.Step.cmp_link _ qq21 _ _ qq26 (Tropic.Step.cmp_z _ _ _ _ qq22) :); have qq29 := (Tropic.Mag.weak _ _ _ qq21 _ _ qq11 _ _ qq28
       (And.left (trop_std (Nat.cast N))) qq27 (Tropic.Mag.rootMark qq5 qq21) :); have qq30 := (Tropic.Mag.plus _ _ _ _ qq29 _ (@Tropic.Mag.weak qq5 _ qq21 qq21 qq2 _ qq10 _ _ qq11 qq26 (Tropic.Step.cmp_z _ _ _ _ qq22)
       (Tropic.Mag.rootMark qq5 qq21)) :); have qq32 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ qq10 qq22 qq7 _ qq30 qq31 :); (Tropic.Mag.finish _ _ qq32 :)
     exact Classical.byContradiction qq33)
  · rw [← div_le_iff₀ (slack_pos _)]
    refine hm.le.trans ?_
    unfold N
    push_cast
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

variable {d q}

lemma mesh_large (v : VoucherV d q) : u.P ^ (100*A) ≤ v.N :=
  v.fine.trans (mul_le_of_le_one_right (by positivity) (slack_le _))

def plan (v : VoucherV d q) : Budget.Plan u.base d.script q where
  g := v.w.gauge
  ok := v.w.gauge.ok
  lo := (sized d q).lower
  hi := (sized d q).upper.trans_eq (by (suffices qqq0 : ∀ (capture : ℕ), Nat.cast (nat_lit 2) * (Nat.cast capture * (scale q * L u ^ OfNat.ofNat (nat_lit 2))) = Nat.cast capture * (OfNat.ofNat
                                          (nat_lit 2) * (scale q * Param.L u.base ^ OfNat.ofNat (nat_lit 2))) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let qq5 : (Hy ℝ) := hnatCast d.n
                                           let qq6 := std (scale q * L u ^ 2)
                                           let qq7 := qq5 * qq6
                                           let qq16 := (ActDataV.script d).n
                                           let qq17 := std (2 * (scale q * Param.L u.base ^ 2))
                                           have qq18 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast qq16) qq17
                                           have qq29 := fun (qq1 : ShelfModel.Stage) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℝ
                                             (Nat.cast 2)) :); have qq27 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 d.n qq2) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d.n _ qq2
                                             (@Transfer.Prog.models_empty qq1) qq3 :); have qq10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast d.n) _ qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ℝ) (fixed ℝ) _ qq5 _ (fun i => Nat.cast (qq2 i)) (@Transfer.Prog.models_empty qq1) qq10 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ qq6 _ ((fun i =>
                                             scale q * L u ^ 2 : (ShelfModel.Sample → ℝ)) :) qq11 (@Transfer.tr_std qq1 ℝ _) :); have qq13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul qq5 qq6) _ qq12 :);
                                             have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ qq7 _ (fun i => Nat.cast (qq2 i) * (scale q * L u ^ 2) :) qq8 qq13 :); have qq15 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@instMulHy._proof_1 ℝ Real.instMul 2 qq7) _ qq14 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq16 _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :);
                                             have qq20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast qq16) _ qq19 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast qq16) _
                                             (fun i => Nat.cast (qq2 i)) (@Transfer.Prog.models_empty qq1) qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ qq17 _ ((fun i =>
                                             2 * (scale q * Param.L u.base ^ 2) : (ShelfModel.Sample → ℝ)) :) qq21 (@Transfer.tr_std qq1 ℝ _) :); have qq23 := (Transfer.tr_eq _ _ _ _ _ _ qq15
                                             (Transfer.Prog.rep_read _ _ _ _ _ qq18 _ qq22) :); have qq25 := (fun (qq24 : ShelfModel.Sample) => qqq0 (qq2 qq24) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq23 qq25) :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq27 :)
                                           exact Transfer.doneClose _ _ qq29); intro capture); ring)
  N := v.N
  many := v.many
  dvd := v.dvd
  fine := le_trans (by (set_option backward.isDefEq.respectTransparency false in
                        let qq2 := Real.log (P u ^ 200000)
                        let qq3 : ℝ := Nat.cast (Param.r u.base)
                        let qq4 := qq3 ^ 100
                        let qq5 := Real.log qq4
                        let qq6 := HeckeWeil.Money.scale 200000 qq5
                        let qq7 := Real.log (qq4 ^ 200000)
                        let qq8 := qq6 + HeckeWeil.Money.scale 1 qq7
                        have qq9 := HeckeWeil.Money.payScale 1 200000 (HeckeWeil.Money.scale 0 (Real.log (P u)) + HeckeWeil.Money.scale 1 qq2 + qq8) (HeckeWeil.Money.scale 200000 (Real.log (P u)) + HeckeWeil.Money.scale 1 qq2 + qq8)
                          (Real.log (P u)) (@HeckeWeil.Money.payLeft 200000 _ _ _ _ (@HeckeWeil.Money.payLeft 200000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 200000 _)))
                        have qq10 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (P u) 200000)
                        have qq11 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq9 (@HeckeWeil.Money.payLeft 1 _ _ qq8 qq2 (@HeckeWeil.Money.payRight 1 _ _ _ qq2 (@HeckeWeil.Money.payLeaf 1 1 qq2))) qq10
                        let qq12 := HeckeWeil.Money.scale 0 (Real.log (P u)) + HeckeWeil.Money.scale 2 qq2
                        let qq13 := HeckeWeil.Money.scale 0 qq7
                        have qq14 := HeckeWeil.Money.payScale 1 200000 (qq12 + (qq6 + qq13)) (qq12 + (HeckeWeil.Money.scale 400000 qq5 + qq13)) qq5 (@HeckeWeil.Money.payRight 200000 _ _ _ qq5 (@HeckeWeil.Money.payLeft 200000 qq6 _ _ qq5
                          (@HeckeWeil.Money.payLeaf 200000 200000 qq5)))
                        have qq15 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog qq4 200000)
                        have qq16 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ qq8 _ qq7 (@HeckeWeil.Money.payRight 1 _ _ qq6 qq7 (@HeckeWeil.Money.payLeaf 0 1 qq7))) qq14 qq15
                        have qq22 := fun (qq17 : (0 < qq4 ^ 200000 :)) (qq18 : 0 ≤ qq4) => have qq21 := (fun (qq19 : qq4 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 199999 qq18 qq19) qq17 :);
                          (HeckeWeil.Money.refuteLe _ _ qq21 :)
                        have qq23 := HeckeWeil.Money.Translate.rpowN (Param.P u.base) (100 * A)
                        have qq24 := HeckeWeil.Money.Translate.rpowN (Param.X u.base) 100
                        have qq25 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ qq24 (@HeckeWeil.Money.NormLemma.tr _ _ qq4 (@HeckeWeil.Money.NormLemma.co₂ _ qq3 qq3 _ _
                          (@HeckeWeil.Money.NormLemma.rr qq3) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq3 99))
                        have qq26 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                        have qq27 := HeckeWeil.Money.NormLemma.qp_mul 99 0 1999 0 199999 0 rfl
                        have qq28 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 100 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq26 qq27)
                        have qq29 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq25 qq28
                        have qq30 := HeckeWeil.Money.NormLemma.tr _ _ _ qq29 (HeckeWeil.Money.NormLemma.rpnat qq4 199999)
                        have qq31 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u.base ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 100) * A)) :) _ qq23 qq30
                        have qq32 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (100 * A)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) qq28)
                          (@HeckeWeil.Money.NormLemma.rpnat _ 199999))
                        have qq36 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ qq4
                          (@HeckeWeil.Money.NormLemma.co₂ _ qq3 qq3 _ _ (@HeckeWeil.Money.NormLemma.rr qq3) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq3 99))
                        have qq37 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq36 (HeckeWeil.Money.NormLemma.rr (P u))
                        have qq38 := HeckeWeil.Money.Translate.yes _ _ qq37 (@And.left _ _ (@P_bounds u))
                        have qq40 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200000 (Real.log (P u))) _ (HeckeWeil.Money.payLeaf 1 1 qq2)
                        have qq41 := HeckeWeil.Money.payLeft _ _ _ (qq6 + qq13) _ qq40
                        have qq42 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200000 (Real.log (P u)) + HeckeWeil.Money.scale 1 qq2) _ (@HeckeWeil.Money.payRight 1 qq13 _ qq6 qq7 (@HeckeWeil.Money.payLeaf 0 1 qq7))
                        have qq47 := fun (qq1 : (¬Param.P u.base ^ (100 * A) ≤ P u ^ (100 * A) :)) => have qq33 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ qq31 qq32) qq1 :);
                          have qq34 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.evenNN (P u) 100000) (HeckeWeil.Money.refuteLe _ _ qq33) :); have qq35 := (HeckeWeil.Money.protectCut _ qq22 qq34
                          (HeckeWeil.Money.DB.evenNN qq3 50) :); have qq39 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 200000 _ _ qq12 qq5 (@HeckeWeil.Money.payLeft 200000 qq6 _ qq13 qq5
                          (@HeckeWeil.Money.payLeaf 200000 200000 qq5))) (@HeckeWeil.Money.payLeft 200000 qq12 _ _ _ (@HeckeWeil.Money.payLeft 200000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 200000 _)))
                          (HeckeWeil.Money.DB.logPosLe _ _ qq35 qq38) :); have qq43 := (HeckeWeil.Money.DB.evenPos _ 200000 (HeckeWeil.Money.stepTL _ _ _ qq35 qq38) :); have qq44 := (HeckeWeil.Money.DB.logPosLt _ _ qq43
                          (HeckeWeil.Money.refuteLe _ _ qq33) :); have qq45 := (HeckeWeil.Money.stepLT _ _ _ qq39 (HeckeWeil.Money.payLt _ _ _ _ _ _ qq41 qq42 qq44) :); have qq46 := (HeckeWeil.Money.stepLT _ _ _
                          (HeckeWeil.Money.stepLL _ _ _ qq11 qq16) qq45 :); (HeckeWeil.Money.crash _ qq46 :)
                        exact Classical.byContradiction qq47)) v.fine

end VoucherV

/-- Account for a voucher family. -/
def accountV {d : ActDataV u} (v : ∀ q, VoucherV d q) : AccountV d where
  bill q := (v q).plan.bill
  isFee q := (v q).plan.bill_isFee
  congr {_} := (v _).plan.bill_congr
  opening hC ho q := (v q).plan.opening hC ho

end OAI.NumberTheory.ShaFiniteness.Activation
