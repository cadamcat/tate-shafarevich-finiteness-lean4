-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseHot
public import OAI.NumberTheory.ShaFiniteness.FS.Plate

/-!
# Lag bounds through the station
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth Square HX

set_option synthInstance.maxSize 4096

abbrev lip (s : Stamp) : Slot := std s

@[simp] theorem lip_a (s : Stamp) : (lip s).a = std s.a := by (suffices q0 : s.a = s.a from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                  have q2 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip s) _ (fun i => s) q1 (@Transfer.tr_std ShelfModel.Stage.first Stamp s)
                                                                  have q3 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (lip s)) _ q2
                                                                  have q4 := Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (lip s)) _ (fun i => s.toBand) q1 q3
                                                                  have q5 := Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I (lip s))) _ q4
                                                                  have q6 := Transfer.tr_eq _ _ (Slot.a (lip s)) _ _ _ q5 (@Transfer.tr_std ShelfModel.Stage.first ℝ s.a)
                                                                  exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); rfl
@[simp] theorem lip_b (s : Stamp) : (lip s).b = std s.b := by (suffices q0 : s.b = s.b from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                  have q2 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip s) _ (fun i => s) q1 (@Transfer.tr_std ShelfModel.Stage.first Stamp s)
                                                                  have q3 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (lip s)) _ q2
                                                                  have q4 := Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (lip s)) _ (fun i => s.toBand) q1 q3
                                                                  have q5 := Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (lip s))) _ q4
                                                                  have q6 := Transfer.tr_eq _ _ (Slot.b (lip s)) _ _ _ q5 (@Transfer.tr_std ShelfModel.Stage.first ℝ s.b)
                                                                  exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); rfl
@[simp] theorem lip_t (s : Stamp) : (lip s).t = std s.t := by (suffices q0 : s.t = s.t from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                  have q2 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip s) _ (fun i => s) q1 (@Transfer.tr_std ShelfModel.Stage.first Stamp s)
                                                                  have q3 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (lip s)) _ q2
                                                                  have q4 := Transfer.tr_eq _ _ (Slot.t (lip s)) _ _ _ q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ s.t)
                                                                  exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); rfl

variable (u : Play) (s : Stamp) (p : Nat.Primes)

theorem lip_mod : (lip s).Mod u.z.u := by
  rw [Slot.Mod, lip_a, lip_t, show (std s.a)⁻¹ = std s.a⁻¹ by (suffices q0 : s.a⁻¹ = s.a⁻¹ from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                  have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std s.a) _ (fun i => s.a) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ s.a)
                                                                  have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (std s.a)) _ q2
                                                                  have q4 := @Transfer.tr_std ShelfModel.Stage.first ℝ (s.a⁻¹)
                                                                  exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q3 q4) (fun (q5 : ShelfModel.Sample) => q0))); rfl]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (z u).toSettings
   let q3 := q2.u
   let q4 := std s.a⁻¹
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Scale.v q3
   let q9 := Tropic.Step.one q7
   let q12 := ScaleSeq.Slack 600000000
   have q14 := fun (q11 : Tropic.Good q7 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (@And.left _ _ (@ScaleSeq.Slack_growth _)) (Tropic.Step.of_zero q7 q12 true q11)
   have q15 := Tropic.Step.cmp_link q7 (Scale.v q2.G) q12 q9 (@And.right _ _ (@ScaleSeq.SlackS_cmp _)) q14
   have q16 := Tropic.spot_intro q7 ({ base := 5, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => std s.t) (Tropic.fork q7 2 (fun h => q4) fun h => std s.a) }) 0 q9 5 rfl rfl
   have q17 := Tropic.spot_intro q7 ({ base := 5, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => std s.t) (Tropic.fork q7 2 (fun h => q4) fun h => std s.a) }) 3 (std s.a) 5 rfl rfl
   have q19 := Tropic.checked q7 ({ base := 5, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => std s.t) (Tropic.fork q7 2 (fun h => q4) fun h => std s.a) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 5 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 3))))) 5 rfl rfl
   have q21 := fun (q10 : ¬Tropic.Cmp q7 q8 (std s.a) q9) => have q18 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q7) _ _ q17 _ _ q16 (@And.left _ _ (@trop_std _)) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q7 q8) :);
     have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q17 q10 q15 _ q18 q19 :); (Tropic.Mag.finish _ _ q20 :)
   have q24 := fun (q22 : ¬Tropic.Cmp q7 q8 q4 q9) => have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q7 _ 2 q4 5 rfl rfl) q22 q15 _ (@Tropic.Mag.weak q7 _ q8 _ q4 _ (@Tropic.spot_intro q7 _ 2 q4 5 rfl rfl) q9 _ q16
     (@And.left _ _ (@trop_std _)) (@Tropic.Step.cmp_z q7 q8 q4 q9 q22) (Tropic.Mag.twoMark q7 q8)) (@Tropic.checked q7 _ _ 5 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :)
   have q29 := fun (q1 : ¬(Scale.Mod q3 (std s.a) ∧ Scale.Mod q3 q4 ∧ Scale.Mod q3 (std s.t))) => have q27 := (fun (q5 : Tropic.Cmp q7 q8 (std s.t) q9) => have q25 := (@And.intro (Scale.Mod q3 q4) (Scale.Mod q3 (std s.t))
     (Classical.byContradiction q24) q5 :); have q26 := (@And.intro (Scale.Mod q3 (std s.a)) _ (Classical.byContradiction q21) q25 :); (q1 q26 :) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 5 rfl rfl) q27 q15 _ (@Tropic.Mag.weak q7 _ q8 _ _ _ (@Tropic.spot_intro q7 _ 1 _ 5 rfl rfl) q9 _ q16 (@And.left _ _ (@trop_std _)) (@Tropic.Step.cmp_z q7 q8 _ q9 q27) (Tropic.Mag.twoMark q7 q8))
     (@Tropic.checked q7 _ _ 5 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :)
   exact Classical.byContradiction q29)

theorem lip_live : u.z.Live (lip s) := u.z.live (u.lip_mod s)

def fareIdx (d : ℝ) : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℕ) (fun ρ => Int.toNat (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty ((delta% (qExponent u.d.n p).toZeroHom.1) d))
  (fixed ℕ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 ((qExponent u.d.n p).toFun d) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                                   ((qExponent u.d.n p).toFun d) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Int.toNat ρ.2) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                                   (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q6 :)
                                 exact Transfer.doneClose _ _ q8))

theorem fareIdx_val {d : ℝ} (hd : 0 ≤ d) :
    (u.fareIdx p d : ℤˢ) = qExponent u.d.n p d := by
  have h := qExponent_nonneg (n := u.d.n) (Fits.large u.d.S) p hd
  unfold fareIdx
  (suffices q0 : ∀ (capture : ℤ), (@LE.le ℤ _ (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) capture) → Nat.cast (Int.toNat capture) = capture from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := (qExponent u.d.n p).toFun d
      let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty q4
      have q18 := fun (q11 : ShelfModel.Stage) => have q16 := (fun (q12 : ShelfModel.Sample → ℤ) (q13 : Rep q11 q4 q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q4 _ q12 (@Transfer.Prog.models_empty q11) q13 :);
        have q15 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Int.toNat ρ.2) _ (fixed ℕ) _ q14 (@Transfer.tr_std q11 Type ℕ) :); (Transfer.doneBase q11 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℤ) q16 :)
      have q19 := Transfer.doneClose _ _ q18
      let q20 := Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℕ) (fun ρ => Int.toNat ρ.2) q10 (fixed ℕ) q19
      have q30 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℤ 0) :); have q28 := (fun (q2 : ShelfModel.Sample → ℤ)
        (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (DFunLike.coe (qExponent u.d.n p) d) _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q27 := (fun
        (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q8.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q4 _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => Int.toNat (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q21) :);
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q20) _ q22 :); have q24 := (Transfer.tr_eq _ _ (hnatCast q20) _ _ _ q23 (Rep.reidx q3 q8) :); have q26 := (Transfer.finish _ _ q24 (fun
        (q25 : ShelfModel.Sample) => q0 _ (q9 q25)) :); (Transfer.doneBase q8.stage _ q26 :) :); (Transfer.dischargeProof _ _ _ h _ q7 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q28 :)
      exact Transfer.doneClose _ _ q30); clear h; intro capture h); exact Int.toNat_of_nonneg h

theorem playY_mint {d : ℝ} (hd : 0 ≤ d) (m : Mode) :
    u.playY (lip s) p m m (u.mint p d) = u.z.powY (lip s) (std p) m (u.fareIdx p d) := by
  rw [mint, playY_lift, Setup.send_pow, Plates.powY, u.fareIdx_val p hd]

theorem lip_log : HPrime.log (std p) = std (Real.log p.val) := by (suffices q0 : Real.log (Nat.cast p.val) = Real.log (Nat.cast p.val) from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                      have q2 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat (std p))
                                                                      have q3 := @Transfer.tr_std ShelfModel.Stage.first Nat.Primes p
                                                                      have q4 := Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ (std p) _ (fun i => p) q1 q3
                                                                      have q5 := Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 (std p)) _ q4
                                                                      have q6 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat (std p)) _ (fun i => p.val) q1 q5
                                                                      have q7 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num (std p)) _ (fun i => Nat.cast p.val) q1 (Transfer.Prog.rep_read _ _ _ _ _ q2 _ q6)
                                                                      have q8 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num (std p))) _ q7
                                                                      have q9 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Real.log (Nat.cast p.val))
                                                                      have q10 := Transfer.tr_eq _ _ (HPrime.log (std p)) _ _ _ q8 q9
                                                                      exact Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) => q0))); rfl

theorem fareIdx_fare {d : ℝ} (hd : 0 ≤ d) :
    HasSt (u.z.fare (std p) (u.fareIdx p d)) d := by
  rw [u.fareIdx_val p hd, Params.fare, lip_log]
  exact qLog_hasSt (Fits.large u.d.S) p d

variable {m : Mode}

theorem lip_flag (hm : Plain m) :
    HasSt ((lip s).t * HPrime.log (std p) * m.flag) (s.t * Real.log p.val) := by
  rw [lip_t, lip_log, show m.flag = 1 by rcases hm with rfl|rfl <;> (first
                                                                     | (suffices q0 : @Eq ℝ (@ite ℝ (@Eq (Fin 3) (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 0))) 0)) (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 2))) 0))) (@Classical.propDecidable (@Eq (Fin 3) (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 0))) 0)) (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 2))) 0)))) 0 1) 1 from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           have q1 := @ite_internal (fixed ℝ) (Mode.IsRatio Mode.canon) (Classical.propDecidable (Mode.IsRatio Mode.canon)) 0 1
                                                                           have q2 := @icond._proof_1 (fixed ℝ) (truthData (Mode.IsRatio Mode.canon)) 0 1
                                                                           have q3 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                           have q4 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q3 (@Transfer.tr_std ShelfModel.Stage.first Type ℝ)
                                                                           have q5 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)
                                                                           have q6 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ Mode.canon _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3)
                                                                             (nat_lit 0) _) 0) q3 q5
                                                                           have q7 := Transfer.Prog.rep_read _ _ _ _ _ (Mode.shape._proof_1 Mode.canon) _ q6
                                                                           have q8 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) _) 0)
                                                                           have q9 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ Mode.ratio _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3)
                                                                             (nat_lit 2) _) 0) q3 q8
                                                                           have q10 := Transfer.Prog.rep_read _ _ _ _ _ (Mode.shape._proof_1 Mode.ratio) _ q9
                                                                           have q11 := Transfer.tr_eq _ _ (Mode.shape Mode.canon) (Mode.shape Mode.ratio) _ _ q7 q10
                                                                           have q12 := Transfer.rep_truthData (Mode.IsRatio Mode.canon) _ q11
                                                                           have q13 := Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (Mode.IsRatio Mode.canon)) _ (fun (i : ShelfModel.Sample) => @Eq (Fin 3)
                                                                             (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)) (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) _) 0))) q4 q12
                                                                           have q14 := Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℝ) _ 0 _ (fun i => 0) q13 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                                                                           have q15 := Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℝ) _ 1 _ (fun i => 1) q14 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                                                                           have q16 := Transfer.rep_rewrite _ _ _ q1 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q2 _ q15)
                                                                           have q17 := Transfer.tr_eq _ _ (Mode.flag Mode.canon) _ _ _ q16 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                                                                           exact Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0)))
                                                                     | (suffices q0 : @Eq ℝ (@ite ℝ (@Eq (Fin 3) (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 1))) 0)) (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 2))) 0))) (@Classical.propDecidable (@Eq (Fin 3) (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 1))) 0)) (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 2))) 0)))) 0 1) 1 from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           have q1 := @ite_internal (fixed ℝ) (Mode.IsRatio Mode.sep) (Classical.propDecidable (Mode.IsRatio Mode.sep)) 0 1
                                                                           have q2 := @icond._proof_1 (fixed ℝ) (truthData (Mode.IsRatio Mode.sep)) 0 1
                                                                           have q3 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                           have q4 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q3 (@Transfer.tr_std ShelfModel.Stage.first Type ℝ)
                                                                           have q5 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)
                                                                           have q6 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ Mode.sep _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3)
                                                                             (nat_lit 1) _) 0) q3 q5
                                                                           have q7 := Transfer.Prog.rep_read _ _ _ _ _ (Mode.shape._proof_1 Mode.sep) _ q6
                                                                           have q8 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) _) 0)
                                                                           have q9 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ Mode.ratio _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3)
                                                                             (nat_lit 2) _) 0) q3 q8
                                                                           have q10 := Transfer.Prog.rep_read _ _ _ _ _ (Mode.shape._proof_1 Mode.ratio) _ q9
                                                                           have q11 := Transfer.tr_eq _ _ (Mode.shape Mode.sep) (Mode.shape Mode.ratio) _ _ q7 q10
                                                                           have q12 := Transfer.rep_truthData (Mode.IsRatio Mode.sep) _ q11
                                                                           have q13 := Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (Mode.IsRatio Mode.sep)) _ (fun (i : ShelfModel.Sample) => @Eq (Fin 3)
                                                                             (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)) (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) _) 0))) q4 q12
                                                                           have q14 := Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℝ) _ 0 _ (fun i => 0) q13 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                                                                           have q15 := Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℝ) _ 1 _ (fun i => 1) q14 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                                                                           have q16 := Transfer.rep_rewrite _ _ _ q1 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q2 _ q15)
                                                                           have q17 := Transfer.tr_eq _ _ (Mode.flag Mode.sep) _ _ _ q16 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                                                                           exact Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0)))) <;> simp, mul_one]
  exact (HasSt.of_std _).mul (HasSt.of_std _)

theorem mint_range_low (hm : Plain m) {d : ℝ} (hd : 0 ≤ d) {w : ℝ}
    (hw : w < s.lo p d) :
    (u.playY (lip s) p m m (u.mint p d)).range ≤
    (u.z.Y (lip s) (std p) m).rollIm (u.z.G.res (std w)) := by
  rw [u.playY_mint s p hd]
  apply u.z.powY_range_le (u.lip_live s) (u.has p) (u.valid hm) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := (z u).toSettings
                                                                     have q3 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                     let q6 := Scale.v q2.r
                                                                     let q7 := Tropic.Step.one q5
                                                                     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                     have q9 := Tropic.Step.cmp_link q5 q6 q6 q7 (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                     have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std w }) 0 q7 5 rfl rfl
                                                                     have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std w }) 1 (std w) 5 rfl rfl
                                                                     have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std w }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                                     have q16 := fun (q1 : ¬Scale.Mod q2.G (std w)) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v q2.G) (std w) q7 q1 :); have q13 := (Tropic.Mag.weak _ _ _
                                                                       (Tropic.Step.two q5) _ _ q11 _ _ q10 (And.left (trop_std w)) q12 (Tropic.Mag.twoMark q5 (Scale.v q2.G)) :);
                                                                       have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :); (Tropic.Mag.finish _ _ q15 :)
                                                                     exact Classical.byContradiction q16))
  rw [lip_b]
  refine .of_le (hasSt_lt ((HasSt.of_std w).mul (HasSt.of_std s.b))
    ((u.fareIdx_fare p hd).sub (lip_flag s p hm)) ?_).le
  rw [←lt_div_iff₀ s.pos', sub_div]
  exact hw.trans_le (sub_le_sub (min_le_right _ _)
    (div_le_div_of_nonneg_left (mul_nonneg s.t_pos.le (prime_log_pos p).le) s.pos s.lt.le))

theorem mint_range_high (hm : Plain m) {d : ℝ} (hd : 0 ≤ d) {w : ℝ}
    (hw : -s.lo p (-d) < w) :
    (u.z.Y (lip s) (std p) m).rollIm (u.z.G.res (std w)) ≤
    (u.playY (lip s) p m m (u.mint p d)).range := by
  rw [u.playY_mint s p hd]
  apply u.z.le_powY_range (u.lip_live s) (u.has p) (u.valid hm) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := (z u).toSettings
                                                                     have q3 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                     let q6 := Scale.v q2.r
                                                                     let q7 := Tropic.Step.one q5
                                                                     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                     have q9 := Tropic.Step.cmp_link q5 q6 q6 q7 (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                     have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std w }) 0 q7 5 rfl rfl
                                                                     have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std w }) 1 (std w) 5 rfl rfl
                                                                     have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std w }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                                     have q16 := fun (q1 : ¬Scale.Mod q2.G (std w)) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v q2.G) (std w) q7 q1 :); have q13 := (Tropic.Mag.weak _ _ _
                                                                       (Tropic.Step.two q5) _ _ q11 _ _ q10 (And.left (trop_std w)) q12 (Tropic.Mag.twoMark q5 (Scale.v q2.G)) :);
                                                                       have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :); (Tropic.Mag.finish _ _ q15 :)
                                                                     exact Classical.byContradiction q16))
  rw [lip_a]
  refine .of_le (hasSt_lt ((u.fareIdx_fare p hd).add (lip_flag s p hm))
    ((HasSt.of_std w).mul (HasSt.of_std s.a)) ?_).le
  rw [←div_lt_iff₀ s.pos, add_div]
  rw [Stamp.lo, neg_div, neg_sub] at hw
  refine lt_of_le_of_lt ?_ hw
  exact (by rw [sub_neg_eq_add, add_comm]; rfl :
    d/s.a + _ ≤ s.err p - -(d/s.a)).trans (sub_le_sub_left (min_le_left _ _) _)

end OAI.NumberTheory.ShaFiniteness.Init.Play
