-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.RankCircuits.EC.Atlas
public import OAI.NumberTheory.RankCircuits.Igneous.Numbers

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

variable (E : EC.Env)

/-- Canonical coefficient job. -/
def job : Hy (EC.Job E) :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => EC.Job E) (fun ρ => {
     k := max E.C ((delta% ρ.2) ^ 8), large := ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @le_max_left ℕ Nat.instLinearOrder E.C
         (hpb0.snd ^ 8 :)))) : ∀ (ρ : (_ : PUnit.{1}) × ℕ), @LE.le ℕ Nat.instLinearOrder.toLE E.C (@max ℕ Nat.instLinearOrder.toMax E.C ((delta% ρ.2) ^ 8))) ρ }) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 200)) (fixed (EC.Job E)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q5 := @le_max_left ℕ Nat.instLinearOrder E.C
       have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 200) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 200) _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.fits _ (fun ρ => EC.Job E) ((fun ρ => { k := max E.C (ρ.2 ^ 8), large := q5 (ρ.2 ^ 8) } : ((_ : PUnit.{1}) × ℕ → EC.Job E)) :) _ (fixed (EC.Job E)) _ q4
         (@Transfer.tr_std q1 Type (EC.Job E)) :); (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q7 :)
       exact Transfer.doneClose _ _ q9))

/-- Exponent in master grid size. -/
def depthN : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × EC.Job E) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).k) (Transfer.Prog.push PUnit.{1} (fun ρ => EC.Job E) (fixed (EC.Job E)) Transfer.Prog.empty (job E)) (fixed ℕ) (by
                       (set_option backward.isDefEq.respectTransparency false in
                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → EC.Job E) (q3 : Rep q1 (job E) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.k) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q6 :)
                        exact Transfer.doneClose _ _ q8))

/-- Master grid size. -/
def masterN : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × EC.Job E) (fun ρ => ℕ) (fun ρ => EC.Job.d (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => EC.Job E) (fixed (EC.Job E)) Transfer.Prog.empty (job E)) (fixed ℕ) (by
                        (set_option backward.isDefEq.respectTransparency false in
                         have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → EC.Job E) (q3 : Rep q1 (job E) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q2
                           (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => EC.Job.d ρ.2) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q6 :)
                         exact Transfer.doneClose _ _ q8))

def primeBase : ℝˢ := std (E.ℓ : ℝ)

def master : ℝˢ := masterN E

theorem master_cast :
    (masterN E : ℝˢ) = master E := rfl

theorem depthN_eq : depthN E = JN ^ 8 := by
  have h : ((std E.C : ℕˢ) : ℝˢ) ≤ J ^ 8 := by
    have : ((std E.C : ℕˢ) : ℝˢ) = std (E.C : ℝ) := by (suffices q0 : Eq (α := ℝ) (Nat.cast E.C) (Nat.cast E.C) from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           let q1 := E.C
                                                           have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                           have q3 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std q1) _ (fun i => q1) q2 (@Transfer.tr_std ShelfModel.Stage.first ℕ q1)
                                                           have q4 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (std q1)) _ q3
                                                           have q5 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast q1)
                                                           have q6 := Transfer.tr_eq _ _ (hnatCast (std q1)) _ _ _ q4 q5
                                                           exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); rfl
    rw [this]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := std (Nat.cast E.C)
     let q3 := J ^ 8
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
     let q9 := Tropic.Step.two q6
     let q10 := Q 200
     have q11 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q10) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => q2) fun h =>
       Tropic.Op.sub q6 q2 q3)) }) 0 (Tropic.Step.one q6) 37 rfl rfl
     have q12 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.ofOne _ _ _ q11)
     have q15 := fun (q13 : Tropic.Good q6 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q10 true q13)
     have q16 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q10) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => q2) fun h =>
       Tropic.Op.sub q6 q2 q3)) }) 1 q10 37 rfl rfl
     have q17 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q10) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => q2) fun h =>
       Tropic.Op.sub q6 q2 q3)) }) 2 q3 37 rfl rfl
     have q18 := Tropic.Mag.ofPow _ _ _ _ q16 _ _ q17 _ (@Eq.refl (Hy ℝ) q3) q15
     have q19 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q18)
     have q20 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q12 7) _ q19
     have q22 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 37 rfl rfl) q3 _ q17 q2 _ (@Tropic.spot_intro q6 _ 3 q2 37 rfl rfl) (@Tropic.Op.subRow q6 q2 q3)))
     have q26 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q10) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => q2) fun h =>
       Tropic.Op.sub q6 q2 q3)) }) 4 (Tropic.Op.sub q6 q2 q3) 37 rfl rfl
     have q32 := fun (q29 : Tropic.Good q6 true true q3) => have q30 := (Tropic.Step.of_zero q6 q10 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q10 q3 7 (@Eq.refl (Hy ℝ) q3)) (@Tropic.Step.sign_zero q6 q3
       (@Tropic.Step.pow_even q6 q10 q3 4 (@Eq.refl (Hy ℝ) q3)) q29)) :); (@Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (@And.left _ _ (@Q_large _)) q30 :)
     have q39 := fun (q36 : Tropic.Good q6 false false q3) => have q37 := (Tropic.Step.of_zero q6 q10 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q10 q3 7 (@Eq.refl (Hy ℝ) q3)) q36) :);
       (@Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (@And.left _ _ (@Q_large _)) q37 :)
     have q41 := Tropic.Mag.strong _ _ q9 _ _ _ q11 _ _ q16 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q8
     have q44 := @Iff.mp _ (¬Tropic.Cmp q6 q9 q10 (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q45 := Tropic.checked q6 ({ base := 37, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q10) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q3)) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 7) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) 7) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))))) 37 rfl rfl
     have q47 := fun (q1 : ¬q2 ≤ q3) => have q25 := (fun (q23 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q3) (@Tropic.Step.sign_cover q6 _ q23)) :);
       have q27 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q26 (Classical.byContradiction q25) :); have q34 := (fun (q21 : ¬Tropic.Promo q6 true q3 q2) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))
       (@Tropic.Lin.ofNotPromo q6 _ q3 _ q2 _ (@Tropic.spot_intro q6 _ 3 q2 37 rfl rfl) q21) (Tropic.Pack.spot (Nat.pow 37 4)) q27 :); (Tropic.Lin.finish q6
       ({ base := 37, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q10) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q3)) }) true q3 true (Tropic.Pack.spot
       (Nat.pow 37 2)) q17 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q28) 0 (@Tropic.checked q6 _ _ 37 rfl rfl) q32 :) :); have q35 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q34) :); have q40 := (Tropic.Mag.weak _ _ _ q9 _ _ (@Tropic.spot_intro q6 _ 3 q2 37 rfl rfl) _ _ q11 (@And.left _ _ (@trop_std _)) (Tropic.Step.cmp_link _ q9 _ _ q35 q39) (Tropic.Mag.rootMark q6 q9) :);
       have q42 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q41 7) _ (@Tropic.Mag.weak q6 _ q9 q9 q3 _ q17 q2 _ (@Tropic.spot_intro q6 _ 3 q2 37 rfl rfl) q35 q39 (Tropic.Mag.rootMark q6 q9)) :);
       have q43 := (Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q40 _ q42) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q16 q44 q8 _ q43 q45 :); (Tropic.Mag.finish _ _ q46 :)
     exact Classical.byContradiction q47)
  rw [← JN_cast] at h
  unfold depthN job
  (suffices q0 : ∀ (capture : ℕ), Nat.cast E.C ≤ HPow.hPow (α := ℝ) (Nat.cast capture) (OfNat.ofNat
     (nat_lit 8)) → { k := max E.C (capture ^ OfNat.ofNat (nat_lit 8)), large := (job._proof_1 E (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit capture) : E.C ≤ max E.C (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                        ℕ) PUnit.unit capture).2 (OfNat.ofNat (nat_lit 8)))) : EC.Job E }.k = capture ^ OfNat.ofNat (nat_lit 8) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := QN 200
      let q5 := E.C
      have q9 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 8 (hnatCast JN)
      have q25 := fun (q18 : ShelfModel.Stage) => have q23 := (fun (q19 : ShelfModel.Sample → EC.Job E) (q20 : Rep q18 (job E) q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q19
        (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.k) _ (fixed ℕ) _ q21 (@Transfer.tr_std q18 Type ℕ) :); (Transfer.doneBase q18 _ q22 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type (EC.Job E)) q23 :)
      have q30 := @le_max_left ℕ Nat.instLinearOrder q5
      have q34 := fun (q26 : ShelfModel.Stage) => have q32 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q26 q4 q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q27 (@Transfer.Prog.models_empty q26) q28 :);
        have q31 := (Transfer.Prog.fits _ (fun ρ => EC.Job E) ((fun ρ => { k := max q5 (ρ.2 ^ 8), large := q30 (ρ.2 ^ 8) } : ((_ : PUnit.{1}) × ℕ → EC.Job E)) :) _ (fixed (EC.Job E)) _ q29 (@Transfer.tr_std q26 Type (EC.Job E)) :);
        (Transfer.doneBase q26 _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q32 :)
      let q37 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4
      have q38 := Transfer.doneClose _ _ q34
      let q39 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => EC.Job E) (fun ρ => { k := max q5 (ρ.2 ^ 8), large := q30 (ρ.2 ^ 8) }) q37 (fixed (EC.Job E)) q38
      have q42 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 8 JN
      have q50 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std q5) _ (fun i => q5) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ q5) :);
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (std q5)) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (std q5)) _ (fun i => Nat.cast q5)
        (@Transfer.Prog.models_empty q1) q7 :); have q48 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ JN _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast JN) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast JN) _ (fun i => Nat.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((hnatCast JN ^ 8 : (Hy ℝ)) :) _ ((fun i => Nat.cast
        (q2 i) ^ 8 : (ShelfModel.Sample → ℝ)) :) q8 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q47 := (fun (q16 : Reidx q1) (q17 : ∀ (i : ShelfModel.Sample), Nat.cast q5 ≤ HPow.hPow (α := ℝ)
        (Nat.cast (q2 (q16.run i))) (OfNat.ofNat (nat_lit 8))) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :);
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ q39 _ ((fun (i : ShelfModel.Sample) =>
        { k := max q5 (q2 (q16.run i) ^ OfNat.ofNat (nat_lit 8)), large := q30 (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q2 (q16.run i))).2 (OfNat.ofNat (nat_lit 8))) } : (ShelfModel.Sample → EC.Job E)) :)
        (@Transfer.Prog.models_empty q16.stage) q36 :); have q41 := (Transfer.Prog.rep_read _ _ _ (Transfer.Prog.push PUnit.{1} (fun ρ => EC.Job E) (fixed (EC.Job E)) Transfer.Prog.empty q39) _ (Transfer.doneClose _ _ q25) _ q40 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ JN _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q44 := (Transfer.tr_eq _ _ _ _ _ _ q41
        (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q43) :); have q46 := (Transfer.finish _ _ q44 (fun (q45 : ShelfModel.Sample) => q0 _ (q17 q45)) :); (Transfer.doneBase q16.stage _ q46 :) :); (Transfer.dischargeProof _ _ _ h _ q15 q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :)
      exact Transfer.doneClose _ _ q50); clear h; intro capture h)
  exact max_eq_right (by exact_mod_cast h)

theorem depthN_cast :
    (depthN E : ℝˢ) = J ^ 8 := by
  rw [depthN_eq, ← JN_cast]
  (suffices q0 : ∀ (capture : ℕ), Nat.cast (capture ^ OfNat.ofNat (nat_lit 8)) = HPow.hPow (α := ℝ) (Nat.cast capture) (OfNat.ofNat (nat_lit 8)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 8 JN
      have q8 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 8 (hnatCast JN)
      have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 200) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ JN _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (JN ^ 8 :) _ (fun i => q2 i ^ 8 :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q5) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (JN ^ 8 :)) _ q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast JN) _ q5 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (hnatCast JN) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.tr_eq _ _ ((hnatCast (JN ^ 8) : (Hy ℝ)) :) _ _ _ q7 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q10) :);
        have q13 := (Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => q0 (q2 q12)) :); (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
      exact Transfer.doneClose _ _ q16); intro capture); norm_cast

theorem masterN_pos : 0 < masterN E := by
  (suffices q0 : ∀ (capture : EC.Job E), @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (EC.Job.d capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → EC.Job E) (q7 : Rep q5 (job E) q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q6
        (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => EC.Job.d ρ.2) _ (fixed ℕ) _ q8 (@Transfer.tr_std q5 Type ℕ) :); (Transfer.doneBase q5 _ q9 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type (EC.Job E)) q10 :)
      have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q19 := (fun
        (q2 : ShelfModel.Sample → EC.Job E) (q3 : Rep q1 (job E) q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => EC.Job.d (q2 i)) q4 q14 :);
        have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q2 q17)) :); (Transfer.doneBase q1 _ q18 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q19 :)
      exact Transfer.doneClose _ _ q21); intro capture)
  exact EC.Job.d_pos _

theorem master_pos : 0 < master E := by
  (suffices q0 : ∀ (capture : EC.Job E), @LT.lt ℝ _ 0 (Nat.cast (EC.Job.d capture)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q5 := @hnatCast._proof_1 ℝ Real.instNatCast (masterN E)
      have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → EC.Job E) (q8 : Rep q6 (job E) q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q7
        (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => EC.Job.d ρ.2) _ (fixed ℕ) _ q9 (@Transfer.tr_std q6 Type ℕ) :); (Transfer.doneBase q6 _ q10 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type (EC.Job E)) q11 :)
      have q23 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q21 := (fun
        (q2 : ShelfModel.Sample → EC.Job E) (q3 : Rep q1 (job E) q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => EC.Job.d (q2 i)) (@Transfer.Prog.models_empty q1) q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (master E) _ (fun i => Nat.cast (EC.Job.d (q2 i))) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q16) :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q17 :); have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0 (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q21 :)
      exact Transfer.doneClose _ _ q23); intro capture)
  exact Nat.cast_pos.mpr (EC.Job.d_pos _)

/-- log ℓ. -/
def primeLog : ℝˢ := hlog (primeBase E)

theorem primeBase_size :
    11 ≤ primeBase E ∧ primeBase E ≼ 1 := by
  constructor
  · (suffices q0 : LE.le (α := ℝ) (Nat.cast (nat_lit 11)) (Nat.cast (EC.Base.ℓ E.toBase)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
        have q2 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 11)
        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
        have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 11 _ (fun i => Nat.cast 11) q1 q2
        have q5 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast (EC.Base.ℓ E.toBase))
        have q6 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (primeBase E) _ (fun i => Nat.cast (EC.Base.ℓ E.toBase)) q4 q5
        have q7 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6
        exact Transfer.finish _ _ q7 (fun (q8 : ShelfModel.Sample) => q0))); exact_mod_cast E.ell_large
  · unfold primeBase; (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       have q3 := fun (q1 : @Not (@Grow (Obj.El (fixed ℝ)) _ _ 2 (std (Nat.cast (EC.Base.ℓ E.toBase))) 1)) => q1 (@And.left _ _ (@trop_std _))
                       exact Classical.byContradiction q3)

theorem primeLog_size :
    1 ≤ primeLog E ∧ primeLog E ≼ 1 := by
  constructor
  · (suffices q0 : 1 ≤ Real.log (Nat.cast (EC.Base.ℓ E.toBase)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
        have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
        have q3 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast (EC.Base.ℓ E.toBase))
        have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (primeBase E) _ (fun i => Nat.cast (EC.Base.ℓ E.toBase)) q1 q3
        have q5 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (primeBase E)) _ q4
        have q6 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (primeLog E) _ (fun i => Real.log (Nat.cast (EC.Base.ℓ E.toBase))) q2 q5
        have q7 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6
        exact Transfer.finish _ _ q7 (fun (q8 : ShelfModel.Sample) => q0)))
    rw [← Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans
      (le_trans (by norm_num : _ ≤ (11:ℝ)) (by exact_mod_cast E.ell_large)))
  · have e : primeLog E = std (Real.log E.ℓ) := by (suffices q0 : Real.log (Nat.cast (EC.Base.ℓ E.toBase)) = Real.log (Nat.cast (EC.Base.ℓ E.toBase)) from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                       have q2 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast (EC.Base.ℓ E.toBase))
                                                       have q3 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (primeBase E) _ (fun i => Nat.cast (EC.Base.ℓ E.toBase)) q1 q2
                                                       have q4 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (primeBase E)) _ q3
                                                       have q5 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Real.log (Nat.cast (EC.Base.ℓ E.toBase)))
                                                       exact Transfer.finish _ _ (Transfer.tr_eq _ _ (primeLog E) _ _ _ q4 q5) (fun (q6 : ShelfModel.Sample) => q0))); rfl
    rw [e]; (set_option backward.isDefEq.respectTransparency false in
             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             have q3 := fun (q1 : ¬Grow 2 (std (Real.log (Nat.cast (EC.Base.ℓ E.toBase)))) 1) => q1 (@And.left _ _ (@trop_std _))
             exact Classical.byContradiction q3)

theorem log_master :
    hlog (master E) = J ^ 8 * primeLog E := by
  rw [← depthN_cast E]
  (suffices q0 : ∀ (capture : EC.Job E), Real.log (Nat.cast (EC.Job.d capture)) = Nat.cast capture.k * Real.log (Nat.cast (EC.Base.ℓ E.toBase)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @hnatCast._proof_1 ℝ Real.instNatCast (masterN E)
      have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → EC.Job E) (q7 : Rep q5 (job E) q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q6
        (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => EC.Job.d ρ.2) _ (fixed ℕ) _ q8 (@Transfer.tr_std q5 Type ℕ) :); (Transfer.doneBase q5 _ q9 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type (EC.Job E)) q10 :)
      have q18 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (depthN E)) (primeLog E)
      have q26 := fun (q19 : ShelfModel.Stage) => have q24 := (fun (q20 : ShelfModel.Sample → EC.Job E) (q21 : Rep q19 (job E) q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q20
        (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.k) _ (fixed ℕ) _ q22 (@Transfer.tr_std q19 Type ℕ) :); (Transfer.doneBase q19 _ q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type (EC.Job E)) q24 :)
      have q40 := fun (q1 : ShelfModel.Stage) => have q31 := (@Transfer.tr_std q1 ℝ (Nat.cast (EC.Base.ℓ E.toBase)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (primeBase E) _ (fun i => Nat.cast
        (EC.Base.ℓ E.toBase)) (@Transfer.Prog.models_empty q1) q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (primeBase E)) _ q32 :); have q38 := (fun (q2 : ShelfModel.Sample → EC.Job E) (q3 : Rep q1 (job E) q2) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => EC.Job.d (q2 i)) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (master E) _
        (fun i => Nat.cast (EC.Job.d (q2 i))) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q15) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (master E)) _ q16 :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q13 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (depthN E) _ (fun i => (q2 i).k) (@Transfer.Prog.models_empty q1) q27 :);
        have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (depthN E)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (depthN E)) _ (fun i => Nat.cast (q2 i).k)
        (@Transfer.Prog.models_empty q1) q29 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (primeLog E) _ (fun i => Real.log (Nat.cast (EC.Base.ℓ E.toBase))) q30 q33 :); have q35 := (Transfer.tr_eq _ _ (hlog
        (master E)) _ _ _ q17 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q34) :); have q37 := (Transfer.finish _ _ q35 (fun (q36 : ShelfModel.Sample) => q0 (q2 q36)) :); (Transfer.doneBase q1 _ q37 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q38 :)
      exact Transfer.doneClose _ _ q40); intro capture)
  simp [EC.Job.d, Real.log_pow]

theorem master_size :
    0 < master E ∧ 1 ≺ₐ[expJ 6] master E ∧ 1 ≺ₐ[master E] expJ 8 := by
  refine ⟨master_pos E, log_gap_lt (by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := fun (q1 : ¬0 < expJ 6) => q1 (@And.left _ _ (@expJ_large _))
                                        exact Classical.byContradiction q2)) (master_pos E) ?_ ?_ ?_,
    log_gap_lt (master_pos E) (by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := fun (q1 : ¬0 < expJ 8) => q1 (@And.left _ _ (@expJ_large _))
                                   exact Classical.byContradiction q2)) ?_ ?_ ?_⟩ <;>
    simp only [log_master, log_expJ, Nat.reduceAdd] <;> (first
                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                            let q3 := J ^ 7
                                                            let q4 := J ^ 8 * primeLog E
                                                            have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                            let q8 := Tropic.Step.one q7
                                                            have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                                            let q11 := Tropic.Step.two q7
                                                            let q12 := Q 200
                                                            have q13 := Tropic.spot_intro q7 (({ base := 29, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q12) fun h => J ^ 8)) (Tropic.fork q7 4
                                                              (Tropic.fork q7 3 (fun h => primeLog E) fun h => q4) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Op.sub q7 q8 (primeLog E))) } : (Tropic.Basis q7)) :) 0 q8 29 rfl rfl
                                                            have q14 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.ofOne _ _ _ q13)
                                                            have q19 := fun (q15 : Tropic.Good q7 false false q12) => have q16 := (Tropic.Step.of_zero q7 q3 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 q12 q3 6 rfl) q15) :);
                                                              have q17 := (Iff.mp (Tropic.Step.pow_odd q7 q12 q3 3 rfl true) q16 :);
                                                              (@Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (@And.left _ _ (@Q_large _)) q17 :)
                                                            have q20 := Tropic.spot_intro q7 (({ base := 29, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q12) fun h => J ^ 8)) (Tropic.fork q7 4
                                                              (Tropic.fork q7 3 (fun h => primeLog E) fun h => q4) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Op.sub q7 q8 (primeLog E))) } : (Tropic.Basis q7)) :) 1 q12 29 rfl rfl
                                                            have q21 := Tropic.spot_intro q7 (({ base := 29, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q12) fun h => J ^ 8)) (Tropic.fork q7 4
                                                              (Tropic.fork q7 3 (fun h => primeLog E) fun h => q4) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Op.sub q7 q8 (primeLog E))) } : (Tropic.Basis q7)) :) 2 (J ^ 8 :) 29 rfl rfl
                                                            have q22 := Tropic.Mag.ofPow _ _ _ _ q20 _ _ q21 _ (@Eq.refl (Obj.El (fixed ℝ)) (J ^ 8 :)) q19
                                                            have q23 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q22)
                                                            have q28 := fun (q24 : (Tropic.Good q7 false false (J ^ 8) :)) => have q25 := (Tropic.Step.of_zero q7 q3 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 q12 q3 6 rfl)
                                                              (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q12 _ 7 (@Eq.refl (Obj.El (fixed ℝ)) (J ^ 8 :))) q24)) :); have q26 := (Iff.mp (Tropic.Step.pow_odd q7 q12 q3 3 rfl true) q25 :);
                                                              (@Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (@And.left _ _ (@Q_large _)) q26 :)
                                                            have q30 := Tropic.spot_intro q7 (({ base := 29, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q12) fun h => J ^ 8)) (Tropic.fork q7 4
                                                              (Tropic.fork q7 3 (fun h => primeLog E) fun h => q4) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Op.sub q7 q8 (primeLog E))) } : (Tropic.Basis q7)) :) 6 (Tropic.Op.sub q7 q8
                                                              (primeLog E)) 29 rfl rfl
                                                            have q31 := @Iff.mp (1 ≤ primeLog E) (Tropic.Good q7 true true (Tropic.Op.sub q7 q8 (primeLog E))) (Tropic.Op.leSub q7 q8 (primeLog E)) (And.left (primeLog_size E))
                                                            have q32 := Tropic.spot_intro q7 (({ base := 29, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q12) fun h => J ^ 8)) (Tropic.fork q7 4
                                                              (Tropic.fork q7 3 (fun h => primeLog E) fun h => q4) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Op.sub q7 q8 (primeLog E))) } : (Tropic.Basis q7)) :) 3
                                                              (primeLog E) 29 rfl rfl
                                                            have q36 := fun (q29 : ¬Tropic.Promo q7 true q8 (primeLog E)) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))
                                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q30 q31) :);
                                                              have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ q8 _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 6 _ 29 rfl rfl) _ _
                                                              (@Tropic.spot_intro q7 _ 3 _ 29 rfl rfl) q8 _ q13 (@Tropic.Op.subRow q7 q8 _))) _ q33 :);
                                                              (Tropic.Lin.finish q7 (({ base := 29, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q12) fun h => J ^ 8)) (Tropic.fork q7 4
                                                                 (Tropic.fork q7 3 (fun h => primeLog E) fun h => q4) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Op.sub q7 q8 (primeLog E))) } : (Tropic.Basis q7)) :) true q8 true
                                                                 (Tropic.Pack.spot (Nat.pow 29 0)) q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 3)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 29 6))))) q34 0 (@Tropic.checked q7 _ _ 29 rfl rfl) (Tropic.Step.pos_one q7) :)
                                                            have q37 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36)
                                                            have q38 := Tropic.Step.prod_nz q7 (J ^ 8 :) (primeLog E) q4 rfl q28 (Tropic.Step.cmp_link _ q11 _ _ q37 q10)
                                                            have q39 := Tropic.Mag.ofMul _ _ _ _ q21 _ _ (@Tropic.spot_intro q7 _ 3 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 q4 29 rfl rfl) rfl q38
                                                            have q40 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q39)
                                                            have q41 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q14 2) _ (Tropic.Mag.plus _ _ _ _ q23 _ q40)
                                                            have q44 := Tropic.spot_intro q7 (({ base := 29, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q12) fun h => J ^ 8)) (Tropic.fork q7 4
                                                              (Tropic.fork q7 3 (fun h => primeLog E) fun h => q4) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Op.sub q7 q8 (primeLog E))) } : (Tropic.Basis q7)) :) 4 q4 29 rfl rfl
                                                            have q45 := Tropic.spot_intro q7 (({ base := 29, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q12) fun h => J ^ 8)) (Tropic.fork q7 4
                                                              (Tropic.fork q7 3 (fun h => primeLog E) fun h => q4) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Op.sub q7 q8 (primeLog E))) } : (Tropic.Basis q7)) :) 5 q3 29 rfl rfl
                                                            have q49 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q12 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                            have q50 := Tropic.checked q7 (({ base := 29, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q12) fun h => J ^ 8)) (Tropic.fork q7 4
                                                              (Tropic.fork q7 3 (fun h => primeLog E) fun h => q4) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Op.sub q7 q8 (primeLog E))) } : (Tropic.Basis q7)) :) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                              (Nat.pow 29 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 8) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 7) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))))) 29 rfl rfl
                                                            have q52 := fun (q1 : ¬Much 2 q3 q4) => have q43 := (fun (q42 : ¬Tropic.Cmp q7 q11 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q42) :);
                                                              have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ q45 (Classical.byContradiction q43) q38 (Tropic.Mag.rootMark q7 q11) :); have q47 := (Tropic.Mag.plus _ _ _ _ q46 _
                                                              (@Tropic.Mag.weak q7 _ q11 q11 q8 _ q13 _ _ q32 q37 q10 (Tropic.Mag.rootMark q7 q11)) :); have q48 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q11 _
                                                              (@Tropic.Mag.ofPow q7 _ q12 _ q20 q3 _ (@Tropic.spot_intro q7 _ 5 q3 29 rfl rfl) 7 rfl q19)) _ q47 :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q20 q49 q10 _
                                                              (Tropic.Mag.plus _ _ _ _ q41 _ q48) q50 :); (Tropic.Mag.finish _ _ q51 :)
                                                            exact Classical.byContradiction q52)
                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 := J ^ 8 * primeLog E
                                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                            let q6 := Tropic.Step.one q5
                                                            have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6 (primeLog E)) (Tropic.fork q5 1 (fun h => primeLog E) fun h => q6) }) 0
                                                              (Tropic.Op.sub q5 q6 (primeLog E)) 7 rfl rfl
                                                            have q8 := @Iff.mp (1 ≤ primeLog E) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 (primeLog E))) (Tropic.Op.leSub q5 q6 (primeLog E)) (And.left (primeLog_size E))
                                                            have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6 (primeLog E)) (Tropic.fork q5 1 (fun h => primeLog E) fun h => q6) }) 1
                                                              (primeLog E) 7 rfl rfl
                                                            have q13 := fun (q3 : ¬Tropic.Promo q5 true q6 (primeLog E)) => have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
                                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q9 q3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q7 q8) :); have q11 := (Tropic.Lin.plus _ _ _ _ _
                                                              (@Tropic.Lin.ofZero q5 _ _ q6 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) q6 _
                                                              (@Tropic.spot_intro q5 _ 2 q6 7 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _ q10 :);
                                                              (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 2 q6 7 rfl rfl) _ q11 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                            have q18 := fun (q15 : (Tropic.Good q5 false false (J ^ 8) :)) => have q16 := (Tropic.Step.of_zero q5 (Q 200) true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ _ 7 rfl) q15) :);
                                                              (@Iff.mp (0 < Q 200) (¬Tropic.Good q5 true true (Q 200)) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (Q 200)) (@And.left _ _ (@Q_large _)) q16 :)
                                                            have q19 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q13)
                                                            have q22 := fun (q20 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q20)
                                                            have q23 := Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q19 q22
                                                            have q31 := fun (q1 : ¬0 < q2) => have q26 := (fun (q25 : ¬Tropic.Good q5 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ q2) q25) :); have q29 := (fun
                                                              (q14 : Tropic.Good q5 true false (primeLog E)) => have q24 := (Tropic.Step.prod_sign q5 (J ^ 8 :) (primeLog E) q2 rfl false false (Tropic.Step.pow_even q5 (Q 200)
                                                              (J ^ 8 :) 4 rfl) q14 :); have q27 := (Tropic.Step.sign_zero _ _ q24 (Classical.byContradiction q26) :); (Tropic.Step.prod_nz q5 (J ^ 8 :) (primeLog E) q2 rfl q18 q23 q27 :) :);
                                                              (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q13) (Tropic.Step.sign_cover _ _ q29) :)
                                                            exact Classical.byContradiction q31)
                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                            let q3 := J ^ 8 * primeLog E
                                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                            let q7 := Tropic.Step.one q6
                                                            have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                            let q10 := Tropic.Step.two q6
                                                            let q11 := Q 200
                                                            have q12 := Tropic.spot_intro q6 (({ base := 41, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => J ^ 8)) (Tropic.fork q6 3
                                                              (fun h => primeLog E) (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Op.sub q6 q7 (primeLog E))) } : (Tropic.Basis q6)) :) 0 q7 41 rfl rfl
                                                            have q13 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.ofOne _ _ _ q12)
                                                            have q16 := fun (q14 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _
                                                              (@Q_large _)) (Tropic.Step.of_zero q6 q11 true q14)
                                                            have q17 := Tropic.spot_intro q6 (({ base := 41, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => J ^ 8)) (Tropic.fork q6 3
                                                              (fun h => primeLog E) (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Op.sub q6 q7 (primeLog E))) } : (Tropic.Basis q6)) :) 1 q11 41 rfl rfl
                                                            have q18 := Tropic.spot_intro q6 (({ base := 41, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => J ^ 8)) (Tropic.fork q6 3
                                                              (fun h => primeLog E) (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Op.sub q6 q7 (primeLog E))) } : (Tropic.Basis q6)) :) 2 (J ^ 8 :) 41 rfl rfl
                                                            have q19 := Tropic.Mag.ofPow _ _ _ _ q17 _ _ q18 _ (@Eq.refl (Obj.El (fixed ℝ)) (J ^ 8 :)) q16
                                                            have q20 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q19)
                                                            have q24 := fun (q21 : (Tropic.Good q6 false false (J ^ 8) :)) => have q22 := (Tropic.Step.of_zero q6 q11 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q11 _ 7 (@Eq.refl (Obj.El
                                                              (fixed ℝ)) (J ^ 8 :))) q21) :); (@Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _)) q22 :)
                                                            have q26 := Tropic.spot_intro q6 (({ base := 41, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => J ^ 8)) (Tropic.fork q6 3
                                                              (fun h => primeLog E) (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Op.sub q6 q7 (primeLog E))) } : (Tropic.Basis q6)) :) 5 (Tropic.Op.sub q6 q7 (primeLog E)) 41 rfl rfl
                                                            have q27 := @Iff.mp (1 ≤ primeLog E) (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 (primeLog E))) (Tropic.Op.leSub q6 q7 (primeLog E)) (And.left (primeLog_size E))
                                                            have q28 := Tropic.spot_intro q6 (({ base := 41, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => J ^ 8)) (Tropic.fork q6 3
                                                              (fun h => primeLog E) (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Op.sub q6 q7 (primeLog E))) } : (Tropic.Basis q6)) :) 3 (primeLog E) 41 rfl rfl
                                                            have q32 := fun (q25 : ¬Tropic.Promo q6 true q7 (primeLog E)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))
                                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q28 q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q26 q27) :);
                                                              have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q7 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 5 _ 41 rfl rfl) _ _
                                                              (@Tropic.spot_intro q6 _ 3 _ 41 rfl rfl) q7 _ q12 (@Tropic.Op.subRow q6 q7 _))) _ q29 :);
                                                              (Tropic.Lin.finish q6 (({ base := 41, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => J ^ 8)) (Tropic.fork q6 3 (fun h =>
                                                                 primeLog E) (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Op.sub q6 q7 (primeLog E))) } : (Tropic.Basis q6)) :) true q7 true (Tropic.Pack.spot (Nat.pow 41 0)) q12
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))))) q30 0
                                                                 (@Tropic.checked q6 _ _ 41 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                            have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
                                                            have q34 := Tropic.Step.prod_nz q6 (J ^ 8 :) (primeLog E) q3 rfl q24 (Tropic.Step.cmp_link _ q10 _ _ q33 q9)
                                                            have q35 := Tropic.Mag.ofMul _ _ _ _ q18 _ _ (@Tropic.spot_intro q6 _ 3 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 q3 41 rfl rfl) rfl q34
                                                            have q36 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q35)
                                                            have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q13 8) _ (Tropic.Mag.plus _ _ _ _ q20 _ q36)
                                                            have q41 := Tropic.Mag.strong _ _ q10 _ _ _ q12 _ _ q17 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q9
                                                            have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q41 7) _ (@Tropic.Mag.weak q6 _ q10 q10 q7 _ q12 _ _ q28 q33 q9 (Tropic.Mag.rootMark q6 q10))
                                                            have q44 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q11 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                            have q45 := Tropic.checked q6 (({ base := 41, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => J ^ 8)) (Tropic.fork q6 3 (fun h =>
                                                              primeLog E) (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Op.sub q6 q7 (primeLog E))) } : (Tropic.Basis q6)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 0)) 8)
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 1)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))))
                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 41 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))) (Tropic.Pack.plus
                                                              (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) 7) (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 41 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))))))) 41 rfl rfl
                                                            have q47 := fun (q1 : ¬Much 2 1 q3) => have q39 := (fun (q38 : ¬Tropic.Cmp q6 q10 q3 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _
                                                              (@Tropic.spot_intro q6 _ 4 q3 41 rfl rfl) _ _ q12 (Classical.byContradiction q39) q34 (Tropic.Mag.rootMark q6 q10) :); have q43 := (Tropic.Mag.plus _ _ _ _ q37 _
                                                              (Tropic.Mag.plus _ _ _ _ q40 _ q42) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q17 q44 q9 _ q43 q45 :); (Tropic.Mag.finish _ _ q46 :)
                                                            exact Classical.byContradiction q47)
                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                            let q3 := J ^ 9
                                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                            let q8 := Tropic.Step.two q6
                                                            let q11 := Q 200
                                                            have q13 := fun (q10 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _
                                                              (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.pow_odd q6 q11 q3 4 rfl _) (@Tropic.Step.of_zero q6 q3 _ q10))
                                                            have q21 := fun (q17 : Tropic.Good q6 false false q11) => have q18 := (Tropic.Step.of_zero q6 q3 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q11 q3 8 rfl) q17) :);
                                                              have q19 := (Iff.mp (Tropic.Step.pow_odd q6 q11 q3 4 rfl true) q18 :);
                                                              (@Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _)) q19 :)
                                                            have q22 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q11) fun h => q3))
                                                                                                   (Tropic.fork q6 3 (fun h => J ^ 8) (Tropic.fork q6 4 (fun h => primeLog E) fun h =>
                                                              J ^ 8 * primeLog E)) } : (Tropic.Basis q6)) :) 1 q11 29 rfl rfl
                                                            have q23 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q11) fun h => q3))
                                                                                                   (Tropic.fork q6 3 (fun h => J ^ 8) (Tropic.fork q6 4 (fun h => primeLog E) fun h =>
                                                              J ^ 8 * primeLog E)) } : (Tropic.Basis q6)) :) 2 q3 29 rfl rfl
                                                            have q24 := Tropic.Mag.ofPow _ _ _ _ q22 _ _ q23 _ (@Eq.refl (Obj.El (fixed ℝ)) q3) q21
                                                            have q25 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q24)
                                                            have q26 := Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.ofUnit q6 _ q8 _ (@Tropic.Mag.ofPow q6 _ q11 _ q22 _ _ (@Tropic.spot_intro q6 _ 3 _ 29 rfl rfl) 8 rfl q21))
                                                            have q27 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q11) fun h => q3))
                                                                                                   (Tropic.fork q6 3 (fun h => J ^ 8) (Tropic.fork q6 4 (fun h => primeLog E) fun h => J ^ 8 * primeLog E)) } : (Tropic.Basis q6)) :) 3
                                                              (J ^ 8 :) 29 rfl rfl
                                                            have q28 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q11) fun h => q3))
                                                                                                   (Tropic.fork q6 3 (fun h => J ^ 8) (Tropic.fork q6 4 (fun h => primeLog E) fun h => J ^ 8 * primeLog E)) } : (Tropic.Basis q6)) :) 4
                                                              (primeLog E) 29 rfl rfl
                                                            have q29 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q11) fun h => q3))
                                                                                                   (Tropic.fork q6 3 (fun h => J ^ 8) (Tropic.fork q6 4 (fun h => primeLog E) fun h => J ^ 8 * primeLog E)) } : (Tropic.Basis q6)) :) 5
                                                              (J ^ 8 * primeLog E :) 29 rfl rfl
                                                            have q30 := @Eq.refl (Obj.El (fixed ℝ)) (J ^ 8 * primeLog E :)
                                                            have q35 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q11) fun h => q3))
                                                                                                   (Tropic.fork q6 3 (fun h => J ^ 8) (Tropic.fork q6 4 (fun h => primeLog E) fun h => J ^ 8 * primeLog E)) } : (Tropic.Basis q6)) :) 0
                                                              (Tropic.Step.one q6) 29 rfl rfl
                                                            have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q8 q11 (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                            have q37 := Tropic.checked q6 (({ base := 29, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q11) fun h => q3))
                                                                                                (Tropic.fork q6 3 (fun h => J ^ 8) (Tropic.fork q6 4 (fun h => primeLog E) fun h => J ^ 8 * primeLog E)) } : (Tropic.Basis q6)) :)
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                              (Tropic.Pack.spot (Nat.pow 29 1)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))))) 29 rfl rfl
                                                            have q39 := fun (q1 : (¬Much 2 (J ^ 8 * primeLog E) q3 :)) => have q9 := (fun (q7 : (¬Tropic.Cmp q6 q8 q3 (J ^ 8 * primeLog E) :)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q7) :);
                                                              have q15 := (fun (q4 : Tropic.Good q6 false false (primeLog E)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q9) q13 (@Tropic.Step.prod_right q6 _ _ _ rfl q4) :);
                                                              have q16 := (Tropic.Step.cmp_link q6 q8 (primeLog E) (Tropic.Step.one q6) (And.right (primeLog_size E)) q15 :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                                                              (Classical.byContradiction q9) q13 :); have q32 := (Tropic.Mag.ofMul _ _ _ _ q27 _ _ q28 _ _ q29 q30 q31 :); have q33 := (Tropic.Mag.plus _ _ _ _
                                                              (@Tropic.Mag.weak q6 _ q8 q8 q3 _ q23 _ _ q29 (Classical.byContradiction q9) q13 (@Tropic.Mag.rootMark q6 q8)) _ (@Tropic.Mag.weak q6 _ q8 q8 _ _ q28 _ _
                                                              (@Tropic.spot_intro q6 _ 0 _ 29 rfl rfl) (And.right (primeLog_size E)) q15 (@Tropic.Mag.rootMark q6 q8)) :); have q34 := (Tropic.Mag.plus _ _ _ _
                                                              (Tropic.Mag.ofUnit _ _ q8 _ q32) _ q33 :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ q22 q36 q16 _ (Tropic.Mag.plus _ _ _ _ q26 _ q34) q37 :);
                                                              (Tropic.Mag.finish _ _ q38 :)
                                                            exact Classical.byContradiction q39)
                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 := J ^ 9
                                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                            let q5 := Tropic.Step.zero q4
                                                            have q8 := fun (q6 : Tropic.Good q4 true true q2) => @Iff.mp (0 < Q 200) (¬Tropic.Good q4 true true (Q 200)) (Tropic.Op.ltNot q4 q5 (Q 200)) (@And.left _ _ (@Q_large _))
                                                              (@Iff.mp _ _ (@Tropic.Step.pow_odd q4 _ q2 4 rfl _) q6)
                                                            have q9 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q5 q2) q8
                                                            exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q9))
                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                            let q3 := J ^ 9
                                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                            let q7 := Tropic.Step.two q6
                                                            let q10 := Q 200
                                                            have q12 := fun (q9 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (@And.left _ _
                                                              (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.pow_odd q6 q10 q3 4 rfl _) (@Tropic.Step.of_zero q6 q3 _ q9))
                                                            have q14 := Tropic.spot_intro q6 ({ base := 39, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q10) fun h => q3) }) 0
                                                              (Tropic.Step.one q6) 39 rfl rfl
                                                            have q15 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.ofOne _ _ _ q14)
                                                            have q20 := fun (q16 : Tropic.Good q6 false false q10) => have q17 := (Tropic.Step.of_zero q6 q3 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q10 q3 8 rfl) q16) :);
                                                              have q18 := (Iff.mp (Tropic.Step.pow_odd q6 q10 q3 4 rfl true) q17 :);
                                                              (@Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (@And.left _ _ (@Q_large _)) q18 :)
                                                            have q21 := Tropic.spot_intro q6 ({ base := 39, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q10) fun h => q3) }) 1 q10 39 rfl rfl
                                                            have q22 := Tropic.spot_intro q6 ({ base := 39, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q10) fun h => q3) }) 2 q3 39 rfl rfl
                                                            have q23 := Tropic.Mag.ofPow _ _ _ _ q21 _ _ q22 _ (@Eq.refl (Obj.El (fixed ℝ)) q3) q20
                                                            have q24 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q23)
                                                            have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q15 8) _ q24
                                                            have q28 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q10 (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                            have q29 := Tropic.checked q6 ({ base := 39, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q10) fun h => q3) }) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                              (Nat.pow 39 0)) 8) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 1)) 9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) 8)))) 39 rfl rfl
                                                            have q31 := fun (q1 : ¬Much 2 1 q3) => have q8 := (fun (q4 : ¬Tropic.Cmp q6 q7 q3 (Tropic.Step.one q6)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q4) :);
                                                              have q13 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q8) q12 :); have q26 := (Tropic.Mag.strong _ _ q7 _ _ _ q14 _ _ q21 (@Iff.mp _ _ (@Iff.refl _)
                                                              (@And.right _ _ (@Q_large _))) q13 :); have q27 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q7 q7 q3 _ q22 _ _ q14 (Classical.byContradiction q8) q12
                                                              (@Tropic.Mag.rootMark q6 q7)) _ (Tropic.Mag.times _ _ _ _ q26 8) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q21 q28 q13 _
                                                              (Tropic.Mag.plus _ _ _ _ q25 _ q27) q29 :); (Tropic.Mag.finish _ _ q30 :)
                                                            exact Classical.byContradiction q31))

example : pencilWidth < master E := by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := master E
                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                        let q5 := expJ 6
                                        let q6 := Tropic.Step.one q4
                                        have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@master_size E)))
                                        have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                        let q11 := Q 1000000000
                                        let q12 := expU 1000000
                                        have q13 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q11) (Q 1000000000000)) q12)
                                        have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                        have q15 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11)
                                                                              (Tropic.fork q4 3 (fun h => q11) fun h => Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000))
                                          (Tropic.fork q4 6 (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8 (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q2 q11))) }) 2
                                          (Tropic.Step.cost q4 q11) 9 rfl rfl
                                        have q16 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q14)
                                        have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 9 rfl rfl))) _ q16
                                        let q19 := Tropic.Step.zero q4
                                        have q21 := fun (q18 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 q19 q11) (@And.left _ _ (@Q_large _))
                                          (Tropic.Step.of_zero q4 q11 true q18)
                                        let q22 := Tropic.Step.two q4
                                        have q23 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11)
                                                                              (Tropic.fork q4 3 (fun h => q11) fun h => Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000))
                                          (Tropic.fork q4 6 (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8 (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h =>
                                          Tropic.Op.sub q4 q2 q11))) }) 3 q11 9 rfl rfl
                                        have q24 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q11) (Q 1000000000000)) q12)
                                        have q25 := Tropic.Mag.weak _ _ _ q22 _ _ q23 _ _ q15 (Tropic.Step.cost_lb q4 q11) q21 q24
                                        have q31 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11)
                                                                              (Tropic.fork q4 3 (fun h => q11) fun h => Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000))
                                          (Tropic.fork q4 6 (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8 (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q2 q11))) }) 10
                                          (Tropic.Op.sub q4 q2 q11) 9 rfl rfl
                                        have q38 := fun (q36 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q19 q2) (@And.left _ _ (@master_size E))
                                          (Tropic.Step.of_zero q4 q2 true q36)
                                        have q41 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11)
                                                                              (Tropic.fork q4 3 (fun h => q11) fun h => Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000))
                                          (Tropic.fork q4 6 (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8 (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h =>
                                          Tropic.Op.sub q4 q2 q11))) }) 0 q6 9 rfl rfl
                                        have q42 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11)
                                                                              (Tropic.fork q4 3 (fun h => q11) fun h => Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000))
                                          (Tropic.fork q4 6 (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8 (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h =>
                                          Tropic.Op.sub q4 q2 q11))) }) 1 q2 9 rfl rfl
                                        have q43 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11)
                                                                           (Tropic.fork q4 3 (fun h => q11) fun h => Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) (Tropic.fork q4 6
                                          (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8 (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q2 q11))) }) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                        have q45 := @Nat.le_of_ble_eq_true (Nat.succ 1000000000) 1000000000000 rfl
                                        have q46 := @Iff.mp _ (¬Tropic.Cmp q4 q11 (Q 1000000000000) q6) (@Iff.refl _) (Q_gap q45)
                                        have q47 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11)
                                                                              (Tropic.fork q4 3 (fun h => q11) fun h => Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000))
                                          (Tropic.fork q4 6 (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8 (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q2 q11))) }) 4
                                          (Q 1000000000000) 9 rfl rfl
                                        have q48 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11)
                                                                              (Tropic.fork q4 3 (fun h => q11) fun h => Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000))
                                          (Tropic.fork q4 6 (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8 (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q2 q11))) }) 5
                                          (Tropic.Step.cost q4 (Q 1000000000000)) 9 rfl rfl
                                        have q49 := Tropic.Mag.weak _ _ _ q22 _ _ q47 _ _ q48 (Tropic.Step.cost_lb q4 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q46) q24
                                        have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13))) _ q49
                                        have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q41)) _ q50
                                        have q52 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11)
                                                                           (Tropic.fork q4 3 (fun h => q11) fun h => Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) (Tropic.fork q4 6
                                          (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8 (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q2 q11))) }) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                                        have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q47 q46 q10 _ q51 q52
                                        have q56 := fun (q54 : Tropic.Good q4 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 q19 q12) (@And.left _ _ (@expU_large _))
                                          (Tropic.Step.of_zero q4 q12 true q54)
                                        have q57 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11)
                                                                              (Tropic.fork q4 3 (fun h => q11) fun h => Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000))
                                          (Tropic.fork q4 6 (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8 (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h =>
                                          Tropic.Op.sub q4 q2 q11))) }) 6 q12 9 rfl rfl
                                        have q58 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11)
                                                                              (Tropic.fork q4 3 (fun h => q11) fun h => Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000))
                                          (Tropic.fork q4 6 (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8 (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q2 q11))) }) 7
                                          (Tropic.Step.cost q4 q12) 9 rfl rfl
                                        have q59 := Tropic.Mag.weak _ _ _ q22 _ _ q57 _ _ q58 (Tropic.Step.cost_lb q4 q12) q56 q24
                                        have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q12 _ (@Tropic.spot_intro q4 _ 7 _ 9 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q12 q13)) _ q59
                                        have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q41)) _ q60
                                        have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ (@Tropic.spot_intro q4 _ 6 q12 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@expU_large _))) q10 _ q61 (@Tropic.checked q4 _ _ 9 rfl rfl)
                                        have q66 := fun (q64 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q19 q5) (@And.left _ _ (@expJ_large _))
                                          (Tropic.Step.of_zero q4 q5 true q64)
                                        have q67 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11)
                                                                              (Tropic.fork q4 3 (fun h => q11) fun h => Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000))
                                          (Tropic.fork q4 6 (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8 (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h =>
                                          Tropic.Op.sub q4 q2 q11))) }) 8 q5 9 rfl rfl
                                        have q68 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11)
                                                                              (Tropic.fork q4 3 (fun h => q11) fun h => Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000))
                                          (Tropic.fork q4 6 (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8 (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q2 q11))) }) 9
                                          (Tropic.Step.cost q4 q5) 9 rfl rfl
                                        have q69 := Tropic.Mag.weak _ _ _ q22 _ _ q67 _ _ q68 (Tropic.Step.cost_lb q4 q5) q66 q24
                                        have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q5 _ (@Tropic.spot_intro q4 _ 9 _ 9 rfl rfl) (@Tropic.Mag.leftMark q4 _ q5 q11 q14)) _ q69
                                        have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q41)) _ q70
                                        have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ (@Tropic.spot_intro q4 _ 8 q5 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@expJ_large _))) q10 _ q71 (@Tropic.checked q4 _ _ 9 rfl rfl)
                                        have q74 := fun (q1 : ¬pencilWidth < q2) => have q29 := (fun (q27 : ¬Tropic.Op.le q4 q2 q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 q11 q2) q27) :); have q30 := (@Iff.mp _ (Tropic.Good q4 true true
                                          (Tropic.Op.sub q4 q2 q11)) (Tropic.Op.leSub q4 q2 q11) (Classical.byContradiction q29) :); have q35 := (fun (q26 : ¬Tropic.Cmp q4 q22 q2 q11) => have q32 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q23 q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10)))
                                          (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q31 q30) :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q2 _ (@Tropic.Lin.radd q4 _ _ _
                                          (@Tropic.spot_intro q4 _ 10 _ 9 rfl rfl) q11 _ q23 q2 _ (@Tropic.spot_intro q4 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q4 q2 q11))) _ q32 :); (Tropic.Lin.finish q4
                                          ({ base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 3 (fun h => q11) fun h =>
                                               Q 1000000000000))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) (Tropic.fork q4 6 (fun h => q12) fun h => Tropic.Step.cost q4 q12)) (Tropic.fork q4 8
                                          (fun h => q5) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q2 q11))) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q4 _ 1 q2 9 rfl rfl)
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 10)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))))) q33 0 (@Tropic.checked q4 _ _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q19 q2)
                                          (@And.left _ _ (@master_size E))) :) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q2 9 rfl rfl) _ _ q23 (Classical.byContradiction q35) q38 q24 :);
                                          have q40 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q25 _ q39) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q42 q7 q10 _ q40 q43 :);
                                          have q63 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q53) q62 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q72) :)
                                        exact Classical.byContradiction q74)
example : (master E)^4 < expJ 8 := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := master E
                                       let q3 := q2 ^ 4
                                       let q4 := expJ 8
                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                       let q7 := Tropic.Step.one q6
                                       have q8 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q4 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@master_size E)))
                                       have q11 := fun (q9 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
                                       have q14 := fun (q12 : Tropic.Good q6 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) (@And.left _ _ (@master_size E))
                                         (Tropic.Step.of_zero q6 q2 true q12)
                                       have q15 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4
                                         (fun h => Tropic.Step.cost q6 q2) fun h => Tropic.Op.sub q6 q4 q3)) }) 2 q2 23 rfl rfl
                                       have q16 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4
                                         (fun h => Tropic.Step.cost q6 q2) fun h => Tropic.Op.sub q6 q4 q3)) }) 3 q3 23 rfl rfl
                                       have q17 := Tropic.Mag.ofPow _ _ _ _ q15 _ _ q16 _ (@Eq.refl (Obj.El (fixed ℝ)) q3) q14
                                       have q18 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4
                                         (fun h => Tropic.Step.cost q6 q2) fun h => Tropic.Op.sub q6 q4 q3)) }) 0 q7 23 rfl rfl
                                       have q19 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofOne _ _ _ q18)
                                       have q20 := Tropic.Mag.ofUnit _ _ q2 _ q17
                                       have q26 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4
                                         (fun h => Tropic.Step.cost q6 q2) fun h => Tropic.Op.sub q6 q4 q3)) }) 5 (Tropic.Op.sub q6 q4 q3) 23 rfl rfl
                                       have q31 := expJ_gap _ _ (@Nat.le_of_ble_eq_true (Nat.succ 6) 8 rfl)
                                       have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (expJ 6) q4 q7) (@Iff.refl _) q31
                                       have q37 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4
                                         (fun h => Tropic.Step.cost q6 q2) fun h => Tropic.Op.sub q6 q4 q3)) }) 1 q4 23 rfl rfl
                                       have q38 := Tropic.checked q6 ({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4
                                         (fun h => Tropic.Step.cost q6 q2) fun h => Tropic.Op.sub q6 q4 q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))))
                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 23 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))))) 23 rfl rfl
                                       have q40 := fun (q1 : ¬q3 < q4) => have q24 := (fun (q22 : ¬Tropic.Op.le q6 q4 q3) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 q3 q4) q22) :); have q25 := (@Iff.mp _ (Tropic.Good q6 true true
                                         (Tropic.Op.sub q6 q4 q3)) (Tropic.Op.leSub q6 q4 q3) (Classical.byContradiction q24) :); have q30 := (fun (q21 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q4 q3) => have q27 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))
                                         (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q26 q25) :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q4 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 5 _ 23 rfl rfl) q3 _ q16 q4 _
                                         (@Tropic.spot_intro q6 _ 1 q4 23 rfl rfl) (@Tropic.Op.subRow q6 q4 q3))) _ q27 :); (Tropic.Lin.finish q6
                                         ({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4 (fun h =>
                                         Tropic.Step.cost q6 q2) fun h => Tropic.Op.sub q6 q4 q3)) }) true q4 true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro q6 _ 1 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) q28 0 (@Tropic.checked q6 _ _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q4) (@And.left _ _ (@expJ_large _))) :) :);
                                         have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q4 23 rfl rfl) _ _ q16 (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q6 q2) :);
                                         have q34 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ q2 _ (@Tropic.Mag.weak q6 _ q2 _ q2 _ q15 _ _ (@Tropic.spot_intro q6 _ 4 _ 23 rfl rfl) (@Tropic.Step.cost_lb q6 q2) q14
                                         (@Tropic.Mag.twoMark q6 q2)) 4) _ q33 :); have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ q2 _ (@Tropic.Mag.marked q6 _ q2 q2 _ (@Tropic.spot_intro q6 _ 4 _ 23 rfl rfl)
                                         (@Tropic.Mag.rootMark q6 q2)) 4) _ q34 :); have q36 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q19 _ q20) _ q35 :);
                                         have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q37 q8 q11 _ q36 q38 :); (Tropic.Mag.finish _ _ q39 :)
                                       exact Classical.byContradiction q40)
end OAI.NumberTheory.RankCircuits.Igneous
