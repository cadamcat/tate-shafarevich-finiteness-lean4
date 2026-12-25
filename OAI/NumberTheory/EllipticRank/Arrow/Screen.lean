-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Performance
public import OAI.NumberTheory.EllipticRank.Arrow.Raw
public import OAI.NumberTheory.EllipticRank.FQ.Wire

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

variable (z : Performance)


def volume : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Shape.vol (Scenery.Stereo (delta% ρ.2).toScenery (Production.shard (delta% ρ.2)))) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
  (fixed Production) Transfer.Prog.empty (delta% z.1)) (fixed ℝ) (by
                       (set_option backward.isDefEq.respectTransparency false in
                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.vol (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                          (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                        exact Transfer.doneClose _ _ q8))
def width : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Dial.width (delta% ρ.2).dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) (fixed ℝ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Dial.width ρ.2.dial) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                       exact Transfer.doneClose _ _ q8))
def pad : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) (fixed ℕ) (by
                    (set_option backward.isDefEq.respectTransparency false in
                     have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.pad) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                     exact Transfer.doneClose _ _ q8))
def N : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).dial.N) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) (fixed ℝ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.dial.N) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                   exact Transfer.doneClose _ _ q8))
def s : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).dial.s) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) (fixed ℝ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.dial.s) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                   exact Transfer.doneClose _ _ q8))

/-- Moderate padded volume; enables both registers. -/
class Airy : Prop where
  live : z.G.Mod z.volume

theorem volume_eq : z.volume = z.pad * z.width := by
  (suffices q0 : ∀ (P : Production), Shape.vol (Scenery.Stereo P.toScenery (Production.shard P)) = Nat.cast P.pad * Dial.width P.dial from (by
      set_option backward.isDefEq.respectTransparency false in
      have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q7
        (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.vol (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) _ (fixed ℝ) _ q9 (@Transfer.tr_std q6 Type ℝ) :);
        (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q11 :)
      have q16 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (pad z)) (width z)
      have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Production) (q19 : Rep q17 z.p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q18
        (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.pad) _ (fixed ℕ) _ q20 (@Transfer.tr_std q17 Type ℕ) :); (Transfer.doneBase q17 _ q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Production) q22 :)
      have q36 := fun (q29 : ShelfModel.Stage) => have q34 := (fun (q30 : ShelfModel.Sample → Production) (q31 : Rep q29 z.p q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q30
        (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Dial.width ρ.2.dial) _ (fixed ℝ) _ q32 (@Transfer.tr_std q29 Type ℝ) :); (Transfer.doneBase q29 _ q33 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Production) q34 :)
      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q43 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q13) _ q14 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q14 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (pad z) _ (fun i => (q2 (q4.run i)).pad)
        (@Transfer.Prog.models_empty q4.stage) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (pad z)) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
        (pad z)) _ (fun i => Nat.cast (q2 (q4.run i)).pad) (@Transfer.Prog.models_empty q4.stage) q27 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q14 :); have q38 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (width z) _ (fun i => Dial.width (q2 (q4.run i)).dial) q28 q37 :); have q39 := (Transfer.tr_eq _ _ (volume z) _ _ _ q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q38) :); have q41 := (fun
        (q40 : ShelfModel.Sample) => q0 (q2 (q4.run q40)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q39 q41) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q43 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q45 :)
      exact Transfer.doneClose _ _ q47); intro P); exact P.stage.vol _

theorem N_size :
    0 ≤ z.N ∧ (1 ≺ₐ[z.G.v] z.N) := by
  have : 0 ≤ z.N ∧ z.input.Gbig ^ 10000 ≤ z.N := by
    (suffices q0 : ∀ (P : Production), @And (@LE.le ℝ _ 0 (Nat.cast P.dial.N)) (@LE.le ℝ _ (Nat.cast (Production.frame P).s.G ^ 10000) (Nat.cast P.dial.N)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → Production) (q9 : Rep q7 z.p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q8
          (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.dial.N) _ (fixed ℝ) _ q10 (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q11 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Production) q12 :)
        have q19 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 10000 (FQ.Input.Gbig (input z))
        have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q33 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q15 :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (N z) _ (fun i => Nat.cast (q2 (q4.run i)).dial.N) q6 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
          (frameOf._proof_1 z.p) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q21 :);
          have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.Gbig._proof_1 (input z)) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (FQ.Input.Gbig (input z)) _ (fun i => Nat.cast (Production.frame (q2
          (q4.run i))).s.G) (@Transfer.Prog.models_empty q4.stage) q23 :); have q25 := (@Transfer.Prog.models_empty q4.stage :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) (fixed ℝ) _ (FQ.Input.Gbig (input z) ^ 10000 :) _ ((fun i => Nat.cast (Production.frame (q2 (q4.run i))).s.G ^ 10000 : (ShelfModel.Sample → ℝ)) :) q25 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (N z) _ (fun i => Nat.cast (q2 (q4.run i)).dial.N) q27 q16 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q31 := (fun (q30 : ShelfModel.Sample) => q0 (q2 (q4.run q30)) :);
          have q32 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q18 q29) q31 :); (Transfer.doneBase q4.stage _ q32 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q33 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q35 :)
        exact Transfer.doneClose _ _ q37); intro P)
    exact ⟨by positivity,P.dial.G_N⟩
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.v z.G
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q2 (FQ.Input.Gbig (input z)) q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@FQ.Input.g_size _)))
   have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
   let q10 := FQ.Input.Gbig (input z) ^ 10000
   have q11 := Tropic.spot_intro q4 ({ base := 40005, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => FQ.Input.Gbig (input z)) (Tropic.fork q4 2 (fun h => N z) (Tropic.fork q4 3 (fun h => q10) fun h => Tropic.Op.sub q4 q10
     (N z))) }) 0 q5 40005 rfl rfl
   have q12 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofOne _ _ _ q11)
   have q17 := Tropic.spot_intro q4 ({ base := 40005, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => FQ.Input.Gbig (input z)) (Tropic.fork q4 2 (fun h => N z) (Tropic.fork q4 3 (fun h => q10) fun h => Tropic.Op.sub q4 q10
     (N z))) }) 2 (N z) 40005 rfl rfl
   have q18 := Tropic.spot_intro q4 ({ base := 40005, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => FQ.Input.Gbig (input z)) (Tropic.fork q4 2 (fun h => N z) (Tropic.fork q4 3 (fun h => q10) fun h => Tropic.Op.sub q4 q10
     (N z))) }) 4 (Tropic.Op.sub q4 q10 (N z)) 40005 rfl rfl
   have q19 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q10 (N z))) (Tropic.Op.leSub q4 q10 (N z)) (@And.right _ _ this)
   have q24 := fun (q22 : Tropic.Good q4 true true q10) => Tropic.Step.cmp_z _ _ _ _ q6 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q10 9999 rfl) (@Tropic.Step.sign_zero q4 q10 (@Tropic.Step.pow_even q4 _ q10 5000 rfl) q22))
   have q26 := fun (q16 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q10 (N z)) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40005 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q16) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 40005 4))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q18 q19) :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q10 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 40005 rfl rfl) _ _
     (@Tropic.spot_intro q4 _ 2 _ 40005 rfl rfl) q10 _ (@Tropic.spot_intro q4 _ 3 q10 40005 rfl rfl) (@Tropic.Op.subRow q4 q10 _))) _ q20 :);
     (Tropic.Lin.finish q4 ({ base := 40005, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => FQ.Input.Gbig (input z)) (Tropic.fork q4 2 (fun h => N z) (Tropic.fork q4 3 (fun h => q10) fun h => Tropic.Op.sub q4 q10
        (N z))) }) true q10 true (Tropic.Pack.spot (Nat.pow 40005 3)) (@Tropic.spot_intro q4 _ 3 q10 40005 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40005 4)) (Tropic.Pack.spot
        (Nat.pow 40005 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40005 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40005 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40005 4))))) q21 0
        (@Tropic.checked q4 _ _ 40005 rfl rfl) q24 :)
   have q29 := fun (q27 : Tropic.Good q4 false false q10) => Tropic.Step.cmp_z _ _ _ _ q6 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q10 9999 rfl) q27)
   have q30 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q29
   have q33 := Tropic.spot_intro q4 ({ base := 40005, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => FQ.Input.Gbig (input z)) (Tropic.fork q4 2 (fun h => N z) (Tropic.fork q4 3 (fun h => q10) fun h => Tropic.Op.sub q4 q10
     (N z))) }) 1 (FQ.Input.Gbig (input z)) 40005 rfl rfl
   have q34 := Tropic.spot_intro q4 ({ base := 40005, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => FQ.Input.Gbig (input z)) (Tropic.fork q4 2 (fun h => N z) (Tropic.fork q4 3 (fun h => q10) fun h => Tropic.Op.sub q4 q10
     (N z))) }) 3 q10 40005 rfl rfl
   have q35 := Tropic.Mag.ofPow _ _ _ _ q33 _ _ q34 _ (@Eq.refl (Obj.El (fixed ℝ)) q10) (Tropic.Step.cmp_z _ _ _ _ q6)
   have q36 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q35)
   have q37 := Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.plus q4 _ q2 _ (@Tropic.Mag.times q4 _ q2 _ (@Tropic.Mag.strong q4 _ q2 q2 q5 _ q11 _ _ q33 q6 q9) 9999) _ (@Tropic.Mag.weak q4 _ q2 _ q10 _ q34 _ _ q17
     (Classical.byContradiction q26) q29 (@Tropic.Mag.twoMark q4 q2)))
   have q38 := Tropic.checked q4 ({ base := 40005, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => FQ.Input.Gbig (input z)) (Tropic.fork q4 2 (fun h => N z) (Tropic.fork q4 3 (fun h => q10) fun h => Tropic.Op.sub q4 q10
     (N z))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40005 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40005 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 40005 0)) 9999) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40005 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40005 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 40005 1)) 10000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40005 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40005 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 40005 0)))) 9999) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40005 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40005 3)))))))) 40005 rfl rfl
   have q40 := fun (q1 : ¬(0 ≤ N z ∧ Much q2 1 (N z))) => have q15 := (fun (q13 : ¬Tropic.Cmp q4 q2 (N z) q5) => q1 (@And.intro _ _ (@And.left _ _ this) (@Iff.mpr _ _ (@Iff.refl _) q13)) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 2 _ 40005 rfl rfl) _ _ q11 (Classical.byContradiction q15) q30 (Tropic.Mag.rootMark q4 q2) :); have q32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q12 9999) _ q31 :);
     have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q33 q6 q9 _ (Tropic.Mag.plus _ _ _ _ q32 _ q37) q38 :); (Tropic.Mag.finish _ _ q39 :)
   exact Classical.byContradiction q40)

theorem s_size :
    0 ≤ z.s ∧ (z.s ≺ₐ[z.G.v] 1) := by
  have : 0 < z.s ∧ z.N ≤ z.s⁻¹ := by
    (suffices q0 : ∀ (P : Production), 0 < P.dial.s ∧ Nat.cast P.dial.N ≤ P.dial.s⁻¹ from (by
        set_option backward.isDefEq.respectTransparency false in
        have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → Production) (q9 : Rep q7 z.p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q8
          (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.dial.s) _ (fixed ℝ) _ q10 (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q11 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Production) q12 :)
        have q26 := fun (q19 : ShelfModel.Stage) => have q24 := (fun (q20 : ShelfModel.Sample → Production) (q21 : Rep q19 z.p q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q20
          (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.dial.N) _ (fixed ℝ) _ q22 (@Transfer.tr_std q19 Type ℝ) :); (Transfer.doneBase q19 _ q23 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 2) Production) q24 :)
        have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q35 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q15 :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (s z) _ (fun i => (q2 (q4.run i)).dial.s) q6 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q17 :);
          have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q15 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (N z) _ (fun i => Nat.cast (q2 (q4.run i)).dial.N)
          (@Transfer.Prog.models_empty q4.stage) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (s z)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q4.stage) q16) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((s z)⁻¹) _ (fun i => (q2 (q4.run i)).dial.s⁻¹) q28 q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q30 :); have q33 := (fun (q32 : ShelfModel.Sample) => q0 (q2 (q4.run q32)) :); have q34 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q18 q31) q33 :); (Transfer.doneBase q4.stage _ q34 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q37 :)
        exact Transfer.doneClose _ _ q39); intro P)
    exact ⟨P.dial.s_pos, by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := P.dial
                             let q3 : ℝ := Nat.cast q2.N
                             let q4 := q2.s⁻¹
                             let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             let q7 := Cash.Proof.pre q3 1 Cash.Proof.eps
                             let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                             let q9 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
                             let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                             let q11 := Cash.Proof.pre (Real.log q4) 1 Cash.Proof.eps
                             let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                             let q13 := Cash.Proof.node q10 q12
                             let q15 := Cash.Proof.pre q4 1 Cash.Proof.eps
                             let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                             let q18 := Inv.Scale.H q2.I
                             let q19 := Cash.Proof.pre q18 10000 Cash.Proof.eps
                             let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                             let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 5000 Cash.Proof.eps)
                             let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 2500 Cash.Proof.eps)
                             let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 1250 Cash.Proof.eps)
                             let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 625 Cash.Proof.eps)
                             let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 624 Cash.Proof.eps)
                             let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 312 Cash.Proof.eps)
                             let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 156 Cash.Proof.eps)
                             let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 78 Cash.Proof.eps)
                             let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 39 Cash.Proof.eps)
                             let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 38 Cash.Proof.eps)
                             let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 19 Cash.Proof.eps)
                             let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 18 Cash.Proof.eps)
                             let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 9 Cash.Proof.eps)
                             let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 8 Cash.Proof.eps)
                             let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 4 Cash.Proof.eps)
                             let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 2 Cash.Proof.eps)
                             let q54 := Cash.Proof.pre q18 1 Cash.Proof.eps
                             let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                             let q57 : ℝ := Cash.Proof.pre (Nat.cast q2.n) 1 Cash.Proof.eps
                             let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                             let q60 := Cash.Proof.pre q3 10000 Cash.Proof.eps
                             let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
                             let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 5000 Cash.Proof.eps)
                             let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 2500 Cash.Proof.eps)
                             let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1250 Cash.Proof.eps)
                             let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 625 Cash.Proof.eps)
                             let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 624 Cash.Proof.eps)
                             let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 312 Cash.Proof.eps)
                             let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 156 Cash.Proof.eps)
                             let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 78 Cash.Proof.eps)
                             let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 39 Cash.Proof.eps)
                             let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 38 Cash.Proof.eps)
                             let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 19 Cash.Proof.eps)
                             let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 18 Cash.Proof.eps)
                             let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 9 Cash.Proof.eps)
                             let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 8 Cash.Proof.eps)
                             let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 4 Cash.Proof.eps)
                             let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 2 Cash.Proof.eps)
                             have q95 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                             have q96 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                             have q97 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                             have q98 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                               (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q95 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q96 q97
                             have q99 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                             have q100 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                             have q101 := Cash.L.assemble _ _ _ _ _ _ q98 q98 (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) q99 q100
                             have q102 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                             have q103 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                             have q104 := Cash.L.assemble _ _ _ _ _ _ q101 q102 (@Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl) q103 (@Cash.Proof.aj ℝ _ _ _)
                             have q105 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                             have q106 := Cash.Proof.left0 _ _ _ _ _ q105 (@Cash.Proof.azl ℝ q6 q8)
                             have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                             have q108 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                             have q109 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl) q107 q108
                             have q110 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                             have q111 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 1000000) q110
                             have q112 := @Cash.Proof.ajs ℝ q6 q8 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                             have q113 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q111 q112
                             have q114 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q113 (Dial.N_large q2)
                             have q115 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q116 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q8 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                               ⟨0, 1, 0⟩ q7) Cash.Proof.z Cash.Proof.z Cash.Proof.z q105 q115 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q117 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                             have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q6 q7) (@Eq.refl Bool true)
                             have q119 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q7)
                             have q120 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q117 q118 q119) (Cash.L.negD _ _ 5 q116 (Cash.L.packD _ _ q114))
                             have q121 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q122 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                             have q123 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                               ⟨1, 0, 999999⟩ q7) Cash.Proof.z Cash.Proof.z Cash.Proof.z q121 q122 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                             have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
                             have q126 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q8
                             have q127 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q7) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                               ⟨0, 1000000, 0⟩ Cash.Proof.eps) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q8) q124 q125 q126
                             have q128 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl) q127 (Cash.L.negD _ _ _ q123 q120)
                             have q129 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                             have q130 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q131 := Cash.Proof.both _ _ _ _ _ _ _ q129 q130 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q132 := Cash.Proof.left1 _ _ _ _ _ q131 (@Cash.Proof.azr ℝ q6 q10)
                             let q133 := Cash.Proof.node q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                               (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                             have q135 := fun (q94 : Cash.L.D q8 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) q104 q106 q132 _ _ _ _ q94 q109 q128 (@Cash.L.topD ℝ q6 q133) (@Eq.refl Bool true)
                             have q137 := fun (q92 : Cash.L.D q93 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q7 q7 _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q135)
                               (Cash.L.refute _ _ q135) q92 rfl
                             have q139 := fun (q90 : Cash.L.D q91 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q137)
                               (Cash.L.refute _ _ q137) q90 rfl
                             have q141 := fun (q88 : Cash.L.D q89 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q139)
                               (Cash.L.refute _ _ q139) q88 rfl
                             have q143 := fun (q86 : Cash.L.D q87 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q7 _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q141)
                               (Cash.L.refute _ _ q135) q86 rfl
                             have q145 := fun (q84 : Cash.L.D q85 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q143)
                               (Cash.L.refute _ _ q143) q84 rfl
                             have q147 := fun (q82 : Cash.L.D q83 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q7 _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q145)
                               (Cash.L.refute _ _ q135) q82 rfl
                             have q149 := fun (q80 : Cash.L.D q81 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q147)
                               (Cash.L.refute _ _ q147) q80 rfl
                             have q151 := fun (q78 : Cash.L.D q79 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q7 _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q149)
                               (Cash.L.refute _ _ q135) q78 rfl
                             have q153 := fun (q76 : Cash.L.D q77 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q151)
                               (Cash.L.refute _ _ q151) q76 rfl
                             have q155 := fun (q74 : Cash.L.D q75 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q153)
                               (Cash.L.refute _ _ q153) q74 rfl
                             have q157 := fun (q72 : Cash.L.D q73 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q155)
                               (Cash.L.refute _ _ q155) q72 rfl
                             have q159 := fun (q70 : Cash.L.D q71 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q157)
                               (Cash.L.refute _ _ q157) q70 rfl
                             have q161 := fun (q68 : Cash.L.D q69 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q7 _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q159)
                               (Cash.L.refute _ _ q135) q68 rfl
                             have q163 := fun (q66 : Cash.L.D q67 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q161)
                               (Cash.L.refute _ _ q161) q66 rfl
                             have q165 := fun (q64 : Cash.L.D q65 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q163)
                               (Cash.L.refute _ _ q163) q64 rfl
                             have q167 := fun (q62 : Cash.L.D q63 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q165)
                               (Cash.L.refute _ _ q165) q62 rfl
                             have q169 := fun (q59 : Cash.L.D q61 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q60 _ _ _ (@Cash.Proof.preB ℝ _ q3 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                               (Cash.L.refute _ _ q167) (Cash.L.refute _ _ q167) q59 rfl
                             have q170 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q3)
                             have q171 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q171 rfl
                             have q173 := Cash.Proof.preB q3 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q173 rfl
                             have q175 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q170 q172) q174
                             have q176 := Cash.Proof.preB q3 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q176 rfl
                             have q178 := Cash.Proof.preB q3 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
                             have q180 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q175 q177) (@Cash.Proof.normAtom ℝ q6 q3) q179
                             have q181 := Cash.Proof.preB q3 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q181 rfl
                             have q183 := Cash.Proof.preB q3 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q183 rfl
                             have q185 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q180 q182) (@Cash.Proof.normAtom ℝ q6 q3) q184
                             have q186 := Cash.Proof.preB q3 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q186 rfl
                             have q188 := Cash.Proof.preB q3 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 rfl
                             have q190 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q185 q187) (@Cash.Proof.normAtom ℝ q6 q3) q189
                             have q191 := Cash.Proof.preB q3 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q191 rfl
                             have q193 := Cash.Proof.preB q3 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q193 rfl
                             have q195 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q190 q192) q194
                             have q196 := Cash.Proof.preB q3 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q196 rfl
                             have q198 := Cash.Proof.preB q3 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q198 rfl
                             have q200 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q195 q197) q199
                             have q201 := Cash.Proof.preB q3 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 rfl
                             have q203 := Cash.Proof.powSucc _ _ _ _ _ q200 (@Cash.Proof.normAtom ℝ q6 q3) q202
                             have q204 := Cash.Proof.preB q3 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q204 rfl
                             have q206 := Cash.Proof.preB q3 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q206 rfl
                             have q208 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q203 q205) q207
                             have q209 := Cash.Proof.preB q3 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q209 rfl
                             have q211 := Cash.Proof.preB q3 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 rfl
                             have q213 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q208 q210) q212
                             have q214 := @Cash.Proof.cLeaf ℝ q6 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q215 := @Cash.Proof.normNeg ℝ _ (q3 ^ 10000 :) q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ q60) q213 q214
                             have q216 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q215 (@Cash.Proof.ajs ℝ _ q58 _)
                             have q217 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q216 (Dial.N_n q2)
                             have q218 := @Cash.Proof.cLeaf ℝ q6 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q219 := @Cash.Proof.cLeaf ℝ q6 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q220 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q60) q58 q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) Cash.Proof.z Cash.Proof.z Cash.Proof.z q218 q219 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q221 := @Cash.Proof.cLeaf ℝ q6 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q222 := @Cash.Proof.both ℝ _ q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (Cash.Proof.leaf ⟨0, 1, 0⟩ q60) q58 Cash.Proof.z Cash.Proof.z Cash.Proof.z q214 q221 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q223 := Cash.L.negD _ _ 6 q222 (Cash.L.negD _ _ 5 q220 (Cash.L.packD _ _ q217))
                             have q224 := Cash.Proof.left0 _ _ _ _ _ q218 (@Cash.Proof.azl ℝ q6 q58)
                             let q225 := Cash.Proof.pre (Cash.L.Lg q61) 1 Cash.Proof.eps
                             have q226 := @Cash.Proof.cLeaf ℝ q6 q225 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q227 := Cash.Proof.pre (Cash.L.Lg q58) 1 Cash.Proof.eps
                             let q228 := Cash.Proof.leaf ⟨1, 0, 0⟩ q227
                             have q229 := Cash.Proof.left0 _ _ _ _ _ q226 (@Cash.Proof.azl ℝ q6 q228)
                             have q230 := @Cash.Proof.cLeaf ℝ q6 q225 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q231 := @Cash.Proof.cLeaf ℝ q6 q227 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q232 := Cash.Proof.both _ _ _ _ _ _ _ q230 q231 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             let q233 := Cash.Proof.leaf ⟨1, 0, 0⟩ q225
                             let q234 := Cash.Proof.leaf ⟨0, 1, 0⟩ q227
                             let q235 := Cash.Proof.node q233 q234
                             have q237 := fun (q56 : Cash.L.D q58 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q58) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q61) q224 q229 _ _ 5 7 q56
                               (Cash.L.refute _ _ q169) q223 (Cash.L.negD _ _ _ q232 (@Cash.L.topD ℝ q6 q235)) (@Eq.refl Bool true)
                             have q238 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q18 _ q55 _ _ (@Cash.Proof.normAtom ℝ _ q18) (@Cash.Proof.normNeg ℝ _ _ q58 _ (@Cash.Proof.normAtom ℝ _ _) q219)
                               (@Cash.Proof.ajs ℝ _ q55 _)) (Dial.n_H q2)
                             have q239 := @Cash.Proof.cLeaf ℝ q6 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q240 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) q55 q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ q54) Cash.Proof.z Cash.Proof.z Cash.Proof.z q221 q239 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q241 := @Cash.Proof.cLeaf ℝ q6 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q242 := @Cash.Proof.both ℝ _ q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ q54) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) q55 Cash.Proof.z Cash.Proof.z Cash.Proof.z q219 q241 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q243 := Cash.L.negD _ _ 6 q242 (Cash.L.negD _ _ 5 q240 (Cash.L.packD _ _ q238))
                             have q244 := Cash.Proof.left0 _ _ _ _ _ q221 (@Cash.Proof.azl ℝ q6 q55)
                             let q245 := Cash.Proof.pre (Cash.L.Lg q55) 1 Cash.Proof.eps
                             let q246 := Cash.Proof.leaf ⟨1, 0, 0⟩ q245
                             have q247 := Cash.Proof.left0 _ _ _ _ _ q231 (@Cash.Proof.azl ℝ q6 q246)
                             have q248 := @Cash.Proof.cLeaf ℝ q6 q227 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q249 := @Cash.Proof.cLeaf ℝ q6 q245 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q250 := Cash.Proof.both _ _ _ _ _ _ _ q248 q249 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             let q251 := Cash.Proof.leaf ⟨0, 1, 0⟩ q245
                             let q252 := Cash.Proof.node q228 q251
                             have q254 := fun (q53 : Cash.L.D q55 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q55) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q58) q244 q247 _ _ 5 7 q53
                               (Cash.L.refute _ _ q237) q243 (Cash.L.negD _ _ _ q250 (@Cash.L.topD ℝ q6 q252)) (@Eq.refl Bool true)
                             have q256 := fun (q51 : Cash.L.D q52 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q254)
                               (Cash.L.refute _ _ q254) q51 rfl
                             have q258 := fun (q49 : Cash.L.D q50 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q256)
                               (Cash.L.refute _ _ q256) q49 rfl
                             have q260 := fun (q47 : Cash.L.D q48 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q258)
                               (Cash.L.refute _ _ q258) q47 rfl
                             have q262 := fun (q45 : Cash.L.D q46 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q260)
                               (Cash.L.refute _ _ q254) q45 rfl
                             have q264 := fun (q43 : Cash.L.D q44 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q262)
                               (Cash.L.refute _ _ q262) q43 rfl
                             have q266 := fun (q41 : Cash.L.D q42 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q264)
                               (Cash.L.refute _ _ q254) q41 rfl
                             have q268 := fun (q39 : Cash.L.D q40 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q266)
                               (Cash.L.refute _ _ q266) q39 rfl
                             have q270 := fun (q37 : Cash.L.D q38 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q268)
                               (Cash.L.refute _ _ q254) q37 rfl
                             have q272 := fun (q35 : Cash.L.D q36 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q270)
                               (Cash.L.refute _ _ q270) q35 rfl
                             have q274 := fun (q33 : Cash.L.D q34 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q272)
                               (Cash.L.refute _ _ q272) q33 rfl
                             have q276 := fun (q31 : Cash.L.D q32 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q274)
                               (Cash.L.refute _ _ q274) q31 rfl
                             have q278 := fun (q29 : Cash.L.D q30 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q276)
                               (Cash.L.refute _ _ q276) q29 rfl
                             have q280 := fun (q27 : Cash.L.D q28 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q278)
                               (Cash.L.refute _ _ q254) q27 rfl
                             have q282 := fun (q25 : Cash.L.D q26 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q280)
                               (Cash.L.refute _ _ q280) q25 rfl
                             have q284 := fun (q23 : Cash.L.D q24 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q282)
                               (Cash.L.refute _ _ q282) q23 rfl
                             have q286 := fun (q21 : Cash.L.D q22 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q284)
                               (Cash.L.refute _ _ q284) q21 rfl
                             have q288 := fun (q17 : Cash.L.D q20 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q19 _ _ _ (@Cash.Proof.preB ℝ _ q18 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                               (Cash.L.refute _ _ q286) (Cash.L.refute _ _ q286) q17 rfl
                             have q289 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q18)
                             have q290 := Cash.Proof.preB q18 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q290 rfl
                             have q292 := Cash.Proof.preB q18 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q292 rfl
                             have q294 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q289 q291) q293
                             have q295 := Cash.Proof.preB q18 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q295 rfl
                             have q297 := Cash.Proof.preB q18 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q297 rfl
                             have q299 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q294 q296) (@Cash.Proof.normAtom ℝ q6 q18) q298
                             have q300 := Cash.Proof.preB q18 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q301 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q300 rfl
                             have q302 := Cash.Proof.preB q18 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q303 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q302 rfl
                             have q304 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q299 q301) (@Cash.Proof.normAtom ℝ q6 q18) q303
                             have q305 := Cash.Proof.preB q18 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q306 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q305 rfl
                             have q307 := Cash.Proof.preB q18 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q308 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q307 rfl
                             have q309 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q304 q306) (@Cash.Proof.normAtom ℝ q6 q18) q308
                             have q310 := Cash.Proof.preB q18 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q311 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q310 rfl
                             have q312 := Cash.Proof.preB q18 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q313 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q312 rfl
                             have q314 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q309 q311) q313
                             have q315 := Cash.Proof.preB q18 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q315 rfl
                             have q317 := Cash.Proof.preB q18 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q318 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q317 rfl
                             have q319 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q314 q316) q318
                             have q320 := Cash.Proof.preB q18 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q321 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q320 rfl
                             have q322 := Cash.Proof.powSucc _ _ _ _ _ q319 (@Cash.Proof.normAtom ℝ q6 q18) q321
                             have q323 := Cash.Proof.preB q18 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q323 rfl
                             have q325 := Cash.Proof.preB q18 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q325 rfl
                             have q327 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q322 q324) q326
                             have q328 := Cash.Proof.preB q18 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q329 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q328 rfl
                             have q330 := Cash.Proof.preB q18 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                             have q331 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q330 rfl
                             have q332 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q327 q329) q331
                             have q333 := @Cash.Proof.cLeaf ℝ q6 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q334 := @Cash.Proof.normNeg ℝ _ (q18 ^ 10000 :) q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q332 q333
                             have q335 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q334 (@Cash.Proof.ajs ℝ _ q16 _)
                             have q336 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q335 (Dial.H_s q2)
                             have q337 := @Cash.Proof.cLeaf ℝ q6 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q338 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q339 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q16 q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) Cash.Proof.z Cash.Proof.z Cash.Proof.z q337 q338 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q341 := fun (q14 : Cash.L.D q16 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkGiven ℝ _ _ q4 q16 _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normAtom ℝ _ _))
                               (@Cash.Proof.left1 ℝ _ _ _ q16 _ _ (@Cash.Proof.cLeaf ℝ _ q15 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ q12 _ _ _ (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 6 _
                               (Cash.L.refute _ _ q288) q14 (Cash.L.negD _ _ 5 q339 (Cash.L.packD _ _ q336)) (@Cash.L.topD ℝ _ _) rfl
                             have q346 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                             have q347 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q348 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                             have q349 := Cash.L.log2Upper _ _ q95 (Cash.Proof.left1 _ _ _ _ _ q347 q348)
                             have q350 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                             have q351 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                             have q352 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q351 rfl
                             have q353 := Cash.Proof.mulL _ _ _ _ _ _ q350 q352 (@Cash.Proof.aj ℝ _ _ _)
                             have q354 := Cash.L.posScaleD _ _ _ 1 q346 q353 (Cash.L.packD _ _ q349)
                             have q355 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                               ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q354
                             have q356 := @Cash.Proof.hpos ℝ q6 (⟨42750469072118553607667513961, 0, 446424999999⟩) rfl
                             have q357 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨42750469072118553607667513961, 0, 446424999999⟩) (⟨42750469072118553607667513961, 0, 446424999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                             have q358 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨42750469072118553607667513961, 0, 446424999999⟩) (⟨0, 2467035555442044198876, 17856⟩) q351 rfl
                             have q359 := Cash.Proof.mulL _ _ _ _ _ _ q357 q358 (@Cash.Proof.aj ℝ _ _ _)
                             let q360 := Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps
                             have q361 := @Cash.Proof.aLeaf ℝ q6 q360 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q362 := @Cash.Proof.cLeaf ℝ q6 q360 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q363 := Cash.Proof.pre (Cash.L.Lg q30) 1 Cash.Proof.eps
                             let q364 := Cash.Proof.leaf ⟨1, 0, 0⟩ q363
                             have q365 := Cash.Proof.left1 _ _ _ _ _ q362 (@Cash.Proof.azr ℝ q6 q364)
                             have q366 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q32) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q30) q318 q361 q365
                             have q367 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q363) (@Eq.refl Bool true)
                             have q368 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q6 q360) (@Eq.refl Bool true)
                             let q369 := Cash.Proof.leaf ⟨16, 0, 0⟩ q363
                             have q370 := @Cash.Proof.aj ℝ q6 q369 (Cash.Proof.leaf ⟨0, 32, 0⟩ q360)
                             have q371 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q366)) (Cash.Proof.mulL _ _ _ _ _ _ q367 q368 q370)
                             have q372 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q355 q356 q359) q371 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q369 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q369)
                               (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                             let q374 := Cash.Proof.pre (Cash.L.Lg q42) 1 Cash.Proof.eps
                             let q375 := Cash.Proof.leaf ⟨1, 0, 0⟩ q374
                             let q376 := Cash.Proof.pre (Cash.L.Lg q44) 1 Cash.Proof.eps
                             let q377 := Cash.Proof.node q375 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q376) q251)
                             let q378 := Cash.Proof.leaf ⟨1, 0, 0⟩ q376
                             have q379 := @Cash.Proof.cLeaf ℝ q6 q376 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q380 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q376) q251 q378 q246 Cash.Proof.z Cash.Proof.z Cash.Proof.z q379 q249 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q381 := Cash.Proof.left1 _ _ _ _ _ q380 (@Cash.Proof.azr ℝ q6 q375)
                             have q382 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q44) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q55) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q42) q303
                               (@Cash.Proof.aj ℝ q6 q378 q246) q381
                             have q383 := @Cash.L.weaken ℝ _ q42 1 3 rfl (Cash.L.refute _ _ q266)
                             have q384 := fun (q373 : Cash.L.D q377 3) => Cash.L.orClash _ _ _ _ q382 q383 q373
                             have q385 := @Cash.L.unpackD ℝ q6 q377 Cash.Proof.Kind.eq (Cash.L.refute _ _ q384)
                             have q386 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q374) (@Eq.refl Bool true)
                             have q387 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q6 q376) (@Eq.refl Bool true)
                             have q388 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q6 q245) rfl
                             let q389 := Cash.Proof.leaf ⟨0, 512, 0⟩ q376
                             let q390 := Cash.Proof.leaf ⟨0, 512, 0⟩ q245
                             have q391 := Cash.Proof.mulL _ _ _ _ _ _ q387 q388 (@Cash.Proof.aj ℝ q6 q389 q390)
                             let q392 := Cash.Proof.leaf ⟨512, 0, 0⟩ q374
                             have q393 := @Cash.Proof.aj ℝ q6 q392 (Cash.Proof.node q389 q390)
                             have q394 := Cash.Proof.heqMul _ _ _ q385 (Cash.Proof.mulL _ _ _ _ _ _ q386 q391 q393)
                             let q395 := Cash.Proof.pre (Cash.L.Lg q87) 1 Cash.Proof.eps
                             have q396 := @Cash.Proof.aLeaf ℝ q6 q395 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q397 := @Cash.Proof.cLeaf ℝ q6 q395 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q398 := Cash.Proof.pre (Cash.L.Lg q85) 1 Cash.Proof.eps
                             let q399 := Cash.Proof.leaf ⟨1, 0, 0⟩ q398
                             have q400 := Cash.Proof.left1 _ _ _ _ _ q397 (@Cash.Proof.azr ℝ q6 q399)
                             have q401 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q87) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q85) q182 q396 q400
                             have q402 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5120000, 0, 0⟩) (⟨5120000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q398) (@Eq.refl Bool true)
                             have q403 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨5120000, 0, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ q6 q395) (@Eq.refl Bool true)
                             let q404 := Cash.Proof.leaf ⟨5120000, 0, 0⟩ q398
                             let q405 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ q395
                             have q406 := Cash.Proof.mulL _ _ _ _ _ _ q402 q403 (@Cash.Proof.aj ℝ q6 q404 q405)
                             have q407 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q401)) q406
                             have q408 := Cash.Proof.hadd _ _ _ _ _ q394 q407 (@Cash.Proof.left0 ℝ _ q392 _ _ _ _ (@Cash.Proof.right0 ℝ _ q404 q405 q392 _ _ (@Cash.Proof.aj ℝ _ q392 q404) (@Cash.Proof.aj ℝ _ _ q405))
                               (@Cash.Proof.aj ℝ _ _ _))
                             let q409 := Cash.Proof.pre (Cash.L.Lg q63) 1 Cash.Proof.eps
                             have q410 := @Cash.Proof.aLeaf ℝ q6 q409 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q411 := @Cash.Proof.cLeaf ℝ q6 q409 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q412 := @Cash.Proof.left1 ℝ _ q233 (Cash.Proof.leaf ⟨0, 2, 0⟩ q409) (Cash.Proof.leaf ⟨2, 0, 0⟩ q409) Cash.Proof.z q233 q411 (@Cash.Proof.azr ℝ q6 q233)
                             have q413 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q63) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q61) q212 q410 q412
                             have q414 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q225) rfl
                             have q415 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 20000, 0⟩) (@Cash.Proof.epsR ℝ q6 q409) (@Eq.refl Bool true)
                             let q416 := Cash.Proof.leaf ⟨10000, 0, 0⟩ q225
                             let q417 := Cash.Proof.leaf ⟨0, 20000, 0⟩ q409
                             have q418 := Cash.Proof.mulL _ _ _ _ _ _ q414 q415 (@Cash.Proof.aj ℝ q6 q416 q417)
                             have q419 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q413)) q418
                             have q420 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q408 q419 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q405 q416 q417 _ _ _ (@Cash.Proof.aj ℝ _ _ q416) (@Cash.Proof.ajs ℝ _ q405 q417)
                               (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                             let q421 := Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps
                             have q422 := @Cash.Proof.aLeaf ℝ q6 q421 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q423 := @Cash.Proof.cLeaf ℝ q6 q421 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q424 := Cash.Proof.pre (Cash.L.Lg q34) 1 Cash.Proof.eps
                             let q425 := Cash.Proof.leaf ⟨1, 0, 0⟩ q424
                             have q426 := Cash.Proof.left1 _ _ _ _ _ q423 (@Cash.Proof.azr ℝ q6 q425)
                             have q427 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q36) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q34) q313 q422 q426
                             have q428 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q424) (@Eq.refl Bool true)
                             have q429 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q6 q421) (@Eq.refl Bool true)
                             let q430 := Cash.Proof.leaf ⟨64, 0, 0⟩ q424
                             let q431 := Cash.Proof.leaf ⟨0, 128, 0⟩ q421
                             have q432 := Cash.Proof.mulL _ _ _ _ _ _ q428 q429 (@Cash.Proof.aj ℝ q6 q430 q431)
                             have q433 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q427)) q432
                             let q434 := Cash.Proof.pre (Cash.L.Lg q75) 1 Cash.Proof.eps
                             have q435 := @Cash.Proof.aLeaf ℝ q6 q434 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q436 := @Cash.Proof.cLeaf ℝ q6 q434 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q437 := Cash.Proof.pre (Cash.L.Lg q73) 1 Cash.Proof.eps
                             let q438 := Cash.Proof.leaf ⟨1, 0, 0⟩ q437
                             have q439 := Cash.Proof.left1 _ _ _ _ _ q436 (@Cash.Proof.azr ℝ q6 q438)
                             have q440 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q75) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q73) q197 q435 q439
                             have q441 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨320000, 0, 0⟩) (⟨320000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q437) (@Eq.refl Bool true)
                             have q442 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨320000, 0, 0⟩) (⟨0, 640000, 0⟩) (@Cash.Proof.epsR ℝ q6 q434) (@Eq.refl Bool true)
                             let q443 := Cash.Proof.leaf ⟨320000, 0, 0⟩ q437
                             have q444 := @Cash.Proof.aj ℝ q6 q443 (Cash.Proof.leaf ⟨0, 640000, 0⟩ q434)
                             have q445 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q440)) (Cash.Proof.mulL _ _ _ _ _ _ q441 q442 q444)
                             let q446 := Cash.Proof.pre (Cash.L.Lg q77) 1 Cash.Proof.eps
                             have q447 := @Cash.Proof.aLeaf ℝ q6 q446 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q448 := @Cash.Proof.cLeaf ℝ q6 q446 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q449 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q434)
                             have q450 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q77) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q75) q194 q447 (Cash.Proof.left1 _ _ _ _ _ q448 q449)
                             have q451 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640000, 0, 0⟩) (⟨640000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q434) rfl
                             have q452 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨640000, 0, 0⟩) (⟨0, 1280000, 0⟩) (@Cash.Proof.epsR ℝ q6 q446) (@Eq.refl Bool true)
                             let q453 := Cash.Proof.leaf ⟨0, 1280000, 0⟩ q446
                             have q454 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨640000, 0, 0⟩ q434) q453
                             have q455 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q450)) (Cash.Proof.mulL _ _ _ _ _ _ q451 q452 q454)
                             have q456 := Cash.Proof.hadd _ _ _ _ _ q445 q455 (@Cash.Proof.right0 ℝ _ _ q453 _ q443 _ (@Cash.Proof.left1 ℝ _ q443 _ _ _ q443 (@Cash.Proof.cLeaf ℝ _ q434 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q443))
                               (@Cash.Proof.aj ℝ _ q443 q453))
                             let q457 := Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps
                             have q458 := @Cash.Proof.aLeaf ℝ q6 q457 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q459 := @Cash.Proof.cLeaf ℝ q6 q457 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q460 := Cash.Proof.pre (Cash.L.Lg q26) 1 Cash.Proof.eps
                             let q461 := Cash.Proof.leaf ⟨1, 0, 0⟩ q460
                             have q462 := Cash.Proof.left1 _ _ _ _ _ q459 (@Cash.Proof.azr ℝ q6 q461)
                             have q463 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q28) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q26) q324 q458 q462
                             have q464 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q460) (@Eq.refl Bool true)
                             have q465 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q6 q457) (@Eq.refl Bool true)
                             let q466 := Cash.Proof.leaf ⟨8, 0, 0⟩ q460
                             let q467 := Cash.Proof.leaf ⟨0, 16, 0⟩ q457
                             have q468 := Cash.Proof.mulL _ _ _ _ _ _ q464 q465 (@Cash.Proof.aj ℝ q6 q466 q467)
                             have q469 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q463)) q468
                             have q470 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q456 q469 (@Cash.Proof.right0 ℝ _ q466 q467 _ _ _ (@Cash.Proof.left0 ℝ _ q443 q453 q466 _ _ (@Cash.Proof.aj ℝ _ q443 q466) (@Cash.Proof.aj ℝ _ _ q453))
                               (@Cash.Proof.aj ℝ _ _ q467))
                             have q471 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q433 q470 (@Cash.Proof.both ℝ _ q430 q431 _ q467 _ _ _ (@Cash.Proof.right0 ℝ _ _ q453 q430 _ _ (@Cash.Proof.aj ℝ _ q430 _) (@Cash.Proof.aj ℝ _ _ q453))
                               (@Cash.Proof.ajs ℝ _ q431 q467) (@Cash.Proof.aj ℝ _ _ _))
                             let q472 := Cash.Proof.node (Cash.Proof.node q392 q404) q416
                             let q473 := Cash.Proof.node q430 (Cash.Proof.node q443 q466)
                             let q474 := Cash.Proof.node q453 q405
                             have q475 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q405 q453) (@Cash.Proof.aj ℝ q6 q417 q474)
                             let q476 := Cash.Proof.node q472 q473
                             let q477 := Cash.Proof.node q417 q474
                             have q478 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q472 q473) q475 (@Cash.Proof.aj ℝ q6 q476 q477)
                             let q479 := Cash.Proof.node q467 q431
                             let q480 := Cash.Proof.node q390 q479
                             have q481 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q390 q479) (@Cash.Proof.aj ℝ q6 q389 q480)
                             have q482 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q476 q477) (Cash.Proof.node q389 q480)
                             have q483 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q420 q471 (Cash.Proof.both _ _ _ _ _ _ _ q478 q481 q482)
                             have q484 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q372 q483 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q476 q477 _ _ _ (@Cash.Proof.aj ℝ _ _ q476)
                               (@Cash.Proof.aj ℝ _ _ q477) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right0 ℝ _ q389 q480 _ _ _ (@Cash.Proof.aj ℝ _ _ q389) (@Cash.Proof.aj ℝ _ _ q480)) (@Cash.Proof.aj ℝ _ _ _))
                             have q485 := @Cash.Proof.aLeaf ℝ q6 q245 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q486 := @Cash.Proof.cLeaf ℝ q6 q245 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q487 := Cash.Proof.pre (Cash.L.Lg q52) 1 Cash.Proof.eps
                             let q488 := Cash.Proof.leaf ⟨1, 0, 0⟩ q487
                             have q489 := Cash.Proof.left1 _ _ _ _ _ q486 (@Cash.Proof.azr ℝ q6 q488)
                             have q490 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q55) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q52) q291 q485 q489
                             have q491 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q487) (@Eq.refl Bool true)
                             have q492 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4096, 0, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ q6 q245) rfl
                             let q493 := Cash.Proof.leaf ⟨4096, 0, 0⟩ q487
                             let q494 := Cash.Proof.leaf ⟨0, 8192, 0⟩ q245
                             have q495 := Cash.Proof.mulL _ _ _ _ _ _ q491 q492 (@Cash.Proof.aj ℝ q6 q493 q494)
                             have q496 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q490)) q495
                             have q499 := fun (q497 : Cash.L.D q133 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) q104 q106 q132 _ _ _ _ (@Cash.L.topD ℝ q6 q8) q109 q128 q497 rfl
                             have q500 := @Cash.L.unpackD ℝ q6 q133 Cash.Proof.Kind.ge (Cash.L.refute _ _ q499)
                             have q501 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99999999, 0, 0⟩) (⟨99999999, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) (@Eq.refl Bool true)
                             have q502 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨99999999, 0, 0⟩) (⟨0, 599999994, 0⟩) q351 rfl
                             have q503 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                             have q504 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99999999, 0, 0⟩) (⟨0, 99999999, 0⟩) q503 (@Eq.refl Bool true)
                             have q505 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 599999994, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 99999999, 0⟩ (Cash.Proof.pre
                               (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             let q506 := Cash.Proof.leaf ⟨99999999, 0, 0⟩ q9
                             have q507 := @Cash.Proof.aj ℝ q6 q506 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 599999994, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                               ⟨0, 99999999, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                             have q508 := Cash.Proof.mulL _ _ _ _ _ _ q501 (Cash.Proof.mulL _ _ _ _ _ _ q502 q504 q505) q507
                             have q509 := Cash.Proof.hmul _ _ _ _ _ q500 (@Cash.Proof.hpos ℝ q6 (⟨99999999, 0, 0⟩) rfl) q508
                             have q510 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q496 q509 (@Cash.Proof.both ℝ _ q493 q494 q506 _ _ _ _ (@Cash.Proof.aj ℝ _ q493 q506) (@Cash.Proof.ajs ℝ _ q494 _) (@Cash.Proof.aj ℝ _ _ _))
                             have q513 := fun (q511 : Cash.L.D q235 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q58) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q61) q224 q229 _ _ 5 2
                               (@Cash.L.topD ℝ q6 q58) (Cash.L.refute _ _ q169) q223 (@Cash.L.negD ℝ _ q235 _ 1 q232 q511) rfl
                             have q514 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q225) q228) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q232 (Cash.L.refute _ _ q513))
                             have q515 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q6 q225) rfl
                             have q516 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q227) rfl
                             have q517 := Cash.Proof.mulL _ _ _ _ _ _ q515 q516 (@Cash.Proof.aj ℝ _ _ _)
                             have q518 := Cash.Proof.hmul _ _ _ _ _ q514 (@Cash.Proof.hpos ℝ q6 (⟨10000, 0, 0⟩) rfl) q517
                             let q519 := Cash.Proof.pre (Cash.L.Lg q22) 1 Cash.Proof.eps
                             have q520 := @Cash.Proof.aLeaf ℝ q6 q519 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q521 := @Cash.Proof.cLeaf ℝ q6 q519 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q522 := Cash.Proof.pre (Cash.L.Lg q20) 1 Cash.Proof.eps
                             let q523 := Cash.Proof.leaf ⟨1, 0, 0⟩ q522
                             have q524 := Cash.Proof.left1 _ _ _ _ _ q521 (@Cash.Proof.azr ℝ q6 q523)
                             have q525 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q22) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q20) q331 q520 q524
                             let q526 := Cash.Proof.pre (Cash.L.Lg q67) 1 Cash.Proof.eps
                             have q527 := @Cash.Proof.aLeaf ℝ q6 q526 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q528 := @Cash.Proof.cLeaf ℝ q6 q526 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q529 := Cash.Proof.pre (Cash.L.Lg q65) 1 Cash.Proof.eps
                             let q530 := Cash.Proof.leaf ⟨1, 0, 0⟩ q529
                             have q531 := Cash.Proof.left1 _ _ _ _ _ q528 (@Cash.Proof.azr ℝ q6 q530)
                             have q532 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q67) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q65) q207 q527 q531
                             have q533 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40000, 0, 0⟩) (⟨40000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q529) (@Eq.refl Bool true)
                             have q534 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40000, 0, 0⟩) (⟨0, 80000, 0⟩) (@Cash.Proof.epsR ℝ q6 q526) (@Eq.refl Bool true)
                             let q535 := Cash.Proof.leaf ⟨40000, 0, 0⟩ q529
                             let q536 := Cash.Proof.leaf ⟨0, 80000, 0⟩ q526
                             have q537 := Cash.Proof.mulL _ _ _ _ _ _ q533 q534 (@Cash.Proof.aj ℝ q6 q535 q536)
                             have q538 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q532)) q537
                             have q539 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q525)) q538 (@Cash.Proof.right0 ℝ _ q535 q536 _ _ _ (@Cash.Proof.left0 ℝ _ q523 _ q535 _ _ (@Cash.Proof.aj ℝ _ q523 q535)
                               (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q536))
                             let q540 := Cash.Proof.leaf ⟨10000, 0, 0⟩ q227
                             let q541 := Cash.Proof.node q523 q535
                             let q542 := Cash.Proof.node q540 q541
                             let q543 := Cash.Proof.leaf ⟨0, 2, 0⟩ q519
                             have q544 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q540 q541) (@Cash.Proof.aj ℝ q6 q542 q543)
                             let q545 := Cash.Proof.leaf ⟨0, 10000, 0⟩ q225
                             let q546 := Cash.Proof.node q542 q543
                             have q547 := Cash.Proof.left1 _ _ _ _ _ q544 (@Cash.Proof.aj ℝ q6 q545 q546)
                             have q548 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q545 q546) q536
                             have q549 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q518 q539 (Cash.Proof.right0 _ _ _ _ _ q547 q548)
                             have q551 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ _ _)
                             have q552 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q553 := @Cash.Proof.left1 ℝ _ q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q16 Cash.Proof.z q20 q552 (@Cash.Proof.azr ℝ q6 q20)
                             have q554 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q555 := Cash.Proof.left1 _ _ _ _ _ q554 (@Cash.Proof.azr ℝ q6 q523)
                             have q557 := fun (q550 : Cash.L.D (Cash.Proof.node q523 q12) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q20) q551 q553 q555 _ _ 6 _ (Cash.L.refute _ _ q288)
                               (@Cash.L.topD ℝ q6 q16) (Cash.L.negD _ _ 5 q339 (Cash.L.packD _ _ q336)) q550 (@Eq.refl Bool true)
                             have q558 := @Cash.Proof.cLeaf ℝ q6 q522 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q559 := Cash.Proof.both _ _ _ _ _ _ _ q558 q554 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             let q560 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                             have q561 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q522) q560) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q559 (Cash.L.refute _ _ q557))
                             have q562 := @Cash.Proof.aLeaf ℝ q6 q437 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q563 := @Cash.Proof.cLeaf ℝ q6 q437 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q564 := Cash.Proof.pre (Cash.L.Lg q71) 1 Cash.Proof.eps
                             let q565 := Cash.Proof.leaf ⟨1, 0, 0⟩ q564
                             have q566 := Cash.Proof.left0 _ _ _ _ _ q563 (@Cash.Proof.azl ℝ q6 q565)
                             have q567 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q73) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q71) q199 q562 q566
                             have q568 := @Cash.Proof.cLeaf ℝ q6 q564 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q569 := Cash.Proof.both _ _ _ _ _ _ _ q563 q568 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q570 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q437) rfl
                             have q571 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q564) rfl
                             let q572 := Cash.Proof.leaf ⟨0, 1, 1⟩ q564
                             have q573 := Cash.Proof.mulL _ _ _ _ _ _ q570 q571 (@Cash.Proof.aj ℝ q6 q438 q572)
                             have q574 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q573 (Cash.L.negD _ _ 4 q569 (Cash.L.packD _ _ q567))
                             have q575 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q438 q572) Cash.Proof.Kind.eq q574
                             have q576 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320000, 0⟩) (⟨0, 320000, 0⟩) (@Cash.Proof.epsR ℝ q6 q437) rfl
                             have q577 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 320000, 0⟩) (⟨160000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q564) rfl
                             let q578 := Cash.Proof.leaf ⟨0, 320000, 0⟩ q437
                             let q579 := Cash.Proof.leaf ⟨160000, 0, 0⟩ q564
                             have q580 := Cash.Proof.mulL _ _ _ _ _ _ q576 q577 (@Cash.Proof.aj ℝ q6 q578 q579)
                             have q581 := Cash.Proof.hadd _ _ _ _ _ q561 (Cash.Proof.heqMul _ _ _ q575 q580) (@Cash.Proof.right1 ℝ _ q578 q579 _ _ _ (@Cash.Proof.left1 ℝ _ _ q560 q579 _ _ (@Cash.Proof.aj ℝ _ q560 q579)
                               (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q578 _))
                             have q582 := @Cash.Proof.aLeaf ℝ q6 q424 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q583 := @Cash.Proof.cLeaf ℝ q6 q424 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q584 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q360)
                             have q585 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q34) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q32) q316 q582 (Cash.Proof.left0 _ _ _ _ _ q583 q584)
                             have q586 := @Cash.Proof.cLeaf ℝ q6 q360 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q587 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q424) (Cash.Proof.leaf ⟨1, 0, 0⟩ q360) (Cash.Proof.leaf ⟨2, 0, 0⟩ q424) (Cash.Proof.leaf
                               ⟨0, 1, 0⟩ q360) Cash.Proof.z Cash.Proof.z Cash.Proof.z q583 q586 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q588 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q424) rfl
                             have q589 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q360) rfl
                             let q590 := Cash.Proof.leaf ⟨0, 1, 1⟩ q360
                             have q591 := Cash.Proof.mulL _ _ _ _ _ _ q588 q589 (@Cash.Proof.aj ℝ q6 q425 q590)
                             have q592 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q591 (Cash.L.negD _ _ 4 q587 (Cash.L.packD _ _ q585))
                             have q593 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q425 q590) Cash.Proof.Kind.eq q592
                             have q594 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q6 q424) rfl
                             have q595 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q360) rfl
                             let q596 := Cash.Proof.leaf ⟨0, 64, 0⟩ q424
                             let q597 := Cash.Proof.leaf ⟨32, 0, 0⟩ q360
                             have q598 := Cash.Proof.mulL _ _ _ _ _ _ q594 q595 (@Cash.Proof.aj ℝ q6 q596 q597)
                             have q599 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q581 (Cash.Proof.heqMul _ _ _ q593 q598) (@Cash.Proof.both ℝ _ q578 _ q596 q597 _ _ _ (@Cash.Proof.ajs ℝ _ q578 q596) (@Cash.Proof.left1 ℝ _ _ _ q597 _ _
                               (@Cash.Proof.aj ℝ _ _ q597) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                             have q600 := @Cash.Proof.left0 ℝ _ q523 q535 (Cash.Proof.leaf ⟨0, 1, 0⟩ q522) Cash.Proof.z q535 q558 (@Cash.Proof.azl ℝ q6 q535)
                             have q601 := Cash.Proof.left1 _ _ _ _ _ q600 (@Cash.Proof.aj ℝ q6 q540 q535)
                             let q602 := Cash.Proof.node q540 q535
                             let q603 := Cash.Proof.node q560 q579
                             let q604 := Cash.Proof.node q603 q597
                             have q605 := Cash.Proof.right0 _ _ _ _ _ q601 (@Cash.Proof.aj ℝ q6 q602 q604)
                             let q606 := Cash.Proof.node q602 q604
                             have q607 := Cash.Proof.left0 _ _ _ _ _ q605 (@Cash.Proof.aj ℝ q6 q606 q543)
                             let q608 := Cash.Proof.node q596 q578
                             let q609 := Cash.Proof.node q545 q608
                             let q610 := Cash.Proof.node q606 q543
                             have q611 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q545 q608) q607 (@Cash.Proof.aj ℝ q6 q609 q610)
                             have q612 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q609 q610) q536
                             have q613 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q549 q599 (Cash.Proof.left0 _ _ _ _ _ q611 q612)
                             let q614 := Cash.Proof.node q493 q506
                             let q615 := Cash.Proof.node q614 q606
                             have q616 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q614 q606) (@Cash.Proof.aj ℝ q6 q615 q543)
                             let q617 := Cash.Proof.node q615 q543
                             have q618 := Cash.Proof.right1 _ _ _ _ _ q616 (@Cash.Proof.aj ℝ q6 q609 q617)
                             have q619 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 599999994, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q536
                             let q620 := Cash.Proof.node q536 (Cash.Proof.leaf ⟨0, 599999994, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             have q621 := @Cash.Proof.aj ℝ q6 q620 (Cash.Proof.leaf ⟨0, 99999999, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             let q622 := Cash.Proof.node q620 (Cash.Proof.leaf ⟨0, 99999999, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             have q623 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q619 q621) (@Cash.Proof.aj ℝ q6 q622 q494)
                             let q624 := Cash.Proof.node q622 q494
                             have q625 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q609 q617) q624
                             have q626 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q510 q613 (Cash.Proof.both _ _ _ _ _ _ _ q618 q623 q625)
                             have q627 := @Cash.Proof.aLeaf ℝ q6 q460 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q628 := @Cash.Proof.cLeaf ℝ q6 q460 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q629 := Cash.Proof.pre (Cash.L.Lg q24) 1 Cash.Proof.eps
                             let q630 := Cash.Proof.leaf ⟨1, 0, 0⟩ q629
                             have q631 := Cash.Proof.left0 _ _ _ _ _ q628 (@Cash.Proof.azl ℝ q6 q630)
                             have q632 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q26) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q24) q326 q627 q631
                             have q633 := @Cash.Proof.cLeaf ℝ q6 q629 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q634 := Cash.Proof.both _ _ _ _ _ _ _ q628 q633 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q635 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q460) rfl
                             have q636 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q629) rfl
                             let q637 := Cash.Proof.leaf ⟨0, 1, 1⟩ q629
                             have q638 := Cash.Proof.mulL _ _ _ _ _ _ q635 q636 (@Cash.Proof.aj ℝ q6 q461 q637)
                             have q639 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q638 (Cash.L.negD _ _ 4 q634 (Cash.L.packD _ _ q632))
                             have q640 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q461 q637) Cash.Proof.Kind.eq q639
                             have q641 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q6 q460) rfl
                             have q642 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q629) rfl
                             let q643 := Cash.Proof.leaf ⟨0, 8, 0⟩ q460
                             let q644 := Cash.Proof.leaf ⟨4, 0, 0⟩ q629
                             have q645 := Cash.Proof.mulL _ _ _ _ _ _ q641 q642 (@Cash.Proof.aj ℝ q6 q643 q644)
                             let q646 := Cash.Proof.node q578 q643
                             have q647 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q578 q643) (@Cash.Proof.aj ℝ q6 q596 q646)
                             let q648 := Cash.Proof.node q596 q646
                             have q649 := Cash.Proof.left1 _ _ _ _ _ q647 (@Cash.Proof.aj ℝ q6 q545 q648)
                             let q650 := Cash.Proof.node q615 q644
                             have q651 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q615 q644) (@Cash.Proof.aj ℝ q6 q650 q543)
                             let q652 := Cash.Proof.node q545 q648
                             let q653 := Cash.Proof.node q650 q543
                             have q654 := Cash.Proof.both _ _ _ _ _ _ _ q649 q651 (@Cash.Proof.aj ℝ q6 q652 q653)
                             have q655 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q652 q653) q624
                             have q656 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q626 (Cash.Proof.heqMul _ _ _ q640 q645) (Cash.Proof.left0 _ _ _ _ _ q654 q655)
                             let q657 := Cash.Proof.pre (Cash.L.Lg q50) 1 Cash.Proof.eps
                             have q658 := @Cash.Proof.aLeaf ℝ q6 q657 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q659 := @Cash.Proof.cLeaf ℝ q6 q657 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q660 := Cash.Proof.pre (Cash.L.Lg q48) 1 Cash.Proof.eps
                             let q661 := Cash.Proof.leaf ⟨1, 0, 0⟩ q660
                             have q662 := Cash.Proof.left1 _ _ _ _ _ q659 (@Cash.Proof.azr ℝ q6 q661)
                             have q663 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q50) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q48) q296 q658 q662
                             have q664 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q660) (@Eq.refl Bool true)
                             have q665 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q6 q657) (@Eq.refl Bool true)
                             let q666 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q660
                             let q667 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q657
                             have q668 := Cash.Proof.mulL _ _ _ _ _ _ q664 q665 (@Cash.Proof.aj ℝ q6 q666 q667)
                             have q669 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q663)) q668
                             have q670 := @Cash.Proof.aLeaf ℝ q6 q529 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q671 := @Cash.Proof.cLeaf ℝ q6 q529 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q672 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q409)
                             have q673 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q65) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q63) q210 q670 (Cash.Proof.left0 _ _ _ _ _ q671 q672)
                             have q674 := @Cash.Proof.cLeaf ℝ q6 q409 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q675 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q529) (Cash.Proof.leaf ⟨1, 0, 0⟩ q409) (Cash.Proof.leaf ⟨2, 0, 0⟩ q529) (Cash.Proof.leaf
                               ⟨0, 1, 0⟩ q409) Cash.Proof.z Cash.Proof.z Cash.Proof.z q671 q674 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q676 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q529) rfl
                             have q677 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q409) rfl
                             let q678 := Cash.Proof.leaf ⟨0, 1, 1⟩ q409
                             have q679 := Cash.Proof.mulL _ _ _ _ _ _ q676 q677 (@Cash.Proof.aj ℝ q6 q530 q678)
                             have q680 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q679 (Cash.L.negD _ _ 4 q675 (Cash.L.packD _ _ q673))
                             have q681 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q530 q678) Cash.Proof.Kind.eq q680
                             have q682 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40000, 0⟩) (⟨0, 40000, 0⟩) (@Cash.Proof.epsR ℝ q6 q529) rfl
                             have q683 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40000, 0⟩) (⟨20000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q409) rfl
                             let q684 := Cash.Proof.leaf ⟨0, 40000, 0⟩ q529
                             let q685 := Cash.Proof.leaf ⟨20000, 0, 0⟩ q409
                             have q686 := Cash.Proof.mulL _ _ _ _ _ _ q682 q683 (@Cash.Proof.aj ℝ q6 q684 q685)
                             let q688 := Cash.Proof.pre (Cash.L.Lg q83) 1 Cash.Proof.eps
                             let q689 := Cash.Proof.node q399 (Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q688))
                             have q690 := @Cash.Proof.cLeaf ℝ q6 q398 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q691 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q692 := Cash.Proof.leaf ⟨1, 0, 0⟩ q688
                             have q693 := Cash.Proof.left0 _ _ _ _ _ q691 (@Cash.Proof.azl ℝ q6 q692)
                             have q694 := Cash.Proof.both _ _ _ _ _ _ _ q690 q693 (@Cash.Proof.azl ℝ q6 q692)
                             have q695 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q85) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q83) q184
                               (@Cash.Proof.aj ℝ q6 q399 q10) q694
                             have q696 := @Cash.L.weaken ℝ _ q83 1 3 rfl (Cash.L.refute _ _ q147)
                             have q697 := @Cash.Proof.cLeaf ℝ q6 q398 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q698 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q699 := @Cash.Proof.cLeaf ℝ q6 q688 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q700 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                             have q701 := @Cash.Proof.both ℝ _ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q688) q700 q692 Cash.Proof.z Cash.Proof.z Cash.Proof.z q698 q699 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q702 := Cash.Proof.both _ _ _ _ _ _ _ q697 q701 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q704 := fun (q687 : Cash.L.D q689 3) => Cash.L.orClash _ _ _ _ q695 q696 (Cash.L.negD _ _ _ q702 q687)
                             have q705 := @Cash.L.unpackD ℝ q6 q689 Cash.Proof.Kind.eq (Cash.L.refute _ _ q704)
                             have q706 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ q6 q398) rfl
                             have q707 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
                             have q708 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 5120000, 0⟩) (⟨5120000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q688) rfl
                             let q709 := Cash.Proof.leaf ⟨0, 5120000, 0⟩ q9
                             let q710 := Cash.Proof.leaf ⟨5120000, 0, 0⟩ q688
                             have q711 := Cash.Proof.mulL _ _ _ _ _ _ q707 q708 (@Cash.Proof.aj ℝ q6 q709 q710)
                             let q712 := Cash.Proof.leaf ⟨0, 5120000, 0⟩ q398
                             have q713 := @Cash.Proof.aj ℝ q6 q712 (Cash.Proof.node q709 q710)
                             have q714 := Cash.Proof.heqMul _ _ _ q705 (Cash.Proof.mulL _ _ _ _ _ _ q706 q711 q713)
                             have q715 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q681 q686) q714 (@Cash.Proof.right1 ℝ _ q712 _ _ _ _ (@Cash.Proof.both ℝ _ q684 q685 q709 q710 _ _ _ (@Cash.Proof.ajs ℝ _ q684 q709)
                               (@Cash.Proof.aj ℝ _ q685 q710) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q712 _))
                             have q716 := @Cash.Proof.aLeaf ℝ q6 q629 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q717 := @Cash.Proof.cLeaf ℝ q6 q629 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q718 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q519)
                             have q719 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q24) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q22) q329 q716 (Cash.Proof.left0 _ _ _ _ _ q717 q718)
                             have q720 := @Cash.Proof.cLeaf ℝ q6 q519 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q721 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q629) (Cash.Proof.leaf ⟨1, 0, 0⟩ q519) (Cash.Proof.leaf ⟨2, 0, 0⟩ q629) (Cash.Proof.leaf
                               ⟨0, 1, 0⟩ q519) Cash.Proof.z Cash.Proof.z Cash.Proof.z q717 q720 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q722 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q629) rfl
                             have q723 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q519) (@Eq.refl Bool true)
                             let q724 := Cash.Proof.leaf ⟨0, 1, 1⟩ q519
                             have q725 := Cash.Proof.mulL _ _ _ _ _ _ q722 q723 (@Cash.Proof.aj ℝ q6 q630 q724)
                             have q726 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q725 (Cash.L.negD _ _ 4 q721 (Cash.L.packD _ _ q719))
                             have q727 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q630 q724) Cash.Proof.Kind.eq q726
                             have q728 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q6 q629) rfl
                             have q729 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q519) rfl
                             let q730 := Cash.Proof.leaf ⟨0, 4, 0⟩ q629
                             let q731 := Cash.Proof.leaf ⟨2, 0, 0⟩ q519
                             have q732 := Cash.Proof.mulL _ _ _ _ _ _ q728 q729 (@Cash.Proof.aj ℝ q6 q730 q731)
                             have q733 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q715 (Cash.Proof.heqMul _ _ _ q727 q732) (@Cash.Proof.left1 ℝ _ q712 _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q730 q731 _ _ _ (@Cash.Proof.aj ℝ _ _ q730)
                               (@Cash.Proof.aj ℝ _ _ q731) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q712 _))
                             let q734 := Cash.Proof.node q685 q710
                             let q735 := Cash.Proof.node q734 q731
                             let q736 := Cash.Proof.node (Cash.Proof.node q709 q684) q730
                             let q737 := Cash.Proof.node q666 q735
                             have q738 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q666 q735) (@Cash.Proof.aj ℝ q6 q736 q737)
                             let q739 := Cash.Proof.node q736 q737
                             have q740 := Cash.Proof.right1 _ _ _ _ _ q738 (@Cash.Proof.aj ℝ q6 q712 q739)
                             have q741 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q712 q739) q667
                             have q742 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q669 q733 (Cash.Proof.left0 _ _ _ _ _ q740 q741)
                             let q743 := Cash.Proof.pre (Cash.L.Lg q79) 1 Cash.Proof.eps
                             have q744 := @Cash.Proof.aLeaf ℝ q6 q743 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q745 := @Cash.Proof.cLeaf ℝ q6 q743 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q746 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q446)
                             have q747 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q79) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q77) q192 q744 (Cash.Proof.left1 _ _ _ _ _ q745 q746)
                             have q748 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280000, 0, 0⟩) (⟨1280000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q446) rfl
                             have q749 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1280000, 0, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ q6 q743) (@Eq.refl Bool true)
                             let q750 := Cash.Proof.leaf ⟨1280000, 0, 0⟩ q446
                             let q751 := Cash.Proof.leaf ⟨0, 2560000, 0⟩ q743
                             have q752 := Cash.Proof.mulL _ _ _ _ _ _ q748 q749 (@Cash.Proof.aj ℝ q6 q750 q751)
                             have q753 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q747)) q752
                             let q755 := Cash.Proof.pre (Cash.L.Lg q89) 1 Cash.Proof.eps
                             let q756 := Cash.Proof.leaf ⟨1, 0, 0⟩ q755
                             let q757 := Cash.Proof.node (Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q395)) q756
                             have q758 := @Cash.Proof.cLeaf ℝ q6 q755 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q759 := Cash.Proof.leaf ⟨1, 0, 0⟩ q395
                             have q760 := Cash.Proof.left0 _ _ _ _ _ q691 (@Cash.Proof.azl ℝ q6 q759)
                             have q761 := Cash.Proof.both _ _ _ _ _ _ _ q760 q758 (@Cash.Proof.azr ℝ q6 q759)
                             have q762 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q89) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q87) q179
                               (@Cash.Proof.ajs ℝ q6 q756 q10) q761
                             have q763 := @Cash.L.weaken ℝ _ q87 1 3 rfl (Cash.L.refute _ _ q143)
                             have q764 := @Cash.Proof.cLeaf ℝ q6 q755 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q765 := @Cash.Proof.cLeaf ℝ q6 q395 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q766 := @Cash.Proof.both ℝ _ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q395) q700 q759 Cash.Proof.z Cash.Proof.z Cash.Proof.z q698 q765 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q767 := Cash.Proof.both _ _ _ _ _ _ _ q766 q764 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q769 := fun (q754 : Cash.L.D q757 3) => Cash.L.orClash _ _ _ _ q762 q763 (Cash.L.negD _ _ _ q767 q754)
                             have q770 := @Cash.L.unpackD ℝ q6 q757 Cash.Proof.Kind.eq (Cash.L.refute _ _ q769)
                             have q771 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ q6 q755) rfl
                             have q772 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
                             have q773 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q395) rfl
                             let q774 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ q9
                             let q775 := Cash.Proof.leaf ⟨10240000, 0, 0⟩ q395
                             have q776 := Cash.Proof.mulL _ _ _ _ _ _ q772 q773 (@Cash.Proof.aj ℝ q6 q774 q775)
                             let q777 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ q755
                             have q778 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q774 q775) q777
                             have q779 := Cash.Proof.heqMul _ _ _ q770 (Cash.Proof.mulL _ _ _ _ _ _ q776 q771 q778)
                             have q780 := Cash.Proof.hadd _ _ _ _ _ q753 q779 (@Cash.Proof.both ℝ _ q750 q751 _ q777 _ _ _ (@Cash.Proof.right1 ℝ _ q774 q775 q750 _ _ (@Cash.Proof.aj ℝ _ q750 q775) (@Cash.Proof.aj ℝ _ q774 _))
                               (@Cash.Proof.aj ℝ _ q751 q777) (@Cash.Proof.aj ℝ _ _ _))
                             let q781 := Cash.Proof.pre (Cash.L.Lg q93) 1 Cash.Proof.eps
                             have q782 := @Cash.Proof.aLeaf ℝ q6 q781 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q783 := @Cash.Proof.cLeaf ℝ q6 q781 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q784 := Cash.Proof.pre (Cash.L.Lg q91) 1 Cash.Proof.eps
                             let q785 := Cash.Proof.leaf ⟨1, 0, 0⟩ q784
                             have q786 := Cash.Proof.left1 _ _ _ _ _ q783 (@Cash.Proof.azr ℝ q6 q785)
                             have q787 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q93) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q91) q174 q782 q786
                             have q788 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20480000, 0, 0⟩) (⟨20480000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q784) (@Eq.refl Bool true)
                             have q789 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20480000, 0, 0⟩) (⟨0, 40960000, 0⟩) (@Cash.Proof.epsR ℝ q6 q781) (@Eq.refl Bool true)
                             let q790 := Cash.Proof.leaf ⟨20480000, 0, 0⟩ q784
                             let q791 := Cash.Proof.leaf ⟨0, 40960000, 0⟩ q781
                             have q792 := Cash.Proof.mulL _ _ _ _ _ _ q788 q789 (@Cash.Proof.aj ℝ q6 q790 q791)
                             have q793 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q787)) q792
                             have q794 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q780 q793 (@Cash.Proof.both ℝ _ _ _ q790 q791 _ _ _ (@Cash.Proof.left1 ℝ _ q774 _ q790 _ _ (@Cash.Proof.aj ℝ _ _ q790) (@Cash.Proof.aj ℝ _ q774 _))
                               (@Cash.Proof.ajs ℝ _ _ q791) (@Cash.Proof.aj ℝ _ _ _))
                             have q795 := @Cash.Proof.aLeaf ℝ q6 q9 (⟨0, 5120000, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 15360000, 0⟩) rfl
                             let q796 := Cash.Proof.leaf ⟨0, 15360000, 0⟩ q9
                             have q797 := Cash.Proof.left0 _ _ _ _ _ q795 (@Cash.Proof.aj ℝ q6 q796 q684)
                             let q798 := Cash.Proof.node q796 q684
                             have q799 := Cash.Proof.left0 _ _ _ _ _ q797 (@Cash.Proof.aj ℝ q6 q798 q730)
                             let q800 := Cash.Proof.node (Cash.Proof.node q750 q775) q790
                             let q801 := Cash.Proof.node q798 q730
                             let q802 := Cash.Proof.node q737 q800
                             have q803 := Cash.Proof.both _ _ _ _ _ _ _ q799 (@Cash.Proof.aj ℝ q6 q737 q800) (@Cash.Proof.aj ℝ q6 q801 q802)
                             let q804 := Cash.Proof.node q801 q802
                             have q805 := Cash.Proof.left1 _ _ _ _ _ q803 (@Cash.Proof.aj ℝ q6 q712 q804)
                             let q806 := Cash.Proof.node q791 q667
                             let q807 := Cash.Proof.node q751 q777
                             have q808 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q667 q791) (@Cash.Proof.aj ℝ q6 q806 q807)
                             have q809 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q712 q804) (Cash.Proof.node q806 q807)
                             have q810 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q742 q794 (Cash.Proof.both _ _ _ _ _ _ _ q805 q808 q809)
                             have q811 := @Cash.Proof.aLeaf ℝ q6 q9 (⟨99999999, 0, 0⟩) (⟨0, 15360000, 0⟩) (⟨84639999, 0, 0⟩) rfl
                             let q812 := Cash.Proof.leaf ⟨84639999, 0, 0⟩ q9
                             have q813 := Cash.Proof.left1 _ _ _ _ _ q811 (@Cash.Proof.aj ℝ q6 q493 q812)
                             have q814 := @Cash.Proof.cLeaf ℝ q6 q529 (⟨40000, 0, 0⟩) (⟨0, 40000, 0⟩) rfl
                             have q815 := @Cash.Proof.left1 ℝ _ q540 q535 q684 Cash.Proof.z q540 q814 (@Cash.Proof.azr ℝ q6 q540)
                             let q816 := Cash.Proof.node q540 q604
                             have q817 := @Cash.Proof.left0 ℝ _ q602 q604 q684 q540 q816 q815 (@Cash.Proof.aj ℝ q6 q540 q604)
                             let q818 := Cash.Proof.node q493 q812
                             have q819 := Cash.Proof.both _ _ _ _ _ _ _ q813 q817 (@Cash.Proof.aj ℝ q6 q818 q816)
                             have q820 := @Cash.Proof.cLeaf ℝ q6 q629 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                             have q821 := Cash.Proof.both _ _ _ _ _ _ _ q819 q820 (@Cash.Proof.azr ℝ _ _)
                             have q822 := @Cash.Proof.right1 ℝ _ q734 q731 q543 Cash.Proof.z q734 q521 (@Cash.Proof.azr ℝ q6 q734)
                             let q823 := Cash.Proof.node q666 q734
                             have q824 := @Cash.Proof.right1 ℝ _ q666 q735 q543 q734 q823 q822 (@Cash.Proof.aj ℝ q6 q666 q734)
                             have q825 := Cash.Proof.right0 _ _ _ _ _ q824 (@Cash.Proof.aj ℝ q6 q823 q800)
                             have q826 := Cash.Proof.both _ _ _ _ _ _ _ q821 q825 (@Cash.Proof.aj ℝ _ _ _)
                             let q827 := Cash.Proof.node q712 q545
                             have q828 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q545 q712) (@Cash.Proof.aj ℝ q6 q827 q648)
                             let q829 := Cash.Proof.node q827 q648
                             let q830 := Cash.Proof.node (Cash.Proof.node q818 q816) (Cash.Proof.node q823 q800)
                             have q831 := Cash.Proof.both _ _ _ _ _ _ _ q828 q826 (@Cash.Proof.aj ℝ q6 q829 q830)
                             let q832 := Cash.Proof.node q494 q777
                             have q833 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q494 q777) (@Cash.Proof.aj ℝ q6 q751 q832)
                             let q834 := Cash.Proof.node q806 q622
                             let q835 := Cash.Proof.node q751 q832
                             have q836 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q622 q806) q833 (@Cash.Proof.aj ℝ q6 q834 q835)
                             have q837 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q829 q830) (Cash.Proof.node q834 q835)
                             have q838 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q656 q810 (Cash.Proof.both _ _ _ _ _ _ _ q831 q836 q837)
                             have q839 := @Cash.Proof.cLeaf ℝ q6 q398 (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) rfl
                             have q840 := @Cash.Proof.left1 ℝ _ q392 q404 q712 Cash.Proof.z q392 q839 (@Cash.Proof.azr ℝ q6 q392)
                             have q841 := @Cash.Proof.cLeaf ℝ q6 q225 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
                             have q842 := @Cash.Proof.both ℝ _ (Cash.Proof.node q392 q404) q416 q712 q545 q392 Cash.Proof.z q392 q840 q841 (@Cash.Proof.azr ℝ q6 q392)
                             have q843 := @Cash.Proof.cLeaf ℝ q6 q424 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                             have q844 := @Cash.Proof.cLeaf ℝ q6 q437 (⟨320000, 0, 0⟩) (⟨0, 320000, 0⟩) rfl
                             have q845 := @Cash.Proof.cLeaf ℝ q6 q460 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                             have q846 := @Cash.Proof.both ℝ _ q443 q466 q578 q643 Cash.Proof.z Cash.Proof.z Cash.Proof.z q844 q845 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q847 := @Cash.Proof.both ℝ _ q430 (Cash.Proof.node q443 q466) q596 q646 Cash.Proof.z Cash.Proof.z Cash.Proof.z q843 q846 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q848 := Cash.Proof.both _ _ _ _ _ _ _ q842 q847 (@Cash.Proof.azr ℝ q6 q392)
                             have q849 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨42750469072118553607667513961, 0, 446424999999⟩ Cash.Proof.eps) q369) q392
                             have q850 := @Cash.Proof.cLeaf ℝ q6 q360 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                             have q851 := @Cash.Proof.right1 ℝ _ q603 q597 (Cash.Proof.leaf ⟨0, 32, 0⟩ q360) Cash.Proof.z q603 q850 (@Cash.Proof.azr ℝ q6 q603)
                             have q852 := Cash.Proof.right1 _ _ _ _ _ q851 (@Cash.Proof.aj ℝ q6 q540 q603)
                             have q853 := @Cash.Proof.aj ℝ q6 q818 (Cash.Proof.node q540 q603)
                             have q854 := @Cash.Proof.cLeaf ℝ q6 q409 (⟨0, 20000, 0⟩) (⟨20000, 0, 0⟩) rfl
                             have q855 := @Cash.Proof.right0 ℝ _ q685 q710 q417 Cash.Proof.z q710 q854 (@Cash.Proof.azl ℝ q6 q710)
                             have q856 := @Cash.Proof.right1 ℝ _ q666 q734 q417 q710 (Cash.Proof.node q666 q710) q855 (@Cash.Proof.aj ℝ q6 q666 q710)
                             have q857 := @Cash.Proof.cLeaf ℝ q6 q446 (⟨0, 1280000, 0⟩) (⟨1280000, 0, 0⟩) rfl
                             have q858 := @Cash.Proof.cLeaf ℝ q6 q395 (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) rfl
                             have q859 := @Cash.Proof.both ℝ _ q453 q405 q750 q775 Cash.Proof.z Cash.Proof.z Cash.Proof.z q857 q858 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q860 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q750 q775) q790 q474 Cash.Proof.z q790 q859 (@Cash.Proof.azl ℝ q6 q790)
                             have q861 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q666 q710) q790
                             have q862 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q852 q853) (Cash.Proof.both _ _ _ _ _ _ _ q856 q860 q861) (@Cash.Proof.aj ℝ _ _ _)
                             have q863 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q848 q849) q862 (@Cash.Proof.aj ℝ _ _ _)
                             have q864 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2467035555442044198876, 17856⟩) (⟨0, 599999994, 0⟩)
                               (⟨0, 2467035566156244091734, 17856⟩) rfl
                             have q865 := @Cash.Proof.aj ℝ q6 q536 (Cash.Proof.leaf ⟨0, 2467035566156244091734, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             have q866 := @Cash.Proof.aj ℝ q6 q389 (Cash.Proof.leaf ⟨0, 99999999, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             let q867 := Cash.Proof.node q536 (Cash.Proof.leaf ⟨0, 2467035566156244091734, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             let q868 := Cash.Proof.node q389 (Cash.Proof.leaf ⟨0, 99999999, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             have q869 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q864 q865) q866 (@Cash.Proof.aj ℝ q6 q867 q868)
                             have q870 := @Cash.Proof.aj ℝ q6 q806 (Cash.Proof.node q867 q868)
                             have q871 := @Cash.Proof.aLeaf ℝ q6 q245 (⟨0, 512, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8704, 0⟩) rfl
                             let q872 := Cash.Proof.leaf ⟨0, 8704, 0⟩ q245
                             have q873 := Cash.Proof.right0 _ _ _ _ _ q871 (@Cash.Proof.aj ℝ q6 q872 q777)
                             let q874 := Cash.Proof.node q872 q777
                             have q875 := Cash.Proof.left0 _ _ _ _ _ q873 (@Cash.Proof.aj ℝ q6 q874 q479)
                             have q876 := @Cash.Proof.aj ℝ q6 q751 (Cash.Proof.node q874 q479)
                             have q877 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q869 q870) (Cash.Proof.right1 _ _ _ _ _ q875 q876) (@Cash.Proof.aj ℝ _ _ _)
                             have q878 := Cash.Proof.both _ _ _ _ _ _ _ q863 q877 (@Cash.Proof.aj ℝ _ _ _)
                             have q879 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q484 q838 q878
                             have q880 := @Cash.Proof.aLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q881 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q882 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q781)
                             have q883 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q93) q172 q880 (Cash.Proof.left0 _ _ _ _ _ q881 q882)
                             have q884 := @Cash.Proof.cLeaf ℝ q6 q781 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q885 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q781) (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ q781) Cash.Proof.z Cash.Proof.z Cash.Proof.z q881 q884
                               (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q886 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
                             have q887 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q781) rfl
                             let q888 := Cash.Proof.leaf ⟨0, 1, 1⟩ q781
                             have q889 := Cash.Proof.mulL _ _ _ _ _ _ q886 q887 (@Cash.Proof.aj ℝ q6 q10 q888)
                             have q890 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q889 (Cash.L.negD _ _ 4 q885 (Cash.L.packD _ _ q883))
                             have q891 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q10 q888) Cash.Proof.Kind.eq q890
                             have q892 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 81920000, 0⟩) (⟨0, 81920000, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
                             have q893 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 81920000, 0⟩) (⟨40960000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q781) rfl
                             let q894 := Cash.Proof.leaf ⟨40960000, 0, 0⟩ q781
                             have q895 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 81920000, 0⟩ q9) q894
                             have q896 := Cash.Proof.heqMul _ _ _ q891 (Cash.Proof.mulL _ _ _ _ _ _ q892 q893 q895)
                             let q898 := Cash.Proof.pre (Cash.L.Lg q69) 1 Cash.Proof.eps
                             let q899 := Cash.Proof.node (Cash.Proof.node q10 q565) (Cash.Proof.leaf ⟨0, 1, 0⟩ q898)
                             have q900 := @Cash.Proof.cLeaf ℝ q6 q564 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q901 := Cash.Proof.both _ _ _ _ _ _ _ q691 q900 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             let q902 := Cash.Proof.leaf ⟨1, 0, 0⟩ q898
                             have q903 := Cash.Proof.left0 _ _ _ _ _ q901 (@Cash.Proof.azl ℝ q6 q902)
                             have q904 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q71) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q69) q202
                               (@Cash.Proof.ajs ℝ q6 q565 q10) q903
                             have q905 := @Cash.L.weaken ℝ _ q69 1 3 rfl (Cash.L.refute _ _ q161)
                             have q907 := fun (q897 : Cash.L.D q899 3) => Cash.L.orClash _ _ _ _ q904 q905 (@Cash.L.negD ℝ _ q899 _ 3 (@Cash.Proof.both ℝ _ _ _ _ q902 _ _ _ (@Cash.Proof.both ℝ _ q10 q565 q700 _ _ _ _ q698 q568
                               (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q898 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q897)
                             have q908 := @Cash.L.unpackD ℝ q6 q899 Cash.Proof.Kind.eq (Cash.L.refute _ _ q907)
                             have q909 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q898) rfl
                             have q910 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
                             have q911 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ q6 q564) rfl
                             let q912 := Cash.Proof.leaf ⟨0, 160000, 0⟩ q9
                             let q913 := Cash.Proof.leaf ⟨0, 160000, 0⟩ q564
                             have q914 := Cash.Proof.mulL _ _ _ _ _ _ q910 q911 (@Cash.Proof.aj ℝ q6 q912 q913)
                             let q915 := Cash.Proof.leaf ⟨160000, 0, 0⟩ q898
                             have q916 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q912 q913) q915
                             have q917 := Cash.Proof.heqMul _ _ _ q908 (Cash.Proof.mulL _ _ _ _ _ _ q914 q909 q916)
                             have q918 := @Cash.Proof.aLeaf ℝ q6 q9 (⟨0, 81920000, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 82080000, 0⟩) rfl
                             let q919 := Cash.Proof.leaf ⟨0, 82080000, 0⟩ q9
                             have q920 := Cash.Proof.right0 _ _ _ _ _ q918 (@Cash.Proof.aj ℝ q6 q919 q913)
                             have q921 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q919 q913) (Cash.Proof.node q894 q915)
                             have q922 := Cash.Proof.both _ _ _ _ _ _ _ q920 (@Cash.Proof.aj ℝ q6 q894 q915) q921
                             have q923 := @Cash.Proof.aLeaf ℝ q6 q487 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q924 := @Cash.Proof.cLeaf ℝ q6 q487 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q925 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q657)
                             have q926 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q52) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q50) q293 q923 (Cash.Proof.left0 _ _ _ _ _ q924 q925)
                             have q927 := @Cash.Proof.cLeaf ℝ q6 q657 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q928 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q487) (Cash.Proof.leaf ⟨1, 0, 0⟩ q657) (Cash.Proof.leaf ⟨2, 0, 0⟩ q487) (Cash.Proof.leaf
                               ⟨0, 1, 0⟩ q657) Cash.Proof.z Cash.Proof.z Cash.Proof.z q924 q927 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q929 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q487) rfl
                             have q930 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q657) rfl
                             let q931 := Cash.Proof.leaf ⟨0, 1, 1⟩ q657
                             have q932 := Cash.Proof.mulL _ _ _ _ _ _ q929 q930 (@Cash.Proof.aj ℝ q6 q488 q931)
                             have q933 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q932 (Cash.L.negD _ _ 4 q928 (Cash.L.packD _ _ q926))
                             have q934 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q488 q931) Cash.Proof.Kind.eq q933
                             have q935 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ q6 q487) rfl
                             have q936 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4096, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q657) rfl
                             let q937 := Cash.Proof.leaf ⟨0, 4096, 0⟩ q487
                             let q938 := Cash.Proof.leaf ⟨2048, 0, 0⟩ q657
                             have q939 := Cash.Proof.mulL _ _ _ _ _ _ q935 q936 (@Cash.Proof.aj ℝ q6 q937 q938)
                             have q940 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q896 q917 q922) (Cash.Proof.heqMul _ _ _ q934 q939) (@Cash.Proof.both ℝ _ _ _ q937 q938 _ _ _
                               (@Cash.Proof.left0 ℝ _ q919 q913 q937 _ _ (@Cash.Proof.ajs ℝ _ q919 q937) (@Cash.Proof.aj ℝ _ _ q913)) (@Cash.Proof.aj ℝ _ _ q938) (@Cash.Proof.aj ℝ _ _ _))
                             have q941 := @Cash.Proof.aLeaf ℝ q6 q898 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q942 := @Cash.Proof.cLeaf ℝ q6 q898 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q943 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q526)
                             have q944 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q69) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q67) q205 q941 (Cash.Proof.left0 _ _ _ _ _ q942 q943)
                             have q945 := @Cash.Proof.cLeaf ℝ q6 q526 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q946 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q898) (Cash.Proof.leaf ⟨1, 0, 0⟩ q526) (Cash.Proof.leaf ⟨2, 0, 0⟩ q898) (Cash.Proof.leaf
                               ⟨0, 1, 0⟩ q526) Cash.Proof.z Cash.Proof.z Cash.Proof.z q942 q945 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q947 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q898) rfl
                             have q948 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q526) rfl
                             let q949 := Cash.Proof.leaf ⟨0, 1, 1⟩ q526
                             have q950 := Cash.Proof.mulL _ _ _ _ _ _ q947 q948 (@Cash.Proof.aj ℝ q6 q902 q949)
                             have q951 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q950 (Cash.L.negD _ _ 4 q946 (Cash.L.packD _ _ q944))
                             have q952 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q902 q949) Cash.Proof.Kind.eq q951
                             have q953 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ q6 q898) rfl
                             have q954 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 160000, 0⟩) (⟨80000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q526) rfl
                             let q955 := Cash.Proof.leaf ⟨0, 160000, 0⟩ q898
                             let q956 := Cash.Proof.leaf ⟨80000, 0, 0⟩ q526
                             have q957 := Cash.Proof.mulL _ _ _ _ _ _ q953 q954 (@Cash.Proof.aj ℝ q6 q955 q956)
                             have q958 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                             have q959 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                             have q960 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             have q961 := Cash.L.log2Lower _ _ q95 (Cash.Proof.left0 _ _ _ _ _ q959 q960)
                             have q962 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q963 := Cash.Proof.both _ _ _ _ _ _ _ q959 q962 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q964 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                             have q965 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q351 rfl
                             have q966 := Cash.Proof.mulL _ _ _ _ _ _ q964 q965 (@Cash.Proof.aj ℝ _ _ _)
                             have q967 := Cash.L.posScaleD _ _ _ 2 q958 q966 (Cash.L.negD _ _ 1 q963 (Cash.L.packD _ _ q961))
                             have q968 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                             have q969 := Cash.Proof.both _ _ _ _ _ _ _ q121 q968 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q970 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                               ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q969 q967)
                             have q971 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨42750469072118553607667513961, 0, 446424999999⟩) (⟨0, 42750469072118553607667513961, 446424999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                             have q972 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨42750469072118553607667513961, 0, 446424999999⟩) (⟨2467035591033843842958, 0, 17856⟩) q351 rfl
                             have q973 := Cash.Proof.mulL _ _ _ _ _ _ q971 q972 (@Cash.Proof.aj ℝ _ _ _)
                             let q975 := Cash.Proof.pre (Cash.L.Lg q38) 1 Cash.Proof.eps
                             let q976 := Cash.Proof.leaf ⟨1, 0, 0⟩ q975
                             let q977 := Cash.Proof.pre (Cash.L.Lg q40) 1 Cash.Proof.eps
                             let q978 := Cash.Proof.node q976 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q977) q251)
                             let q979 := Cash.Proof.leaf ⟨1, 0, 0⟩ q977
                             have q980 := @Cash.Proof.cLeaf ℝ q6 q977 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q981 := Cash.Proof.both _ _ _ _ _ _ _ q980 q249 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q982 := Cash.Proof.left1 _ _ _ _ _ q981 (@Cash.Proof.azr ℝ q6 q976)
                             have q983 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q40) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q55) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q38) q308
                               (@Cash.Proof.aj ℝ q6 q979 q246) q982
                             have q984 := @Cash.L.weaken ℝ _ q38 1 3 rfl (Cash.L.refute _ _ q270)
                             have q985 := fun (q974 : Cash.L.D q978 3) => Cash.L.orClash _ _ _ _ q983 q984 q974
                             have q986 := @Cash.L.unpackD ℝ q6 q978 Cash.Proof.Kind.eq (Cash.L.refute _ _ q985)
                             have q987 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q975) (@Eq.refl Bool true)
                             have q988 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q6 q977) rfl
                             have q989 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q6 q245) rfl
                             have q990 := Cash.Proof.mulL _ _ _ _ _ _ q988 q989 (@Cash.Proof.aj ℝ _ _ _)
                             let q991 := Cash.Proof.leaf ⟨256, 0, 0⟩ q975
                             let q992 := Cash.Proof.leaf ⟨0, 256, 0⟩ q977
                             let q993 := Cash.Proof.leaf ⟨0, 256, 0⟩ q245
                             let q994 := Cash.Proof.node q992 q993
                             have q995 := Cash.Proof.mulL _ _ _ _ _ _ q987 q990 (@Cash.Proof.aj ℝ q6 q991 q994)
                             have q996 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q970 q356 q973) (Cash.Proof.heqMul _ _ _ q986 q995) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q991 q994 _ _ _
                               (@Cash.Proof.aj ℝ _ _ q991) (@Cash.Proof.aj ℝ _ _ q994)) (@Cash.Proof.aj ℝ _ _ _))
                             let q997 := Cash.Proof.node (Cash.Proof.leaf ⟨2467035591033843842958, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q991
                             let q998 := Cash.Proof.node q956 q997
                             have q999 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q956 q997) (@Cash.Proof.aj ℝ q6 q955 q998)
                             let q1000 := Cash.Proof.node q955 q998
                             have q1001 := Cash.Proof.right0 _ _ _ _ _ q999 (@Cash.Proof.aj ℝ q6 q1000 q994)
                             have q1002 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 42750469072118553607667513961, 446424999999⟩ Cash.Proof.eps) (Cash.Proof.node q1000 q994)
                             have q1003 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q952 q957) q996 (Cash.Proof.right1 _ _ _ _ _ q1001 q1002)
                             let q1004 := Cash.Proof.pre (Cash.L.Lg q46) 1 Cash.Proof.eps
                             have q1005 := @Cash.Proof.aLeaf ℝ q6 q1004 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1006 := @Cash.Proof.cLeaf ℝ q6 q1004 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1007 := @Cash.Proof.left1 ℝ _ q378 (Cash.Proof.leaf ⟨0, 2, 0⟩ q1004) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1004) Cash.Proof.z q378 q1006 (@Cash.Proof.azr ℝ q6 q378)
                             have q1008 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q46) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q44) q301 q1005 q1007
                             have q1009 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q376) rfl
                             have q1010 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q6 q1004) (@Eq.refl Bool true)
                             let q1011 := Cash.Proof.leaf ⟨512, 0, 0⟩ q376
                             let q1012 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q1004
                             have q1013 := Cash.Proof.mulL _ _ _ _ _ _ q1009 q1010 (@Cash.Proof.aj ℝ q6 q1011 q1012)
                             have q1014 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1008)) q1013
                             have q1015 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                             have q1016 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q1015 rfl
                             have q1017 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                             have q1018 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q1017 (@Eq.refl Bool true)
                             have q1019 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                             have q1020 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             have q1021 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q95 q102 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl) q1016 q1018 (Cash.Proof.left0 _ _ _ _ _ q1019 q1020)
                               (@Eq.refl Bool true)
                             have q1022 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
                             have q1023 := Cash.Proof.both _ _ _ _ _ _ _ q1019 q1022 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1024 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q351 rfl
                             have q1025 := Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q503 rfl
                             have q1026 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre
                               (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             have q1027 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 248775⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q1024 q1025 q1026) (Cash.L.negD _ _ 1 q1023 (Cash.L.packD _ _ q1021))
                             have q1028 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
                             have q1029 := Cash.Proof.both _ _ _ _ _ _ _ q962 q1028 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1030 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨17857, 0, 248775⟩
                               (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q1029 q1027)
                             have q1031 := @Cash.Proof.hpos ℝ q6 (⟨24877599751224, 0, 17856⟩) rfl
                             have q1032 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨24877599751224, 0, 17856⟩) (⟨0, 24877599751224, 17856⟩) q351 rfl
                             have q1033 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨24877599751224, 0, 17856⟩) (⟨99999999, 0, 0⟩) q503 rfl
                             have q1034 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 24877599751224, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨99999999, 0, 0⟩
                               (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             have q1035 := Cash.Proof.hmul _ _ _ _ _ q1030 q1031 (Cash.Proof.mulL _ _ _ _ _ _ q1032 q1033 q1034)
                             have q1036 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q1014 q1035 (@Cash.Proof.left0 ℝ _ q1011 q1012 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q1011 _ _ (@Cash.Proof.aj ℝ _ q1011 _) (@Cash.Proof.aj ℝ _ _ _))
                               (@Cash.Proof.aj ℝ _ _ q1012))
                             have q1037 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2467035591033843842958, 0, 17856⟩) (⟨0, 24877599751224, 17856⟩)
                               (⟨2467035566156244091734, 0, 17856⟩) rfl
                             have q1038 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2467035566156244091734, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q991
                             let q1039 := Cash.Proof.node (Cash.Proof.leaf ⟨2467035566156244091734, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q991
                             have q1040 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q1037 q1038) (@Cash.Proof.aj ℝ q6 q956 q1039)
                             let q1041 := Cash.Proof.node q956 q1039
                             let q1042 := Cash.Proof.node q1011 (Cash.Proof.leaf ⟨99999999, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             have q1043 := Cash.Proof.right0 _ _ _ _ _ q1040 (@Cash.Proof.aj ℝ q6 q1041 q1042)
                             let q1044 := Cash.Proof.node q1041 q1042
                             have q1045 := Cash.Proof.left1 _ _ _ _ _ q1043 (@Cash.Proof.aj ℝ q6 q955 q1044)
                             let q1046 := Cash.Proof.node q992 q1012
                             have q1047 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q992 q1012) (@Cash.Proof.aj ℝ q6 q1046 q993)
                             let q1048 := Cash.Proof.node q955 q1044
                             let q1049 := Cash.Proof.node q1046 q993
                             have q1050 := Cash.Proof.both _ _ _ _ _ _ _ q1045 q1047 (@Cash.Proof.aj ℝ q6 q1048 q1049)
                             have q1051 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 42750469072118553607667513961, 446424999999⟩ Cash.Proof.eps) (Cash.Proof.node q1048 q1049)
                             have q1052 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1003 q1036 (Cash.Proof.left1 _ _ _ _ _ q1050 q1051)
                             have q1053 := @Cash.Proof.cLeaf ℝ q6 q898 (⟨160000, 0, 0⟩) (⟨0, 160000, 0⟩) rfl
                             have q1054 := @Cash.Proof.left1 ℝ _ q894 q915 q955 Cash.Proof.z q894 q1053 (@Cash.Proof.azr ℝ q6 q894)
                             let q1055 := Cash.Proof.node q894 q938
                             have q1056 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node q894 q915) q938 q955 q894 q1055 q1054 (@Cash.Proof.aj ℝ q6 q894 q938)
                             have q1057 := Cash.Proof.right0 _ _ _ _ _ q1056 (@Cash.Proof.aj ℝ q6 q1055 q1044)
                             let q1058 := Cash.Proof.node q1055 q1044
                             have q1059 := Cash.Proof.right0 _ _ _ _ _ q1057 (@Cash.Proof.aj ℝ q6 q1058 q1049)
                             let q1060 := Cash.Proof.node (Cash.Proof.node q937 q919) q913
                             have q1061 := @Cash.Proof.ajs ℝ q6 q1060 (Cash.Proof.leaf ⟨0, 42750469072118553607667513961, 446424999999⟩ Cash.Proof.eps)
                             have q1062 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 42750469072118553607667513961, 446424999999⟩ Cash.Proof.eps) q1060) (Cash.Proof.node q1058 q1049)
                             have q1063 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q940 q1052 (Cash.Proof.both _ _ _ _ _ _ _ q1061 q1059 q1062)
                             have q1064 := @Cash.Proof.aLeaf ℝ q6 q374 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1065 := @Cash.Proof.cLeaf ℝ q6 q374 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1066 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q374) q979 (Cash.Proof.leaf ⟨2, 0, 0⟩ q374) Cash.Proof.z q979 q1065 (@Cash.Proof.azl ℝ q6 q979)
                             have q1067 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q42) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q40) q306 q1064 q1066
                             have q1068 := @Cash.Proof.cLeaf ℝ q6 q977 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1069 := Cash.Proof.both _ _ _ _ _ _ _ q1065 q1068 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1070 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q374) rfl
                             have q1071 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q977) rfl
                             let q1072 := Cash.Proof.leaf ⟨0, 1, 1⟩ q977
                             have q1073 := Cash.Proof.mulL _ _ _ _ _ _ q1070 q1071 (@Cash.Proof.aj ℝ q6 q375 q1072)
                             have q1074 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1073 (Cash.L.negD _ _ 4 q1069 (Cash.L.packD _ _ q1067))
                             have q1075 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q375 q1072) Cash.Proof.Kind.eq q1074
                             have q1076 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q6 q374) rfl
                             have q1077 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q977) rfl
                             let q1078 := Cash.Proof.leaf ⟨0, 512, 0⟩ q374
                             let q1079 := Cash.Proof.leaf ⟨256, 0, 0⟩ q977
                             have q1080 := Cash.Proof.mulL _ _ _ _ _ _ q1076 q1077 (@Cash.Proof.aj ℝ q6 q1078 q1079)
                             have q1081 := @Cash.Proof.aLeaf ℝ q6 q688 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1082 := @Cash.Proof.cLeaf ℝ q6 q688 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q1083 := Cash.Proof.pre (Cash.L.Lg q81) 1 Cash.Proof.eps
                             let q1084 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1083
                             have q1085 := Cash.Proof.left0 _ _ _ _ _ q1082 (@Cash.Proof.azl ℝ q6 q1084)
                             have q1086 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q83) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q81) q187 q1081 q1085
                             have q1087 := @Cash.Proof.cLeaf ℝ q6 q1083 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1088 := Cash.Proof.both _ _ _ _ _ _ _ q1082 q1087 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1089 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q688) rfl
                             have q1090 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1083) rfl
                             have q1091 := Cash.Proof.mulL _ _ _ _ _ _ q1089 q1090 (@Cash.Proof.aj ℝ _ q692 _)
                             have q1092 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1091 (Cash.L.negD _ _ 4 q1088 (Cash.L.packD _ _ q1086))
                             have q1093 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q692 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1083)) Cash.Proof.Kind.eq q1092
                             have q1094 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ q6 q688) rfl
                             have q1095 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5120000, 0⟩) (⟨2560000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1083) rfl
                             have q1096 := Cash.Proof.mulL _ _ _ _ _ _ q1094 q1095 (@Cash.Proof.aj ℝ _ _ _)
                             let q1098 := Cash.Proof.node q661 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1004) q246)
                             have q1099 := @Cash.Proof.cLeaf ℝ q6 q660 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q1100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1004
                             have q1101 := Cash.Proof.left1 _ _ _ _ _ q249 (@Cash.Proof.azr ℝ q6 q1100)
                             have q1102 := Cash.Proof.both _ _ _ _ _ _ _ q1099 q1101 (@Cash.Proof.azl ℝ q6 q1100)
                             have q1103 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q48) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q55) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q46) q298
                               (@Cash.Proof.aj ℝ q6 q661 q246) q1102
                             have q1104 := @Cash.L.weaken ℝ _ q46 1 3 rfl (Cash.L.refute _ _ q262)
                             have q1105 := @Cash.Proof.cLeaf ℝ q6 q660 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1106 := @Cash.Proof.cLeaf ℝ q6 q1004 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q1107 := @Cash.Proof.cLeaf ℝ q6 q245 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1108 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1004) q246 q1100 q251 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1106 q1107 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1109 := Cash.Proof.both _ _ _ _ _ _ _ q1105 q1108 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1111 := fun (q1097 : Cash.L.D q1098 3) => Cash.L.orClash _ _ _ _ q1103 q1104 (Cash.L.negD _ _ _ q1109 q1097)
                             have q1112 := @Cash.L.unpackD ℝ q6 q1098 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1111)
                             have q1113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q6 q660) rfl
                             have q1114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1004) rfl
                             have q1115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q6 q245) rfl
                             let q1116 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q1004
                             let q1117 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q245
                             have q1118 := Cash.Proof.mulL _ _ _ _ _ _ q1114 q1115 (@Cash.Proof.aj ℝ q6 q1116 q1117)
                             let q1119 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q660
                             have q1120 := @Cash.Proof.aj ℝ q6 q1119 (Cash.Proof.node q1116 q1117)
                             have q1121 := Cash.Proof.heqMul _ _ _ q1112 (Cash.Proof.mulL _ _ _ _ _ _ q1113 q1118 q1120)
                             let q1123 := Cash.Proof.node q10 (Cash.Proof.node q1084 (Cash.Proof.leaf ⟨0, 1, 0⟩ q743))
                             have q1124 := @Cash.Proof.cLeaf ℝ q6 q1083 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q1125 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q743)
                             have q1126 := Cash.Proof.both _ _ _ _ _ _ _ q691 (Cash.Proof.left0 _ _ _ _ _ q1124 q1125) q1125
                             have q1127 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q81) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q79) q189
                               (@Cash.Proof.ajs ℝ q6 q1084 q10) q1126
                             have q1128 := @Cash.L.weaken ℝ _ q79 1 3 rfl (Cash.L.refute _ _ q151)
                             have q1129 := @Cash.Proof.cLeaf ℝ q6 q743 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q1130 := @Cash.Proof.both ℝ _ q1084 (Cash.Proof.leaf ⟨0, 1, 0⟩ q743) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1083) (Cash.Proof.leaf ⟨1, 0, 0⟩ q743) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1087 q1129
                               (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1131 := Cash.Proof.both _ _ _ _ _ _ _ q698 q1130 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1133 := fun (q1122 : Cash.L.D q1123 3) => Cash.L.orClash _ _ _ _ q1127 q1128 (Cash.L.negD _ _ _ q1131 q1122)
                             have q1134 := @Cash.L.unpackD ℝ q6 q1123 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1133)
                             have q1135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
                             have q1136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1083) rfl
                             have q1137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q743) rfl
                             let q1138 := Cash.Proof.leaf ⟨0, 2560000, 0⟩ q1083
                             let q1139 := Cash.Proof.leaf ⟨2560000, 0, 0⟩ q743
                             have q1140 := Cash.Proof.mulL _ _ _ _ _ _ q1136 q1137 (@Cash.Proof.aj ℝ q6 q1138 q1139)
                             let q1141 := Cash.Proof.leaf ⟨0, 2560000, 0⟩ q9
                             have q1142 := @Cash.Proof.aj ℝ q6 q1141 (Cash.Proof.node q1138 q1139)
                             have q1143 := Cash.Proof.heqMul _ _ _ q1134 (Cash.Proof.mulL _ _ _ _ _ _ q1135 q1140 q1142)
                             let q1144 := Cash.Proof.node q1116 q1139
                             have q1145 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1116 q1139) (@Cash.Proof.aj ℝ q6 q1138 q1144)
                             let q1146 := Cash.Proof.node q1138 q1144
                             have q1147 := Cash.Proof.left0 _ _ _ _ _ q1145 (@Cash.Proof.aj ℝ q6 q1146 q1117)
                             have q1148 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1141 q1119) (Cash.Proof.node q1146 q1117)
                             have q1149 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1119 q1141) q1147 q1148
                             let q1150 := Cash.Proof.leaf ⟨0, 5120000, 0⟩ q688
                             let q1151 := Cash.Proof.node q1119 q1150
                             have q1152 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1150 q1119) (@Cash.Proof.aj ℝ q6 q1141 q1151)
                             have q1153 := @Cash.Proof.cLeaf ℝ q6 q1083 (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) rfl
                             have q1154 := @Cash.Proof.right0 ℝ _ q1138 q1144 (Cash.Proof.leaf ⟨2560000, 0, 0⟩ q1083) Cash.Proof.z q1144 q1153 (@Cash.Proof.azl ℝ q6 q1144)
                             have q1155 := Cash.Proof.right0 _ _ _ _ _ q1154 (@Cash.Proof.aj ℝ q6 q1144 q1117)
                             have q1156 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1141 q1151) (Cash.Proof.node q1144 q1117)
                             have q1157 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q1093 q1096) (Cash.Proof.hadd _ _ _ _ _ q1121 q1143 q1149) (Cash.Proof.both _ _ _ _ _ _ _ q1152 q1155 q1156)
                             have q1158 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q1075 q1080) q1157 (@Cash.Proof.both ℝ _ q1078 q1079 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q1078 _)
                               (@Cash.Proof.right0 ℝ _ q1144 q1117 q1079 _ _ (@Cash.Proof.aj ℝ _ q1079 q1144) (@Cash.Proof.aj ℝ _ _ q1117)) (@Cash.Proof.aj ℝ _ _ _))
                             have q1161 := fun (q1159 : Cash.L.D q252 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q55) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q58) q244 q247 _ _ 5 2
                               (@Cash.L.topD ℝ q6 q55) (Cash.L.refute _ _ q237) q243 (@Cash.L.negD ℝ _ q252 _ 1 q250 q1159) rfl
                             have q1162 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q234 q246) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q250 (Cash.L.refute _ _ q1161))
                             have q1163 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q6 q227) rfl
                             have q1164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q245) rfl
                             have q1165 := Cash.Proof.mulL _ _ _ _ _ _ q1163 q1164 (@Cash.Proof.aj ℝ _ _ _)
                             have q1166 := Cash.Proof.hmul _ _ _ _ _ q1162 (@Cash.Proof.hpos ℝ q6 (⟨10000, 0, 0⟩) rfl) q1165
                             have q1167 := @Cash.Proof.aLeaf ℝ q6 q784 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1168 := @Cash.Proof.cLeaf ℝ q6 q784 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1169 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q784) q756 (Cash.Proof.leaf ⟨2, 0, 0⟩ q784) Cash.Proof.z q756 q1168 (@Cash.Proof.azl ℝ q6 q756)
                             have q1170 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q91) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q89) q177 q1167 q1169
                             have q1171 := Cash.Proof.both _ _ _ _ _ _ _ q1168 q764 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1172 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q784) rfl
                             have q1173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q755) rfl
                             let q1174 := Cash.Proof.leaf ⟨0, 1, 1⟩ q755
                             have q1175 := Cash.Proof.mulL _ _ _ _ _ _ q1172 q1173 (@Cash.Proof.aj ℝ q6 q785 q1174)
                             have q1176 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1175 (Cash.L.negD _ _ 4 q1171 (Cash.L.packD _ _ q1170))
                             have q1177 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q785 q1174) Cash.Proof.Kind.eq q1176
                             have q1178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20480000, 0⟩) (⟨0, 20480000, 0⟩) (@Cash.Proof.epsR ℝ q6 q784) rfl
                             have q1179 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20480000, 0⟩) (⟨10240000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q755) rfl
                             let q1180 := Cash.Proof.leaf ⟨0, 20480000, 0⟩ q784
                             let q1181 := Cash.Proof.leaf ⟨10240000, 0, 0⟩ q755
                             have q1182 := Cash.Proof.mulL _ _ _ _ _ _ q1178 q1179 (@Cash.Proof.aj ℝ q6 q1180 q1181)
                             have q1183 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1166 (Cash.Proof.heqMul _ _ _ q1177 q1182) (@Cash.Proof.both ℝ _ _ _ q1180 q1181 _ _ _ (@Cash.Proof.aj ℝ _ _ q1180) (@Cash.Proof.aj ℝ _ _ q1181)
                               (@Cash.Proof.aj ℝ _ _ _))
                             let q1185 := Cash.Proof.node q364 (Cash.Proof.node q246 (Cash.Proof.leaf ⟨0, 1, 0⟩ q457))
                             have q1186 := @Cash.Proof.cLeaf ℝ q6 q363 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q1187 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q457)
                             have q1188 := Cash.Proof.both _ _ _ _ _ _ _ q1186 (Cash.Proof.left0 _ _ _ _ _ q249 q1187) q1187
                             have q1189 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q30) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q55) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q28) q321
                               (@Cash.Proof.aj ℝ q6 q364 q246) q1188
                             have q1190 := @Cash.L.weaken ℝ _ q28 1 3 rfl (Cash.L.refute _ _ q280)
                             have q1191 := @Cash.Proof.cLeaf ℝ q6 q363 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1192 := @Cash.Proof.cLeaf ℝ q6 q457 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q1193 := @Cash.Proof.both ℝ _ q246 (Cash.Proof.leaf ⟨0, 1, 0⟩ q457) q251 (Cash.Proof.leaf ⟨1, 0, 0⟩ q457) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1107 q1192 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1194 := Cash.Proof.both _ _ _ _ _ _ _ q1191 q1193 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1196 := fun (q1184 : Cash.L.D q1185 3) => Cash.L.orClash _ _ _ _ q1189 q1190 (Cash.L.negD _ _ _ q1194 q1184)
                             have q1197 := @Cash.L.unpackD ℝ q6 q1185 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1196)
                             have q1198 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q6 q363) rfl
                             have q1199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q6 q245) rfl
                             have q1200 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q457) rfl
                             let q1201 := Cash.Proof.leaf ⟨0, 16, 0⟩ q245
                             let q1202 := Cash.Proof.leaf ⟨16, 0, 0⟩ q457
                             have q1203 := Cash.Proof.mulL _ _ _ _ _ _ q1199 q1200 (@Cash.Proof.aj ℝ q6 q1201 q1202)
                             let q1204 := Cash.Proof.leaf ⟨0, 16, 0⟩ q363
                             have q1205 := @Cash.Proof.aj ℝ q6 q1204 (Cash.Proof.node q1201 q1202)
                             have q1206 := Cash.Proof.heqMul _ _ _ q1197 (Cash.Proof.mulL _ _ _ _ _ _ q1198 q1203 q1205)
                             have q1207 := @Cash.Proof.aLeaf ℝ q6 q975 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1208 := @Cash.Proof.cLeaf ℝ q6 q975 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1209 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q421)
                             have q1210 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q38) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q36) q311 q1207 (Cash.Proof.left0 _ _ _ _ _ q1208 q1209)
                             have q1211 := @Cash.Proof.cLeaf ℝ q6 q421 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1212 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q975) (Cash.Proof.leaf ⟨1, 0, 0⟩ q421) (Cash.Proof.leaf ⟨2, 0, 0⟩ q975) (Cash.Proof.leaf
                               ⟨0, 1, 0⟩ q421) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1208 q1211 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1213 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q975) rfl
                             have q1214 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q421) rfl
                             let q1215 := Cash.Proof.leaf ⟨0, 1, 1⟩ q421
                             have q1216 := Cash.Proof.mulL _ _ _ _ _ _ q1213 q1214 (@Cash.Proof.aj ℝ q6 q976 q1215)
                             have q1217 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1216 (Cash.L.negD _ _ 4 q1212 (Cash.L.packD _ _ q1210))
                             have q1218 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q976 q1215) Cash.Proof.Kind.eq q1217
                             have q1219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q6 q975) rfl
                             have q1220 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q421) rfl
                             let q1221 := Cash.Proof.leaf ⟨0, 256, 0⟩ q975
                             let q1222 := Cash.Proof.leaf ⟨128, 0, 0⟩ q421
                             have q1223 := Cash.Proof.mulL _ _ _ _ _ _ q1219 q1220 (@Cash.Proof.aj ℝ q6 q1221 q1222)
                             let q1224 := Cash.Proof.node q1202 q1222
                             have q1225 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1202 q1222) (@Cash.Proof.aj ℝ q6 q1201 q1224)
                             let q1226 := Cash.Proof.node q1201 q1224
                             have q1227 := Cash.Proof.right1 _ _ _ _ _ q1225 (@Cash.Proof.aj ℝ q6 q1221 q1226)
                             have q1228 := @Cash.Proof.aj ℝ q6 q1204 (Cash.Proof.node q1221 q1226)
                             have q1229 := Cash.Proof.hadd _ _ _ _ _ q1206 (Cash.Proof.heqMul _ _ _ q1218 q1223) (Cash.Proof.left1 _ _ _ _ _ q1227 q1228)
                             have q1230 := @Cash.Proof.aLeaf ℝ q6 q245 (⟨10000, 0, 0⟩) (⟨0, 16, 0⟩) (⟨9984, 0, 0⟩) rfl
                             let q1231 := Cash.Proof.leaf ⟨9984, 0, 0⟩ q245
                             have q1232 := Cash.Proof.left0 _ _ _ _ _ q1230 (@Cash.Proof.aj ℝ q6 q1231 q1181)
                             let q1233 := Cash.Proof.node q1231 q1181
                             have q1234 := Cash.Proof.right0 _ _ _ _ _ q1232 (@Cash.Proof.aj ℝ q6 q1233 q1224)
                             let q1235 := Cash.Proof.node q1233 q1224
                             have q1236 := Cash.Proof.right1 _ _ _ _ _ q1234 (@Cash.Proof.aj ℝ q6 q1221 q1235)
                             let q1237 := Cash.Proof.leaf ⟨0, 10000, 0⟩ q227
                             let q1238 := Cash.Proof.node q1237 q1180
                             have q1239 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1204 q1238) (Cash.Proof.node q1221 q1235)
                             have q1240 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1238 q1204) q1236 q1239
                             have q1241 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1183 q1229 q1240
                             have q1242 := @Cash.Proof.aLeaf ℝ q6 q245 (⟨0, 1024, 0⟩) (⟨9984, 0, 0⟩) (⟨8960, 0, 0⟩) rfl
                             let q1243 := Cash.Proof.leaf ⟨8960, 0, 0⟩ q245
                             have q1244 := Cash.Proof.right0 _ _ _ _ _ q1242 (@Cash.Proof.aj ℝ q6 q1243 q1181)
                             let q1245 := Cash.Proof.node q1243 q1181
                             have q1246 := Cash.Proof.right0 _ _ _ _ _ q1244 (@Cash.Proof.aj ℝ q6 q1245 q1224)
                             let q1247 := Cash.Proof.node q1079 q1144
                             let q1248 := Cash.Proof.node q1245 q1224
                             have q1249 := Cash.Proof.left1 _ _ _ _ _ q1246 (@Cash.Proof.aj ℝ q6 q1247 q1248)
                             let q1250 := Cash.Proof.node q1247 q1248
                             have q1251 := Cash.Proof.right1 _ _ _ _ _ q1249 (@Cash.Proof.aj ℝ q6 q1221 q1250)
                             let q1252 := Cash.Proof.node q1141 q1237
                             let q1253 := Cash.Proof.node q1151 q1180
                             have q1254 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1141 q1237) (@Cash.Proof.aj ℝ q6 q1151 q1180) (@Cash.Proof.aj ℝ q6 q1252 q1253)
                             let q1255 := Cash.Proof.node q1204 q1078
                             let q1256 := Cash.Proof.node q1252 q1253
                             have q1257 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1078 q1204) q1254 (@Cash.Proof.aj ℝ q6 q1255 q1256)
                             have q1258 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1255 q1256) (Cash.Proof.node q1221 q1250)
                             have q1259 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q1158 q1241 (Cash.Proof.both _ _ _ _ _ _ _ q1257 q1251 q1258)
                             have q1260 := @Cash.Proof.aLeaf ℝ q6 q9 (⟨0, 82080000, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 84640000, 0⟩) rfl
                             let q1261 := Cash.Proof.leaf ⟨0, 84640000, 0⟩ q9
                             have q1262 := Cash.Proof.left1 _ _ _ _ _ q1260 (@Cash.Proof.aj ℝ q6 q937 q1261)
                             let q1263 := Cash.Proof.node q937 q1261
                             let q1264 := Cash.Proof.node q1237 q913
                             have q1265 := Cash.Proof.both _ _ _ _ _ _ _ q1262 (@Cash.Proof.ajs ℝ q6 q913 q1237) (@Cash.Proof.aj ℝ q6 q1263 q1264)
                             let q1266 := Cash.Proof.node q1263 q1264
                             have q1267 := Cash.Proof.right0 _ _ _ _ _ q1265 (@Cash.Proof.aj ℝ q6 q1266 q1253)
                             have q1268 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 42750469072118553607667513961, 446424999999⟩ Cash.Proof.eps) q1204
                             let q1269 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 42750469072118553607667513961, 446424999999⟩ Cash.Proof.eps) q1204
                             have q1270 := Cash.Proof.right0 _ _ _ _ _ q1268 (@Cash.Proof.aj ℝ q6 q1269 q1078)
                             have q1271 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1269 q1078) (Cash.Proof.node q1266 q1253)
                             have q1272 := @Cash.Proof.cLeaf ℝ q6 q975 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                             have q1273 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨2467035566156244091734, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             have q1274 := @Cash.Proof.aj ℝ q6 q956 (Cash.Proof.leaf ⟨2467035566156244091734, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             have q1275 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1272 q1273) q1274
                             let q1276 := Cash.Proof.node q956 (Cash.Proof.leaf ⟨2467035566156244091734, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             have q1277 := Cash.Proof.left0 _ _ _ _ _ q1275 (@Cash.Proof.aj ℝ q6 q1276 q1042)
                             have q1278 := @Cash.Proof.aj ℝ q6 q1055 (Cash.Proof.node q1276 q1042)
                             have q1279 := @Cash.Proof.cLeaf ℝ q6 q977 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                             have q1280 := @Cash.Proof.cLeaf ℝ q6 q1004 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                             have q1281 := @Cash.Proof.right0 ℝ _ q1116 q1139 q1012 Cash.Proof.z q1139 q1280 (@Cash.Proof.azl ℝ q6 q1139)
                             have q1282 := @Cash.Proof.both ℝ _ q992 q1012 q1079 q1144 Cash.Proof.z q1139 q1139 q1279 q1281 (@Cash.Proof.azl ℝ q6 q1139)
                             have q1283 := @Cash.Proof.aLeaf ℝ q6 q245 (⟨0, 256, 0⟩) (⟨8960, 0, 0⟩) (⟨8704, 0, 0⟩) rfl
                             let q1284 := Cash.Proof.leaf ⟨8704, 0, 0⟩ q245
                             have q1285 := Cash.Proof.right0 _ _ _ _ _ q1283 (@Cash.Proof.aj ℝ q6 q1284 q1181)
                             let q1286 := Cash.Proof.node q1284 q1181
                             have q1287 := Cash.Proof.right0 _ _ _ _ _ q1285 (@Cash.Proof.aj ℝ q6 q1286 q1224)
                             have q1288 := @Cash.Proof.aj ℝ q6 q1139 (Cash.Proof.node q1286 q1224)
                             have q1289 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1277 q1278) (Cash.Proof.both _ _ _ _ _ _ _ q1282 q1287 q1288) (@Cash.Proof.aj ℝ _ _ _)
                             have q1290 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1270 q1267 q1271) q1289 (@Cash.Proof.aj ℝ _ _ _)
                             have q1291 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1063 q1259 q1290
                             have q1292 := @Cash.Proof.cLeaf ℝ q6 q487 (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) rfl
                             have q1293 := @Cash.Proof.aLeaf ℝ q6 q9 (⟨84639999, 0, 0⟩) (⟨0, 84640000, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1294 := @Cash.Proof.both ℝ _ q493 q812 q937 q1261 Cash.Proof.z q700 q700 q1292 q1293 (@Cash.Proof.azl ℝ q6 q700)
                             have q1295 := @Cash.Proof.cLeaf ℝ q6 q227 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
                             have q1296 := @Cash.Proof.cLeaf ℝ q6 q564 (⟨160000, 0, 0⟩) (⟨0, 160000, 0⟩) rfl
                             have q1297 := @Cash.Proof.left1 ℝ _ q560 q579 q913 Cash.Proof.z q560 q1296 (@Cash.Proof.azr ℝ q6 q560)
                             have q1298 := @Cash.Proof.both ℝ _ q540 q603 q1237 q913 Cash.Proof.z q560 q560 q1295 q1297 (@Cash.Proof.azl ℝ q6 q560)
                             let q1299 := Cash.Proof.node q700 q560
                             have q1300 := @Cash.Proof.both ℝ _ q818 (Cash.Proof.node q540 q603) q1263 q1264 q700 q560 q1299 q1294 q1298 (@Cash.Proof.aj ℝ q6 q700 q560)
                             have q1301 := @Cash.Proof.cLeaf ℝ q6 q660 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                             have q1302 := @Cash.Proof.cLeaf ℝ q6 q688 (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) rfl
                             have q1303 := @Cash.Proof.both ℝ _ q666 q710 q1119 q1150 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1301 q1302 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1304 := @Cash.Proof.cLeaf ℝ q6 q784 (⟨20480000, 0, 0⟩) (⟨0, 20480000, 0⟩) rfl
                             have q1305 := @Cash.Proof.both ℝ _ (Cash.Proof.node q666 q710) q790 q1151 q1180 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1303 q1304 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1306 := Cash.Proof.both _ _ _ _ _ _ _ q1300 q1305 (@Cash.Proof.azr ℝ q6 q1299)
                             have q1307 := @Cash.Proof.cLeaf ℝ q6 q374 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                             have q1308 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨42750469072118553607667513961, 0, 446424999999⟩) (⟨0, 42750469072118553607667513961, 446424999999⟩) rfl
                             have q1309 := @Cash.Proof.cLeaf ℝ q6 q363 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                             have q1310 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨42750469072118553607667513961, 0, 446424999999⟩ Cash.Proof.eps) q369 (Cash.Proof.leaf
                               ⟨0, 42750469072118553607667513961, 446424999999⟩ Cash.Proof.eps) q1204 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1308 q1309 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1311 := Cash.Proof.both _ _ _ _ _ _ _ q1310 q1307 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1312 := Cash.Proof.both _ _ _ _ _ _ _ q1311 q1306 (@Cash.Proof.azl ℝ q6 q1299)
                             have q1313 := @Cash.Proof.cLeaf ℝ q6 q781 (⟨0, 40960000, 0⟩) (⟨40960000, 0, 0⟩) rfl
                             have q1314 := @Cash.Proof.cLeaf ℝ q6 q657 (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) rfl
                             have q1315 := @Cash.Proof.both ℝ _ q791 q667 q894 q938 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1313 q1314 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1316 := @Cash.Proof.cLeaf ℝ q6 q526 (⟨0, 80000, 0⟩) (⟨80000, 0, 0⟩) rfl
                             have q1317 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2467035566156244091734, 17856⟩) (⟨2467035566156244091734, 0, 17856⟩) rfl
                             have q1318 := @Cash.Proof.both ℝ _ q536 (Cash.Proof.leaf ⟨0, 2467035566156244091734, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q956 (Cash.Proof.leaf
                               ⟨2467035566156244091734, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1316 q1317
                               (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1319 := @Cash.Proof.cLeaf ℝ q6 q376 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                             have q1320 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 99999999, 0⟩) (⟨99999999, 0, 0⟩) rfl
                             have q1321 := Cash.Proof.both _ _ _ _ _ _ _ q1319 q1320 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1322 := Cash.Proof.both _ _ _ _ _ _ _ q1318 q1321 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1323 := @Cash.Proof.both ℝ _ q806 (Cash.Proof.node q867 q868) q1055 (Cash.Proof.node q1276 q1042) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1315 q1322 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1324 := @Cash.Proof.cLeaf ℝ q6 q743 (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) rfl
                             have q1325 := @Cash.Proof.cLeaf ℝ q6 q245 (⟨0, 8704, 0⟩) (⟨8704, 0, 0⟩) rfl
                             have q1326 := @Cash.Proof.cLeaf ℝ q6 q755 (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) rfl
                             have q1327 := Cash.Proof.both _ _ _ _ _ _ _ q1325 q1326 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1328 := @Cash.Proof.cLeaf ℝ q6 q457 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                             have q1329 := @Cash.Proof.cLeaf ℝ q6 q421 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                             have q1330 := @Cash.Proof.both ℝ _ q467 q431 q1202 q1222 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1328 q1329 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1331 := @Cash.Proof.both ℝ _ q874 q479 q1286 q1224 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1327 q1330 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1332 := @Cash.Proof.both ℝ _ q751 (Cash.Proof.node q874 q479) q1139 (Cash.Proof.node q1286 q1224) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1324 q1331 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1333 := Cash.Proof.both _ _ _ _ _ _ _ q1323 q1332 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1334 := Cash.Proof.both _ _ _ _ _ _ _ q1312 q1333 (@Cash.Proof.azr ℝ q6 q1299)
                             have q1335 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q879 q1291 q1334
                             have q1336 := Cash.Proof.both _ _ _ _ _ _ _ q698 q554 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                             have q1338 := fun (q1 : ¬q3 ≤ q4) => have q342 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 q4 q8 _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normNeg ℝ _ q4 q16 _
                               (@Cash.Proof.normAtom ℝ q6 q4) q338) (@Cash.Proof.aj ℝ _ q8 _)) (Cash.Proof.negLE _ _ _ q1) :); have q344 := (fun (q5 : Cash.L.D q13 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                               (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) (@Cash.L.linkGiven ℝ _ _ q4 _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ q8 _ _ _ q8 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                               (@Cash.Proof.azr ℝ _ q8)) (@Cash.Proof.left1 ℝ _ q10 q12 _ _ q10 (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) (@Cash.Proof.azr ℝ _ q10)) _ _ 1 _ (@Cash.L.topD ℝ q6 q8) (Cash.L.refute _ _ q341)
                               (Cash.L.packD _ _ q342) q5 rfl :); have q345 := (@Cash.L.unpackD ℝ q6 q13 Cash.Proof.Kind.gt (Cash.L.refute _ _ q344) :); have q1337 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q345 q1335 q1336 :);
                               (Cash.Proof.hfalse q1337 :)
                             exact Classical.byContradiction q1338)⟩
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := s z
   let q3 := Scale.v z.G
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
   let q10 := q2⁻¹
   have q11 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => N z) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3 (fun h => q10) fun h => Tropic.Op.sub q6
     (N z) q10)) }) 0 q7 11 rfl rfl
   have q12 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.ofOne _ _ _ q11)
   have q16 := fun (q14 : ¬Tropic.Good q6 true false q10) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) (And.left this) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q2 q10 rfl _ _)
     (@Tropic.Step.sign_cover q6 q10 q14))
   have q17 := Iff.mp (Tropic.Step.inv_good q6 q2 q10 rfl true false) (Classical.byContradiction q16)
   have q26 := fun (q22 : Tropic.Good q6 false false q2) => have q23 := (Iff.mpr (Tropic.Step.inv_good q6 q2 q10 rfl false false) q22 :); have q24 := (Iff.mp (Tropic.Step.inv_good q6 q2 q10 rfl true true)
     (Tropic.Step.of_zero q6 q10 true q23) :); (@Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) (And.left this) q24 :)
   have q27 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => N z) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3 (fun h => q10) fun h => Tropic.Op.sub q6
     (N z) q10)) }) 2 q2 11 rfl rfl
   have q28 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => N z) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3 (fun h => q10) fun h => Tropic.Op.sub q6
     (N z) q10)) }) 3 q10 11 rfl rfl
   have q29 := Tropic.Mag.ofInv _ _ _ _ q27 _ _ q28 (@Eq.refl (Obj.El (fixed ℝ)) q10) q26
   have q30 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q29)
   have q32 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => N z) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3 (fun h => q10) fun h => Tropic.Op.sub q6 (N z) q10)) }) 4
     (Tropic.Op.sub q6 (N z) q10) 11 rfl rfl
   have q33 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (N z) q10)) (Tropic.Op.leSub q6 (N z) q10) (And.right this)
   have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (N z) q7) (@Iff.refl _) (@And.right _ _ (@N_size z))
   have q39 := fun (q36 : Tropic.Good q6 true true (N z)) => have q37 := (Tropic.Step.sign_zero q6 (N z) (@And.left _ _ (@N_size z)) q36 :); (Tropic.Step.cmp_z _ _ _ _ q38 q37 :)
   have q41 := fun (q31 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) (N z) q10) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q28 q31) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ (N z) _ _ _ q32 q33) :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ _ _ (@Tropic.Lin.radd q6 _ _ _
     (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) q10 _ q28 _ _ (@Tropic.spot_intro q6 _ 1 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q10))) _ q34 :);
     (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => N z) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3 (fun h => q10) fun h => Tropic.Op.sub q6 (N z) q10)) }) true (N z) true
        (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) q35 0 (@Tropic.checked q6 _ _ 11 rfl rfl) q39 :)
   have q42 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 _ 11 rfl rfl) _ _ q28 (Classical.byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q6 q3)
   have q44 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => N z) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3 (fun h => q10) fun h => Tropic.Op.sub q6 (N z) q10)) }) 1
     (N z) 11 rfl rfl
   have q45 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => N z) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3 (fun h => q10) fun h => Tropic.Op.sub q6 (N z) q10)) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
   have q47 := fun (q1 : ¬(0 ≤ q2 ∧ Much q3 q2 1)) => have q19 := (fun (q13 : ¬Tropic.Cmp q6 q3 q7 q2) => have q18 := (@And.intro (0 ≤ q2) (Much q3 q2 1) q17 (@Iff.mpr _ _ (@Iff.refl _) q13) :); (q1 q18 :) :);
     have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q6 _ 2 q2 11 rfl rfl) (Classical.byContradiction q19) q9 (Tropic.Mag.rootMark q6 q3) :); have q21 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q12 2) _ q20 :); have q43 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q30 _ q42) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q44 q38 q9 _ q43 q45 :); (Tropic.Mag.finish _ _ q46 :)
   exact Classical.byContradiction q47)

def Pad : NSA.Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Pad (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))
instance : Zero z.Pad := ⟨(@Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Pad (delta% ρ.2).toScenery) (fun (ρ : (_ : PUnit.{1}) × Production) => @OfNat.ofNat (Scenery.Pad (delta% ρ.2).toScenery) (nat_lit 0)
  (@Fin.instOfNat (delta% ρ.2).pad (((fun hpb0 => (by
                              (set_option backward.isDefEq.respectTransparency false in
                               exact Scenery.pad_pos hpb0.snd.toScenery))) : ∀ (ρ : (_ : PUnit.{1}) × Production), NeZero (delta% ρ.2).pad) ρ) (nat_lit 0))) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) (Pad z) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                 (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1
                                 ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Pad ρ.2.toScenery) (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Pad z) (fun i =>
                                 ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q7 :)
                               exact Transfer.doneClose _ _ q9)))⟩

@[simp] theorem card_pad : hcard z.Pad = z.pad := by
  (suffices q0 : ∀ (capture : Production), Nat.card (Scenery.Pad capture.toScenery) = capture.pad from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := fun (q8 : ShelfModel.Stage) => have q13 := (fun (q9 : ShelfModel.Sample → Production) (q10 : Rep q8 z.p q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q9
        (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.pad) _ (fixed ℕ) _ q11 (@Transfer.tr_std q8 Type ℕ) :); (Transfer.doneBase q8 _ q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 2) Production) q13 :)
      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Pad z) _ (fun i =>
        Scenery.Pad (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Pad z)) _ q6 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q4 :);
        have q17 := (Transfer.tr_eq _ _ (hcard (Pad z)) (pad z) _ _ q7 q16 :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q20 :)
      exact Transfer.doneClose _ _ q22); intro capture); simp [Scenery.Pad]

instance : HFinite z.Pad := by (suffices q0 : ∀ (capture : Production), Finite (Scenery.Pad capture.toScenery) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                     (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q4 :); have q6 := (Transfer.Prog.models_push _
                                     (fun ρ => Type) (GermKit.U.standard Type) _ (Pad z) _ (fun i => Scenery.Pad (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                     Finite ρ.2) _ _ q6 :); have q9 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (Pad z)) _ q7) (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q10 :)
                                   exact Transfer.doneClose _ _ q12); intro capture); exact inferInstance

variable [z.Airy]

theorem dimensions :
    1 ≤ (z.pad : ℝˢ) ∧ 1 ≤ z.width ∧ z.volume = z.pad * z.width ∧ z.G.Mod z.volume :=
  ⟨by (suffices q0 : ∀ (P : Production), @LE.le ℝ _ 1 (Nat.cast P.pad) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → Production) (q9 : Rep q7 z.p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q8
            (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.pad) _ (fixed ℕ) _ q10 (@Transfer.tr_std q7 Type ℕ) :); (Transfer.doneBase q7 _ q11 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Production) q12 :)
          have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q24 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
            have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 1) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Production)
            (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q15 :);
            have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (pad z) _ (fun i => (q2 (q4.run i)).pad) (@Transfer.Prog.models_empty q4.stage) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hnatCast._proof_1 ℝ Real.instNatCast (pad z)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (pad z)) _ (fun i => Nat.cast (q2 (q4.run i)).pad) q6 q18 :);
            have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 (q2 (q4.run q21)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q20 q22) :) :);
            (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q26 :)
          exact Transfer.doneClose _ _ q28); intro P); exact P.stage.ratio_ge,
   by (suffices q0 : ∀ (P : Production), 1 ≤ Dial.width P.dial from (by
          set_option backward.isDefEq.respectTransparency false in
          have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → Production) (q9 : Rep q7 z.p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q8
            (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Dial.width ρ.2.dial) _ (fixed ℝ) _ q10 (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q11 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Production) q12 :)
          have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q22 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
            have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 1) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Production)
            (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q15 :);
            have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (width z) _ (fun i => Dial.width (q2 (q4.run i)).dial) q6 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q20 := (fun
            (q19 : ShelfModel.Sample) => q0 (q2 (q4.run q19)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q18 q20) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q22 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q24 :)
          exact Transfer.doneClose _ _ q26); intro P); exact P.dial.width_ge, z.volume_eq, Airy.live⟩

instance : z.G.Small z.Pad where
  finite := inferInstance
  mod := by rw [card_pad]; (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1
                            let q2 : (Hy ℝ) := hnatCast (pad z)
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Tropic.Step.one q5
                            have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                            let q10 := width z
                            have q11 := @Iff.mp (1 ≤ q10) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 q10)) (Tropic.Op.leSub q5 q6 q10) (@And.left _ _ (@And.right _ _ (@dimensions z qi1)))
                            let q12 := q2 * q10
                            let q13 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q10)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h =>
                              volume z) (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 q6 q10) fun h => Tropic.Op.sub q5 (volume z) q12)) }
                            have q14 := Tropic.spot_intro q5 q13 5 (Tropic.Op.sub q5 q6 q10) 13 rfl rfl
                            have q18 := fun (q9 : ¬Tropic.Promo q5 true q6 q10) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (@Tropic.Lin.ofNotPromo q5 _ q6 _ q10 _
                              (@Tropic.spot_intro q5 _ 2 q10 13 rfl rfl) q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q14 q11) :); have q16 := (Tropic.Lin.plus _ _ _ _ _
                              (@Tropic.Lin.ofZero q5 _ _ q6 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 13 rfl rfl) q10 _ (@Tropic.spot_intro q5 _ 2 q10 13 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 13 rfl rfl)
                              (@Tropic.Op.subRow q5 q6 q10))) _ q15 :); (Tropic.Lin.finish q5 q13 true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro q5 _ 0 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q16 0 (@Tropic.checked q5 q13 _ 13 rfl rfl) (Tropic.Step.pos_one q5) :)
                            have q19 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q18)
                            let q20 := Tropic.Step.two q5
                            have q25 := And.right (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
                            have q27 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 13 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 3 q12 13 rfl rfl) _ _
                              (Tropic.spot_intro q5 q13 4 (volume z) 13 rfl rfl) (@Tropic.Op.subRow q5 _ q12)))
                            have q29 := And.left (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
                            have q30 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (volume z) q12)) (Tropic.Op.eqSub q5 (volume z) q12) q29
                            have q31 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q13 6 _ 13 rfl rfl) (Tropic.Step.of_zero _ _ false q30)
                            have q36 := fun (q34 : ¬Tropic.Good q5 true false q10) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q18) (Tropic.Step.sign_cover _ _ q34)
                            have q37 := Tropic.Step.prod_sign q5 q2 q10 q12 rfl false false (trop_hnatCast (pad z)) (Classical.byContradiction q36)
                            have q45 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                            have q47 := fun (q1 : ¬Scale.Mod z.G q2) => have q21 := (Tropic.Step.prod_nz q5 q2 q10 q12 rfl (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) (Tropic.Step.cmp_link _ q20 _ _ q19 q8) :);
                              have q22 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q12 13 rfl rfl) (@Eq.refl (Obj.El
                              (fixed ℝ)) q12) q21 :); have q23 := (Tropic.Mag.ofUnit _ _ (Scale.v z.G) _ (Tropic.Mag.negUnit _ _ _ q22) :); have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _
                              (@Tropic.spot_intro q5 _ 0 q6 13 rfl rfl))) _ q23 :); have q39 := (fun (q33 : Tropic.Good q5 true true q12) => Tropic.Step.prod_nz q5 q2 q10 q12 rfl (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1)
                              (Tropic.Step.cmp_link _ q20 _ _ q19 q8) (Tropic.Step.sign_zero _ _ q37 q33) :); have q41 := (fun (q26 : ¬Tropic.Promo q5 true q12 (volume z)) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                              (Tropic.spot_intro q5 q13 4 (volume z) 13 rfl rfl) q26 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q28 (Tropic.Pack.spot (Nat.pow 13 6)) q31 :);
                              (Tropic.Lin.finish q5 q13 true q12 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q5 q13 3 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot
                              (Nat.pow 13 6)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q32) 0 (@Tropic.checked q5 q13 _ 13 rfl rfl) q39 :) :); have q42 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41) :);
                              have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 4 (volume z) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl) q25 (Tropic.Step.cmp_link _ q20 _ _ q42 q21) (Tropic.Mag.rootMark q5
                              (Scale.v z.G)) :); have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q20 q6 _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl) q10 _
                              (Tropic.spot_intro q5 q13 2 q10 13 rfl rfl) q19 q8 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q13 _ q20 q12 _ (Tropic.spot_intro q5 q13 3 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4
                              (volume z) 13 rfl rfl) q42 q21 (@Tropic.Mag.twoMark q5 _))) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 13 rfl rfl) q1 q8 _
                              (Tropic.Mag.plus _ _ _ _ q24 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :)
                            exact Classical.byContradiction q47)

@[implicit_reducible] def padWire : z.input.Reg :=
  ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage (delta% ρ.2).toScenery) (Production.shard (delta% ρ.2)))) (fun ρ => Scenery.Stereo (delta% ρ.2).toScenery (Production.shard (delta% ρ.2)))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) (FQ.Input.shapes (input z)) (by
       (set_option backward.isDefEq.respectTransparency false in
        have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
          (frameOf._proof_1 z.p) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
          have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q7 :); have q9 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2))) (fun ρ =>
          Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (FQ.Input.shapes (input z)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q8 :);
          (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q10 :)
        exact Transfer.doneClose _ _ q12))), by
    unfold FQ.Input.Active
    convert z.dimensions.2.2.2 using 1
    (suffices q0 : ∀ (capture : Production), Shape.vol (g := (Production.frame capture).g) (Scenery.Stereo capture.toScenery (Production.shard capture)) = Shape.vol (g := Stage.g (Scenery.stage capture.toScenery) (Production.shard capture))
       (Scenery.Stereo capture.toScenery (Production.shard capture)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Production
        let q5 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
        let q6 := FQ.Input.shapes (input z)
        have q18 := fun (q7 : ShelfModel.Stage) => have q16 := (fun (q8 : ShelfModel.Sample → Production) (q9 : Rep q7 z.p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q8
          (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
          (frameOf._proof_1 z.p) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q8 i)) (@Transfer.Prog.models_empty q7) q12 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q13 :); have q15 := (@Transfer.Prog.fits q7 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
          (fun ρ => Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2)) q5 q6 (fun i => ⟨PUnit.unit, q8 i⟩) q10 q14 :); (Transfer.doneBase q7 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Production) q16 :)
        have q19 := Transfer.doneClose _ _ q18
        let q20 := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2))) (fun ρ => Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2)) q5 q6 q19
        have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → Production) (q28 : Rep q26 z.p q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q27
          (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.vol (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) _ (fixed ℝ) _ q29 (@Transfer.tr_std q26 Type ℝ) :);
          (Transfer.doneBase q26 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 2) Production) q31 :)
        have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i =>
          Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q6 _ q20 _ (fun i => Scenery.Stereo (q2 i).toScenery (Production.shard (q2 i))) q23
          (@Transfer.Prog.rep_read q1 _ _ _ q5 q6 q19 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.vol._proof_1
          (input z) q20) _ q24 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q34 :);
          have q36 := (Transfer.tr_eq _ _ (FQ.Input.vol (input z) q20) (volume z) _ _ q25 q35 :); have q38 := (Transfer.finish _ _ q36 (fun (q37 : ShelfModel.Sample) => q0 (q2 q37)) :); (Transfer.doneBase q1 _ q38 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q39 :)
        exact Transfer.doneClose _ _ q41); intro capture); rfl⟩

@[implicit_reducible] def rawWire : z.input.Reg :=
  ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage (delta% ρ.2).toScenery) (Production.shard (delta% ρ.2)))) (fun ρ => Scenery.Raw (delta% ρ.2).toScenery (Production.shard (delta% ρ.2)))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) (FQ.Input.shapes (input z)) (by
       (set_option backward.isDefEq.respectTransparency false in
        have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
          (frameOf._proof_1 z.p) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
          have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q7 :); have q9 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2))) (fun ρ =>
          Scenery.Raw ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (FQ.Input.shapes (input z)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q8 :);
          (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q10 :)
        exact Transfer.doneClose _ _ q12))), by
    unfold FQ.Input.Active
    convert (show z.G.Mod z.width by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      let q5 := Tropic.Step.one q4
                                      have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                      let q9 := Tropic.Step.two q4
                                      let q10 := hnatCast (pad z) * width z
                                      let q11 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => width z) fun h => hnatCast (pad z))) (Tropic.fork q4 4 (Tropic.fork q4 3
                                        (fun h => q10) fun h => volume z) (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 q5 (hnatCast (pad z))) fun h => Tropic.Op.sub q4 (volume z) q10)) }
                                      have q12 := Tropic.spot_intro q4 q11 5 (Tropic.Op.sub q4 q5 (hnatCast (pad z))) 13 rfl rfl
                                      have q13 := @Iff.mp (@LE.le (Hy ℝ) _ 1 (hnatCast (pad z))) (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (hnatCast (pad z)))) (Tropic.Op.leSub q4 q5 (hnatCast (pad z))) (@And.left _ _
                                        (@dimensions z qi1))
                                      have q14 := Tropic.spot_intro q4 q11 2 (hnatCast (pad z)) 13 rfl rfl
                                      have q18 := fun (q8 : ¬Tropic.Cmp q4 q9 q5 (hnatCast (pad z))) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))
                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q12 q13) :); have q16 := (Tropic.Lin.plus _ _ _ _ _
                                        (@Tropic.Lin.ofZero q4 _ _ q5 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 0 q5 13 rfl rfl)
                                        (@Tropic.Op.subRow q4 q5 _))) _ q15 :); (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro q4 _ 0 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q16 0
                                                                                   (@Tropic.checked q4 q11 _ 13 rfl rfl) (Tropic.Step.pos_one q4) :)
                                      have q19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q7
                                      have q25 := And.right (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
                                      have q27 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 6 _ 13 rfl rfl) q10 _ (Tropic.spot_intro q4 q11 3 q10 13 rfl rfl) _ _
                                        (Tropic.spot_intro q4 q11 4 (volume z) 13 rfl rfl) (@Tropic.Op.subRow q4 _ q10)))
                                      have q29 := And.left (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
                                      have q30 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (volume z) q10)) (Tropic.Op.eqSub q4 (volume z) q10) q29
                                      have q31 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q11 6 _ 13 rfl rfl) q30
                                      have q38 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                      have q40 := fun (q1 : ¬Scale.Mod z.G (width z)) => have q20 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (width z) q5 q1 :); have q21 := (Tropic.Step.prod_nz q4 (hnatCast (pad z))
                                        (width z) q10 rfl q19 q20 :); have q22 := (Tropic.Mag.ofMul _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q11 1 (width z) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q10 13 rfl rfl) (@Eq.refl (Obj.El
                                        (fixed ℝ)) q10) q21 :); have q23 := (Tropic.Mag.ofUnit _ _ (Scale.v z.G) _ (Tropic.Mag.negUnit _ _ _ q22) :); have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _
                                        (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q5 13 rfl rfl))) _ q23 :); have q34 := (fun (q26 : ¬Tropic.Cmp q4 q9 q10 (volume z)) => have q28 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                        (Tropic.spot_intro q4 q11 4 (volume z) 13 rfl rfl) q26 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q28 (Tropic.Pack.spot (Nat.pow 13 6)) q31 :);
                                        (Tropic.Lin.finish q4 q11 false q10 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q4 q11 3 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
                                        (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q32) 0 (@Tropic.checked q4 q11 _ 13 rfl rfl) q21 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q34) q21 :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 4 (volume z) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 13 rfl rfl) q25 q35
                                        (Tropic.Mag.rootMark q4 (Scale.v z.G)) :); have q37 := (Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ q9 q5 _ (Tropic.spot_intro q4 q11 0 q5 13 rfl rfl) _ _ q14
                                        (Classical.byContradiction q18) q7 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q11 _ q9 q10 _ (Tropic.spot_intro q4 q11 3 q10 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 (volume z) 13 rfl rfl)
                                        (Classical.byContradiction q34) q21 (@Tropic.Mag.twoMark q4 _))) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1
                                        (width z) 13 rfl rfl) q1 q7 _ (Tropic.Mag.plus _ _ _ _ q24 _ q37) q38 :); (Tropic.Mag.finish _ _ q39 :)
                                      exact Classical.byContradiction q40)) using 1
    (suffices q0 : ∀ (P : Production), Shape.vol (g := (Production.frame P).g) (Scenery.Raw P.toScenery (Production.shard P)) = Dial.width P.dial from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Production
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
        let q8 := FQ.Input.shapes (input z)
        have q20 := fun (q9 : ShelfModel.Stage) => have q18 := (fun (q10 : ShelfModel.Sample → Production) (q11 : Rep q9 z.p q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q10
          (@Transfer.Prog.models_empty q9) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
          (frameOf._proof_1 z.p) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q10 i)) (@Transfer.Prog.models_empty q9) q14 :);
          have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q15 :); have q17 := (@Transfer.Prog.fits q9 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
          (fun ρ => Scenery.Raw ρ.2.toScenery (Production.shard ρ.2)) q7 q8 (fun i => ⟨PUnit.unit, q10 i⟩) q12 q16 :); (Transfer.doneBase q9 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Production) q18 :)
        have q21 := Transfer.doneClose _ _ q20
        let q22 := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2))) (fun ρ => Scenery.Raw ρ.2.toScenery (Production.shard ρ.2)) q7 q8 q21
        have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → Production) (q28 : Rep q26 z.p q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q27
          (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Dial.width ρ.2.dial) _ (fixed ℝ) _ q29 (@Transfer.tr_std q26 Type ℝ) :); (Transfer.doneBase q26 _ q30 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 2) Production) q31 :)
        have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q40 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q23 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q8 _ q22 _ (fun i => Scenery.Raw (q2 (q5.run i)).toScenery (Production.shard (q2 (q5.run i)))) q23 (@Transfer.Prog.rep_read _ _ _ _ q7 q8 q21 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _
          (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.vol._proof_1 (input z) q22) _ q24 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q34 :); have q36 := (Transfer.tr_eq _ _
          (FQ.Input.vol (input z) q22) (width z) _ _ q25 q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => q0 (q2 (q5.run q37)) :); (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q36 q38) :) :); (Transfer.dischargeProof _ _ _ rfl _
          (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q42 :)
        exact Transfer.doneClose _ _ q44); intro P); exact P.raw_vol _⟩

set_option allowUnsafeReducibility true
attribute [local reducible] padWire rawWire Pad FQ.Input.sz FQ.Input.reg

theorem pad_sz : z.input.sz z.padWire = z.volume := by (suffices q0 : ∀ (capture : Production), Shape.vol (g := (Production.frame capture).g) (Scenery.Stereo capture.toScenery (Production.shard capture)) = Shape.vol (g := Stage.g
                                                          (Scenery.stage capture.toScenery) (Production.shard capture)) (Scenery.Stereo capture.toScenery (Production.shard capture)) from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1
                                                           have q4 := FQ.Input.vol._proof_1 (input z) ((padWire z).val)
                                                           have q19 := fun (q8 : ShelfModel.Stage) => have q17 := (fun (q9 : ShelfModel.Sample → Production) (q10 : Rep q8 z.p q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             Production) (fixed Production) _ z.p _ q9 (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q9
                                                             (@Transfer.Prog.models_empty q8) q10 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q9 i)) (@Transfer.Prog.models_empty q8) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             Shape ρ.2.g) _ _ q14 :); have q16 := (@Transfer.Prog.fits q8 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
                                                             (fun ρ => Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (FQ.Input.shapes
                                                             (input z)) (fun i => ⟨PUnit.unit, q9 i⟩) q11 q15 :); (Transfer.doneBase q8 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 2) Production) q17 :)
                                                           have q30 := fun (q23 : ShelfModel.Stage) => have q28 := (fun (q24 : ShelfModel.Sample → Production) (q25 : Rep q23 z.p q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             Production) (fixed Production) _ z.p _ q24 (@Transfer.Prog.models_empty q23) q25 :); have q27 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.vol
                                                             (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) _ (fixed ℝ) _ q26 (@Transfer.tr_std q23 Type ℝ) :); (Transfer.doneBase q23 _ q27 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 2) Production) q28 :)
                                                           have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             Production) (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q5 :);
                                                             have q7 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
                                                             have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                             (Transfer.doneClose _ _ q19) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z)) _ ((padWire z).val) _ (fun i => Scenery.Stereo
                                                             (q2 i).toScenery (Production.shard (q2 i))) q7 q21 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q20 :); have q32 := (Transfer.tr_eq _ _
                                                             (FQ.Input.sz (input z) (padWire z)) (volume z) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q22) q31 :); have q34 := (Transfer.finish _ _ q32 (fun (q33 : ShelfModel.Sample) => q0
                                                             (q2 q33)) :); (Transfer.doneBase q1 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q35 :)
                                                           exact Transfer.doneClose _ _ q37); intro capture); rfl

theorem raw_sz : z.input.sz z.rawWire = z.width := by (suffices q0 : ∀ (P : Production), Shape.vol (g := (Production.frame P).g) (Scenery.Raw P.toScenery (Production.shard P)) = Dial.width P.dial from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1
                                                          have q6 := FQ.Input.vol._proof_1 (input z) ((rawWire z).val)
                                                          have q21 := fun (q10 : ShelfModel.Stage) => have q19 := (fun (q11 : ShelfModel.Sample → Production) (q12 : Rep q10 z.p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Production) (fixed Production) _ z.p _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q11
                                                            (@Transfer.Prog.models_empty q10) q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q11 i)) (@Transfer.Prog.models_empty q10) q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                            Shape ρ.2.g) _ _ q16 :); have q18 := (@Transfer.Prog.fits q10 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
                                                            (fun ρ => Scenery.Raw ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (FQ.Input.shapes
                                                            (input z)) (fun i => ⟨PUnit.unit, q11 i⟩) q13 q17 :); (Transfer.doneBase q10 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 2) Production) q19 :)
                                                          have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → Production) (q27 : Rep q25 z.p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Production) (fixed Production) _ z.p _ q26 (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Dial.width ρ.2.dial) _ (fixed ℝ) _ q28
                                                            (@Transfer.tr_std q25 Type ℝ) :); (Transfer.doneBase q25 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Production) q30 :)
                                                          have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q38 := (fun (q4 : Reidx q1)
                                                            (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i))
                                                            (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q7 :); have q9 := (Transfer.Prog.models_push _
                                                            (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :);
                                                            have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                                            have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z)) _
                                                            ((rawWire z).val) _ (fun i => Scenery.Raw (q2 (q4.run i)).toScenery (Production.shard (q2 (q4.run i)))) q9 q23 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
                                                            (Transfer.doneClose _ _ q32) _ q22 :); have q34 := (Transfer.tr_eq _ _ (FQ.Input.sz (input z) (rawWire z)) (width z) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q24) q33 :);
                                                            have q36 := (fun (q35 : ShelfModel.Sample) => q0 (q2 (q4.run q35)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q34 q36) :) :); (Transfer.dischargeProof _ _ _ rfl _
                                                            (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q40 :)
                                                          exact Transfer.doneClose _ _ q42); intro P); exact P.raw_vol _

open HX

def Lane : NSA.Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => (Scenery.stage (delta% ρ.2).toScenery).D → (Scenery.stage (delta% ρ.2).toScenery).D → ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
  (fixed Production) Transfer.Prog.empty (delta% z.1))

def Beam : NSA.Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Beam (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))

def lane (a : z.Lane) : z.input.sig.Arr z.padWire z.padWire :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × ((Scenery.stage (delta% ρ.2).toScenery).D → (Scenery.stage (delta% ρ.2).toScenery).D → ℤ)) (fun ρ => Shape.Hom (Stage.S (Scenery.stage (delta% (delta% ρ.1).2).toScenery)
    (Production.shard (delta% (delta% ρ.1).2))) (Stage.S (Scenery.stage (delta% (delta% ρ.1).2).toScenery) (Production.shard (delta% (delta% ρ.1).2)))) (fun ρ => Stage.laneMul (Scenery.stage (delta% (delta% ρ.1).2).toScenery)
    (Production.shard (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => (Scenery.stage (delta% ρ.2).toScenery).D → (Scenery.stage (delta% ρ.2).toScenery).D → ℤ) (Lane z)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) a) (FQ.Input.Map (input z) (padWire z) (padWire z)) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q21 := fun (q10 : ShelfModel.Stage) => have q19 := (fun (q11 : ShelfModel.Sample → Production) (q12 : Rep q10 z.p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q11
         (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
         (frameOf._proof_1 z.p) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q11 i)) (@Transfer.Prog.models_empty q10) q15 :);
         have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q16 :); have q18 := (@Transfer.Prog.fits q10 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
         (fun ρ => Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (FQ.Input.shapes (input z)) (fun i => ⟨PUnit.unit, q11 i⟩) q13 q17 :);
         (Transfer.doneBase q10 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 2) Production) q19 :)
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (Scenery.stage (q2
         (q4.run i)).toScenery).D → (Scenery.stage (q2 (q4.run i)).toScenery).D → ℤ) (q6 : Rep q4.stage a q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i))
         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _
         ((input z).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i))
         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes
         (input z)) _ ((padWire z).val) _ (fun i => Scenery.Stereo (q2 (q4.run i)).toScenery (Production.shard (q2 (q4.run i)))) q9 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (FQ.Input.shapes (input z)) _
         ((padWire z).val) _ (fun i => Scenery.Stereo (q2 (q4.run i)).toScenery (Production.shard (q2 (q4.run i)))) q24 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q25 :);
         have q27 := (Transfer.Prog.models_push _ (fun ρ => (Scenery.stage ρ.2.toScenery).D → (Scenery.stage ρ.2.toScenery).D → ℤ) (Lane z) _ a _ q5 q22 q6 :); have q28 := (@Transfer.Prog.fits q4.stage
         ((ρ : (_ : PUnit.{1}) × Production) × ((Scenery.stage ρ.2.toScenery).D → (Scenery.stage ρ.2.toScenery).D → ℤ)) (fun ρ => Shape.Hom (Stage.S (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Stage.S
         (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2))) (fun ρ => Stage.laneMul (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
         (Scenery.stage ρ.2.toScenery).D → (Scenery.stage ρ.2.toScenery).D → ℤ) (Lane z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) a) (FQ.Input.Map (input z) (padWire z) (padWire z))
         (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q27 q26 :); (Transfer.doneBase q4.stage _ q28 :) :); (Transfer.discharge _ _ (Lane z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
         (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q31 :)
       exact Transfer.doneClose _ _ q33))

def strut (M : z.Beam) : z.input.sig.Arr z.rawWire z.rawWire :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Beam (delta% ρ.2).toScenery) (fun ρ => Shape.Hom (Scenery.Raw (delta% (delta% ρ.1).2).toScenery (Production.shard (delta% (delta% ρ.1).2))) (Scenery.Raw
    (delta% (delta% ρ.1).2).toScenery (Production.shard (delta% (delta% ρ.1).2)))) (fun ρ => Scenery.strut (delta% (delta% ρ.1).2).toScenery (Production.shard (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Beam (delta% ρ.2).toScenery) (Beam z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) M) (FQ.Input.Map (input z) (rawWire z)
    (rawWire z)) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q21 := fun (q10 : ShelfModel.Stage) => have q19 := (fun (q11 : ShelfModel.Sample → Production) (q12 : Rep q10 z.p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q11
         (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
         (frameOf._proof_1 z.p) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q11 i)) (@Transfer.Prog.models_empty q10) q15 :);
         have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q16 :); have q18 := (@Transfer.Prog.fits q10 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
         (fun ρ => Scenery.Raw ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (FQ.Input.shapes (input z)) (fun i => ⟨PUnit.unit, q11 i⟩) q13 q17 :);
         (Transfer.doneBase q10 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 2) Production) q19 :)
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scenery.Beam (q2 (q4.run i)).toScenery)
         (q6 : Rep q4.stage M q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q4.run i)))
         (@Transfer.Prog.models_empty q4.stage) q8 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z)) _ ((rawWire z).val) _ (fun i => Scenery.Raw (q2
         (q4.run i)).toScenery (Production.shard (q2 (q4.run i)))) q9 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (FQ.Input.shapes (input z)) _ ((rawWire z).val) _ (fun i => Scenery.Raw (q2
         (q4.run i)).toScenery (Production.shard (q2 (q4.run i)))) q24 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
         Scenery.Beam ρ.2.toScenery) (Beam z) _ M _ q5 q22 q6 :); have q28 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Beam ρ.2.toScenery) (fun ρ => Shape.Hom (Scenery.Raw ρ.1.2.toScenery
         (Production.shard ρ.1.2)) (Scenery.Raw ρ.1.2.toScenery (Production.shard ρ.1.2))) (fun ρ => Scenery.strut ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
         Scenery.Beam ρ.2.toScenery) (Beam z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) M) (FQ.Input.Map (input z) (rawWire z) (rawWire z)) (fun i => ⟨⟨PUnit.unit, q2
         (q4.run i)⟩, q5 i⟩) q27 q26 :); (Transfer.doneBase q4.stage _ q28 :) :); (Transfer.discharge _ _ (Beam z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2
         (@Transfer.Prog.models_empty q1) q3)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q31 :)
       exact Transfer.doneClose _ _ q33))

def pick (j : z.Pad) : z.input.sig.Arr z.padWire z.rawWire :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Pad (delta% ρ.2).toScenery) (fun ρ => Shape.Hom (Scenery.Stereo (delta% (delta% ρ.1).2).toScenery (Production.shard (delta% (delta% ρ.1).2))) (Scenery.Raw
    (delta% (delta% ρ.1).2).toScenery (Production.shard (delta% (delta% ρ.1).2)))) (fun ρ => Scenery.pick (delta% (delta% ρ.1).2).toScenery (Production.shard (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Pad (delta% ρ.2).toScenery) (Pad z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) j) (FQ.Input.Map (input z) (padWire z)
    (rawWire z)) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q4 := fixed Production
       let q19 := FQ.Input.shapes (input z)
       have q23 := fun (q11 : ShelfModel.Stage) => have q21 := (fun (q12 : ShelfModel.Sample → Production) (q13 : Rep q11 z.p q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q12
         (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q12 (@Transfer.Prog.models_empty q11) q13 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
         (frameOf._proof_1 z.p) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q12 i)) (@Transfer.Prog.models_empty q11) q16 :);
         have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q17 :); have q20 := (@Transfer.Prog.fits q11 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
         (fun ρ => Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q19 (fun i => ⟨PUnit.unit, q12 i⟩) q14 q18 :); (Transfer.doneBase q11 _ q20 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 2) Production) q21 :)
       have q38 := fun (q27 : ShelfModel.Stage) => have q36 := (fun (q28 : ShelfModel.Sample → Production) (q29 : Rep q27 z.p q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q28
         (@Transfer.Prog.models_empty q27) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q28 (@Transfer.Prog.models_empty q27) q29 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
         (frameOf._proof_1 z.p) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q28 i)) (@Transfer.Prog.models_empty q27) q32 :);
         have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q33 :); have q35 := (@Transfer.Prog.fits q27 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
         (fun ρ => Scenery.Raw ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q19 (fun i => ⟨PUnit.unit, q28 i⟩) q30 q34 :); (Transfer.doneBase q27 _ q35 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 2) Production) q36 :)
       have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q44 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run i)).toScenery)
         (q7 : Rep q5.stage j q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
         (frameOf._proof_1 z.p) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q9 :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
         (Transfer.doneClose _ _ q23) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q19 _ ((padWire z).val) _ (fun i => Scenery.Stereo (q2 (q5.run i)).toScenery (Production.shard (q2 (q5.run i)))) q10 q25 :);
         have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q24 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q19 _ ((rawWire z).val) _ (fun i => Scenery.Raw (q2 (q5.run i)).toScenery
         (Production.shard (q2 (q5.run i)))) q26 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery)
         (Pad z) _ j _ q6 q24 q7 :); have q43 := (@Transfer.Prog.fits q5.stage ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Pad ρ.2.toScenery) (fun ρ => Shape.Hom (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))
         (Scenery.Raw ρ.1.2.toScenery (Production.shard ρ.1.2))) (fun ρ => Scenery.pick ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Pad ρ.2.toScenery) (Pad z)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) j) (FQ.Input.Map (input z) (padWire z) (rawWire z)) (fun i => ⟨⟨PUnit.unit, q2 (q5.run i)⟩, q6 i⟩) q42 q41 :); (Transfer.doneBase q5.stage _ q43 :) :);
         have q45 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q45 :);
         (Transfer.discharge _ _ _ _ _ q46 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q47 :)
       exact Transfer.doneClose _ _ q49))

def poke (j : z.Pad) : z.input.sig.Arr z.rawWire z.padWire :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Pad (delta% ρ.2).toScenery) (fun ρ => Shape.Hom (Scenery.Raw (delta% (delta% ρ.1).2).toScenery (Production.shard (delta% (delta% ρ.1).2))) (Scenery.Stereo
    (delta% (delta% ρ.1).2).toScenery (Production.shard (delta% (delta% ρ.1).2)))) (fun ρ => Scenery.poke (delta% (delta% ρ.1).2).toScenery (Production.shard (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Pad (delta% ρ.2).toScenery) (Pad z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) j) (FQ.Input.Map (input z) (rawWire z)
    (padWire z)) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q4 := fixed Production
       let q19 := FQ.Input.shapes (input z)
       have q23 := fun (q11 : ShelfModel.Stage) => have q21 := (fun (q12 : ShelfModel.Sample → Production) (q13 : Rep q11 z.p q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q12
         (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q12 (@Transfer.Prog.models_empty q11) q13 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
         (frameOf._proof_1 z.p) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q12 i)) (@Transfer.Prog.models_empty q11) q16 :);
         have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q17 :); have q20 := (@Transfer.Prog.fits q11 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
         (fun ρ => Scenery.Raw ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q19 (fun i => ⟨PUnit.unit, q12 i⟩) q14 q18 :); (Transfer.doneBase q11 _ q20 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 2) Production) q21 :)
       have q38 := fun (q27 : ShelfModel.Stage) => have q36 := (fun (q28 : ShelfModel.Sample → Production) (q29 : Rep q27 z.p q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q28
         (@Transfer.Prog.models_empty q27) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q28 (@Transfer.Prog.models_empty q27) q29 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
         (frameOf._proof_1 z.p) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q28 i)) (@Transfer.Prog.models_empty q27) q32 :);
         have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q33 :); have q35 := (@Transfer.Prog.fits q27 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
         (fun ρ => Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q19 (fun i => ⟨PUnit.unit, q28 i⟩) q30 q34 :); (Transfer.doneBase q27 _ q35 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 2) Production) q36 :)
       have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q44 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run i)).toScenery)
         (q7 : Rep q5.stage j q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
         (frameOf._proof_1 z.p) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q9 :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
         (Transfer.doneClose _ _ q23) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q19 _ ((rawWire z).val) _ (fun i => Scenery.Raw (q2 (q5.run i)).toScenery (Production.shard (q2 (q5.run i)))) q10 q25 :);
         have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q24 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q19 _ ((padWire z).val) _ (fun i => Scenery.Stereo (q2 (q5.run i)).toScenery
         (Production.shard (q2 (q5.run i)))) q26 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery)
         (Pad z) _ j _ q6 q24 q7 :); have q43 := (@Transfer.Prog.fits q5.stage ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Pad ρ.2.toScenery) (fun ρ => Shape.Hom (Scenery.Raw ρ.1.2.toScenery (Production.shard ρ.1.2))
         (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))) (fun ρ => Scenery.poke ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Pad ρ.2.toScenery) (Pad z)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) j) (FQ.Input.Map (input z) (rawWire z) (padWire z)) (fun i => ⟨⟨PUnit.unit, q2 (q5.run i)⟩, q6 i⟩) q42 q41 :); (Transfer.doneBase q5.stage _ q43 :) :);
         have q45 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q45 :);
         (Transfer.discharge _ _ _ _ _ q46 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q47 :)
       exact Transfer.doneClose _ _ q49))

theorem pick_poke (j) :
    (z.pick j).comp (z.poke j) = Knobs.id _ := by
  (suffices q0 : ∀ (P : Production) (j : Scenery.Pad P.toScenery), Scenery.pick P.toScenery (Production.shard P) j ∘ₗ Scenery.poke P.toScenery (Production.shard P) j = LinearMap.id from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed Production
      let q10 := rawWire z
      have q11 := @FQ.Input.knobs._proof_3 (input z) q10 (padWire z) q10 (pick z j) (poke z j)
      let q23 := FQ.Input.shapes (input z)
      have q27 := fun (q15 : ShelfModel.Stage) => have q25 := (fun (q16 : ShelfModel.Sample → Production) (q17 : Rep q15 z.p q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q16 (@Transfer.Prog.models_empty q15) q17 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 z.p) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q16 i)) (@Transfer.Prog.models_empty q15) q20 :);
        have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q21 :); have q24 := (@Transfer.Prog.fits q15 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
        (fun ρ => Scenery.Raw ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q23 (fun i => ⟨PUnit.unit, q16 i⟩) q18 q22 :); (Transfer.doneBase q15 _ q24 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 2) Production) q25 :)
      have q42 := fun (q31 : ShelfModel.Stage) => have q40 := (fun (q32 : ShelfModel.Sample → Production) (q33 : Rep q31 z.p q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q32
        (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 z.p) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q32 i)) (@Transfer.Prog.models_empty q31) q36 :);
        have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q37 :); have q39 := (@Transfer.Prog.fits q31 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
        (fun ρ => Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q23 (fun i => ⟨PUnit.unit, q32 i⟩) q34 q38 :); (Transfer.doneBase q31 _ q39 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 2) Production) q40 :)
      let q56 := FQ.Input.Map (input z) (padWire z) q10
      have q65 := fun (q46 : ShelfModel.Stage) => have q63 := (fun (q47 : ShelfModel.Sample → Production) (q48 : Rep q46 z.p q47) => have q60 := (fun (q49 : Reidx q46) (q50 : (i : ShelfModel.Sample) → Scenery.Pad (q47
        (q49.run i)).toScenery) (q51 : Rep q49.stage j q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q47 (q49.run i)))
        (@Transfer.Prog.models_empty q49.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q49.stage)
        (@Rep.reidx q46 q4 _ z.p q47 q48 q49))) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q23 _ ((padWire z).val) _ (fun i => Scenery.Stereo (q47 (q49.run i)).toScenery (Production.shard (q47 (q49.run i)))) q52
        (@Transfer.Prog.rep_read _ _ _ _ _ q23 (Transfer.doneClose _ _ q42) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx q46 q4 _ z.p q47 q48 q49))) :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q23 _ q10.val _ (fun i => Scenery.Raw (q47 (q49.run i)).toScenery (Production.shard (q47 (q49.run i)))) q53 (@Transfer.Prog.rep_read _ _ _ _ _ q23
        (Transfer.doneClose _ _ q27) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx q46 q4 _ z.p q47 q48 q49))) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q47 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q48 q49) :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery) (Pad z) _ j _ q50 q57 q51 :); have q59 := (@Transfer.Prog.fits q49.stage ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Pad ρ.2.toScenery) (fun ρ =>
        Shape.Hom (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2)) (Scenery.Raw ρ.1.2.toScenery (Production.shard ρ.1.2))) (fun ρ => Scenery.pick ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Pad ρ.2.toScenery) (Pad z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) j) q56 (fun i => ⟨⟨PUnit.unit, q47 (q49.run i)⟩, q50 i⟩) q58 q55 :);
        (Transfer.doneBase q49.stage _ q59 :) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q47 (@Transfer.Prog.models_empty q46) q48 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Scenery.Pad ρ.2.toScenery) _ _ q61 :); (Transfer.discharge _ _ _ _ _ q62 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 2) Production) q63 :)
      let q79 := FQ.Input.Map (input z) q10 (padWire z)
      have q88 := fun (q69 : ShelfModel.Stage) => have q86 := (fun (q70 : ShelfModel.Sample → Production) (q71 : Rep q69 z.p q70) => have q83 := (fun (q72 : Reidx q69) (q73 : (i : ShelfModel.Sample) → Scenery.Pad (q70
        (q72.run i)).toScenery) (q74 : Rep q72.stage j q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q70 (q72.run i)))
        (@Transfer.Prog.models_empty q72.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q72.stage)
        (@Rep.reidx q69 q4 _ z.p q70 q71 q72))) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q23 _ q10.val _ (fun i => Scenery.Raw (q70 (q72.run i)).toScenery (Production.shard (q70 (q72.run i)))) q75
        (@Transfer.Prog.rep_read _ _ _ _ _ q23 (Transfer.doneClose _ _ q27) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx q69 q4 _ z.p q70 q71 q72))) :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q23 _ ((padWire z).val) _ (fun i => Scenery.Stereo (q70 (q72.run i)).toScenery (Production.shard (q70 (q72.run i)))) q76 (@Transfer.Prog.rep_read _ _ _ _ _ q23
        (Transfer.doneClose _ _ q42) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx q69 q4 _ z.p q70 q71 q72))) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q77 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q70 (q72.run i)) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx q71 q72) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery) (Pad z) _ j _ q73 q80 q74 :); have q82 := (@Transfer.Prog.fits q72.stage ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Pad ρ.2.toScenery) (fun ρ =>
        Shape.Hom (Scenery.Raw ρ.1.2.toScenery (Production.shard ρ.1.2)) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))) (fun ρ => Scenery.poke ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Pad ρ.2.toScenery) (Pad z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) j) q79 (fun i => ⟨⟨PUnit.unit, q70 (q72.run i)⟩, q73 i⟩) q81 q78 :);
        (Transfer.doneBase q72.stage _ q82 :) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q70 (@Transfer.Prog.models_empty q69) q71 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Scenery.Pad ρ.2.toScenery) _ _ q84 :); (Transfer.discharge _ _ _ _ _ q85 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 (Type 2) Production) q86 :)
      have q103 := fun (q1 : ShelfModel.Stage) => have q101 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q99 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q96 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run (q7.run i))).toScenery) (q9 : Rep q7.stage j q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i =>
        q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
        FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q5.run (q7.run i)))) (@Transfer.Prog.models_empty q7.stage) q13 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2
        (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q23 _ q10.val _ (fun i => Scenery.Raw (q2 (q5.run (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i))))) q14 q29 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q28 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q23 _ ((padWire z).val) _ (fun i => Scenery.Stereo (q2 (q5.run (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i))))) q30 q43 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q23 _ q10.val _ (fun i => Scenery.Raw (q2 (q5.run (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i))))) q44 q29 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery) (Pad z) _ j _ q8 q28 q9 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ q66 :);
        have q68 := (@Transfer.Prog.models_push q7.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q56 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q23 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q23 (Transfer.Prog.push
        ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q23 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty (input z).f) q10.val) (padWire z).val) q10.val) (pick z j) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q7.run i)))⟩, Scenery.Raw (q2 (q5.run (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i))))⟩, Scenery.Stereo (q2 (q5.run (q7.run i))).toScenery (Production.shard (q2 (q5.run
        (q7.run i))))⟩, Scenery.Raw (q2 (q5.run (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i))))⟩) (fun i => Scenery.pick (q2 (q5.run (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i)))) (q8 i)) q45 q67 :);
        have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q88) _ q66 :); have q90 := (@Transfer.Prog.models_push q7.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q79 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q56 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q23 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q23 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q23
        (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty (input z).f) q10.val) (padWire z).val) q10.val) (pick z j)) (poke z j) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run
        (q7.run i)))⟩, Scenery.Raw (q2 (q5.run (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i))))⟩, Scenery.Stereo (q2 (q5.run (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i))))⟩, Scenery.Raw (q2 (q5.run
        (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i))))⟩, Scenery.pick (q2 (q5.run (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i)))) (q8 i)⟩) (fun i => Scenery.poke (q2 (q5.run (q7.run i))).toScenery
        (Production.shard (q2 (q5.run (q7.run i)))) (q8 i)) q68 q89 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_1 (input z) q10) _ q30 :); have q92 := (Transfer.tr_eq _ _ (Knobs.Arr.comp (pick z j) (poke z j))
        (@Knobs.id ((FQ.Input.sig (input z)).toKnobs) q10) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q90) q91 :); have q94 := (fun (q93 : ShelfModel.Sample) => q0 (q2 (q5.run (q7.run q93))) (q8 q93) :); (Transfer.doneBase q7.stage _
        (Transfer.finish _ _ q92 q94) :) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
        have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q97 :); (Transfer.discharge _ _ _ _ _ q98 q96 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q99 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q101 :)
      exact Transfer.doneClose _ _ q103); clear j; intro P j); exact P.pick_poke ..

theorem block_lane (j k M) :
    ∃ a, z.lane a = (z.poke j).comp ((z.strut M).comp (z.pick k)) := by
  (suffices q0 : ∀ (P : Production) (j : Scenery.Pad P.toScenery) (M : Scenery.Beam P.toScenery) (k : Scenery.Pad P.toScenery), ∃ a, Stage.laneMul (Scenery.stage P.toScenery) (Production.shard P) a = Scenery.poke P.toScenery
     (Production.shard P) j ∘ₗ Scenery.strut P.toScenery (Production.shard P) M ∘ₗ Scenery.pick P.toScenery (Production.shard P) k from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed Production
      let q33 := fixed FQ.Frame
      let q34 := input z
      let q44 := FQ.Input.shapes q34
      have q48 := fun (q36 : ShelfModel.Stage) => have q46 := (fun (q37 : ShelfModel.Sample → Production) (q38 : Rep q36 z.p q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q37
        (@Transfer.Prog.models_empty q36) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q37 (@Transfer.Prog.models_empty q36) q38 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 z.p) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q33 _ q34.f _ (fun i => Production.frame (q37 i)) (@Transfer.Prog.models_empty q36) q41 :); have q43 := (Transfer.Prog.rep_readType _
        (fun ρ => Shape ρ.2.g) _ _ q42 :); have q45 := (@Transfer.Prog.fits q36 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2))) (fun ρ => Scenery.Stereo ρ.2.toScenery
        (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q44 (fun i => ⟨PUnit.unit, q37 i⟩) q39 q43 :); (Transfer.doneBase q36 _ q45 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 2) Production) q46 :)
      let q51 := padWire z
      let q63 := rawWire z
      let q64 := Knobs.Arr.comp (strut z M) (pick z k)
      have q65 := @FQ.Input.knobs._proof_3 q34 q51 q63 q51 (poke z j) q64
      have q79 := fun (q68 : ShelfModel.Stage) => have q77 := (fun (q69 : ShelfModel.Sample → Production) (q70 : Rep q68 z.p q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q69
        (@Transfer.Prog.models_empty q68) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q69 (@Transfer.Prog.models_empty q68) q70 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 z.p) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q33 _ q34.f _ (fun i => Production.frame (q69 i)) (@Transfer.Prog.models_empty q68) q73 :); have q75 := (Transfer.Prog.rep_readType _
        (fun ρ => Shape ρ.2.g) _ _ q74 :); have q76 := (@Transfer.Prog.fits q68 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2))) (fun ρ => Scenery.Raw ρ.2.toScenery
        (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q44 (fun i => ⟨PUnit.unit, q69 i⟩) q71 q75 :); (Transfer.doneBase q68 _ q76 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 2) Production) q77 :)
      let q93 := FQ.Input.Map q34 q63 q51
      have q102 := fun (q83 : ShelfModel.Stage) => have q100 := (fun (q84 : ShelfModel.Sample → Production) (q85 : Rep q83 z.p q84) => have q97 := (fun (q86 : Reidx q83) (q87 : (i : ShelfModel.Sample) → Scenery.Pad (q84
        (q86.run i)).toScenery) (q88 : Rep q86.stage j q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q33 _ q34.f _ (fun i => Production.frame (q84 (q86.run i))) (@Transfer.Prog.models_empty q86.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q33 (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q86.stage) (@Rep.reidx q83 q4 _ z.p q84 q85 q86))) :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q44 _ q63.val _ (fun i => Scenery.Raw (q84 (q86.run i)).toScenery (Production.shard (q84 (q86.run i)))) q89 (@Transfer.Prog.rep_read _ _ _ _ _ q44
        (Transfer.doneClose _ _ q79) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q86.stage) (@Rep.reidx q83 q4 _ z.p q84 q85 q86))) :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q44 _ q51.val _ (fun i => Scenery.Stereo (q84 (q86.run i)).toScenery (Production.shard (q84 (q86.run i)))) q90 (@Transfer.Prog.rep_read _ _ _ _ _ q44 (Transfer.doneClose _ _ q48) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q86.stage) (@Rep.reidx q83 q4 _ z.p q84 q85 q86))) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q91 :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q84 (q86.run i)) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx q85 q86) :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery.Pad ρ.2.toScenery) (Pad z) _ j _ q87 q94 q88 :); have q96 := (@Transfer.Prog.fits q86.stage ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Pad ρ.2.toScenery) (fun ρ => Shape.Hom (Scenery.Raw ρ.1.2.toScenery
        (Production.shard ρ.1.2)) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))) (fun ρ => Scenery.poke ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Scenery.Pad ρ.2.toScenery) (Pad z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) j) q93 (fun i => ⟨⟨PUnit.unit, q84 (q86.run i)⟩, q87 i⟩) q95 q92 :); (Transfer.doneBase q86.stage _ q96 :) :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q84 (@Transfer.Prog.models_empty q83) q85 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q98 :);
        (Transfer.discharge _ _ _ _ _ q99 q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83 (Type 2) Production) q100 :)
      have q108 := @FQ.Input.knobs._proof_3 q34 q51 q63 q63 (strut z M) (pick z k)
      let q119 := FQ.Input.Map q34 q63 q63
      have q127 := fun (q109 : ShelfModel.Stage) => have q125 := (fun (q110 : ShelfModel.Sample → Production) (q111 : Rep q109 z.p q110) => have q123 := (fun (q112 : Reidx q109) (q113 : (i : ShelfModel.Sample) → Scenery.Beam (q110
        (q112.run i)).toScenery) (q114 : Rep q112.stage M q113) => have q115 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q33 _ q34.f _ (fun i => Production.frame (q110 (q112.run i))) (@Transfer.Prog.models_empty q112.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q33 (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q112.stage) (@Rep.reidx q109 q4 _ z.p q110 q111 q112))) :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q44 _ q63.val _ (fun i => Scenery.Raw (q110 (q112.run i)).toScenery (Production.shard (q110 (q112.run i)))) q115 (@Transfer.Prog.rep_read _ _ _ _ _ q44
        (Transfer.doneClose _ _ q79) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q112.stage) (@Rep.reidx q109 q4 _ z.p q110 q111 q112))) :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q44 _ q63.val _ (fun i => Scenery.Raw (q110 (q112.run i)).toScenery (Production.shard (q110 (q112.run i)))) q116 (@Transfer.Prog.rep_read _ _ _ _ _ q44 (Transfer.doneClose _ _ q79) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q112.stage) (@Rep.reidx q109 q4 _ z.p q110 q111 q112))) :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q117 :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q110 (q112.run i)) (@Transfer.Prog.models_empty q112.stage) (Rep.reidx q111 q112) :); have q121 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery.Beam ρ.2.toScenery) (Beam z) _ M _ q113 q120 q114 :); have q122 := (@Transfer.Prog.fits q112.stage ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Beam ρ.2.toScenery) (fun ρ => Shape.Hom (Scenery.Raw ρ.1.2.toScenery
        (Production.shard ρ.1.2)) (Scenery.Raw ρ.1.2.toScenery (Production.shard ρ.1.2))) (fun ρ => Scenery.strut ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Scenery.Beam ρ.2.toScenery) (Beam z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) M) q119 (fun i => ⟨⟨PUnit.unit, q110 (q112.run i)⟩, q113 i⟩) q121 q118 :);
        (Transfer.doneBase q112.stage _ q122 :) :); (Transfer.discharge _ _ (Beam z) _ _ (@Transfer.Prog.rep_readType q109 _ _ _ _ (@Transfer.Prog.models_push q109 (PUnit.{1}) _ q4 _ z.p _ q110
        (@Transfer.Prog.models_empty q109) q111)) q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q109 (Type 2) Production) q125 :)
      let q141 := FQ.Input.Map q34 q51 q63
      have q150 := fun (q131 : ShelfModel.Stage) => have q148 := (fun (q132 : ShelfModel.Sample → Production) (q133 : Rep q131 z.p q132) => have q145 := (fun (q134 : Reidx q131) (q135 : (i : ShelfModel.Sample) → Scenery.Pad (q132
        (q134.run i)).toScenery) (q136 : Rep q134.stage k q135) => have q137 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q33 _ q34.f _ (fun i => Production.frame (q132 (q134.run i))) (@Transfer.Prog.models_empty q134.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q33 (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q134.stage) (@Rep.reidx q131 q4 _ z.p q132 q133 q134))) :);
        have q138 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q44 _ q51.val _ (fun i => Scenery.Stereo (q132 (q134.run i)).toScenery (Production.shard (q132 (q134.run i)))) q137 (@Transfer.Prog.rep_read _ _ _ _ _ q44
        (Transfer.doneClose _ _ q48) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q134.stage) (@Rep.reidx q131 q4 _ z.p q132 q133 q134))) :); have q139 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q44 _ q63.val _ (fun i => Scenery.Raw (q132 (q134.run i)).toScenery (Production.shard (q132 (q134.run i)))) q138 (@Transfer.Prog.rep_read _ _ _ _ _ q44 (Transfer.doneClose _ _ q79) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q134.stage) (@Rep.reidx q131 q4 _ z.p q132 q133 q134))) :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q139 :);
        have q142 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q132 (q134.run i)) (@Transfer.Prog.models_empty q134.stage) (Rep.reidx q133 q134) :); have q143 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery.Pad ρ.2.toScenery) (Pad z) _ k _ q135 q142 q136 :); have q144 := (@Transfer.Prog.fits q134.stage ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Pad ρ.2.toScenery) (fun ρ => Shape.Hom (Scenery.Stereo ρ.1.2.toScenery
        (Production.shard ρ.1.2)) (Scenery.Raw ρ.1.2.toScenery (Production.shard ρ.1.2))) (fun ρ => Scenery.pick ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Scenery.Pad ρ.2.toScenery) (Pad z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) k) q141 (fun i => ⟨⟨PUnit.unit, q132 (q134.run i)⟩, q135 i⟩) q143 q140 :);
        (Transfer.doneBase q134.stage _ q144 :) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q132 (@Transfer.Prog.models_empty q131) q133 :); have q147 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Scenery.Pad ρ.2.toScenery) _ _ q146 :); (Transfer.discharge _ _ _ _ _ q147 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q131 (Type 2) Production) q148 :)
      have q172 := fun (q1 : ShelfModel.Stage) => have q170 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q168 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q165 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run (q7.run i))).toScenery) (q9 : Rep q7.stage j q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i =>
        q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Beam ρ.2.toScenery) _ _ q10 :); have q164 := (fun (q12 : Reidx q7.stage)
        (q13 : (i : ShelfModel.Sample) → Scenery.Beam (q2 (q5.run (q7.run (q12.run i)))).toScenery) (q14 : Rep q12.stage M q13) => have q161 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run (q7.run
        (q12.run (q15.run i))))).toScenery) (q17 : Rep q15.stage k q16) => have q18 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q12) q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i =>
        q2 (q5.run (q7.run (q12.run (q15.run i))))) (@Transfer.Prog.models_empty q15.stage) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => (Scenery.stage ρ.2.toScenery).D → (Scenery.stage ρ.2.toScenery).D → ℤ) _ _ q19 :);
        have q155 := (fun (q21 : Obj.El (Lane z)) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → (Scenery.stage (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery).D → (Scenery.stage (q2 (q5.run (q7.run (q12.run
        (q15.run (q22.run i)))))).toScenery).D → ℤ) (q24 : Rep q22.stage q21 q23) => have q61 := (fun (q25 : ShelfModel.Stage) => have q59 := (fun (q26 : ShelfModel.Sample → Production) (q27 : Rep q25 z.p q26) => have q57 := (fun
        (q28 : Reidx q25) (q29 : (i : ShelfModel.Sample) → (Scenery.stage (q26 (q28.run i)).toScenery).D → (Scenery.stage (q26 (q28.run i)).toScenery).D → ℤ) (q30 : Rep q28.stage q21 q29) => have q31 := (Transfer.Prog.models_push _
        (fun ρ => Production) q4 _ z.p _ (fun i => q26 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q27 q28) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q31 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q33 _ q34.f _ (fun i => Production.frame (q26 (q28.run i))) (@Transfer.Prog.models_empty q28.stage) q32 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ z.p _ (fun i => q26 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q27 q28) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q49 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q44 _ q51.val _ (fun i => Scenery.Stereo (q26 (q28.run i)).toScenery (Production.shard (q26 (q28.run i)))) q35 q50 :); have q53 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.1.2.g) q44 _ q51.val _ (fun i => Scenery.Stereo (q26 (q28.run i)).toScenery (Production.shard (q26 (q28.run i)))) q52 q50 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q53 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => (Scenery.stage ρ.2.toScenery).D → (Scenery.stage ρ.2.toScenery).D → ℤ) (Lane z) _ q21 _ q29 q49 q30 :); have q56 := (@Transfer.Prog.fits q28.stage
        ((ρ : (_ : PUnit.{1}) × Production) × ((Scenery.stage ρ.2.toScenery).D → (Scenery.stage ρ.2.toScenery).D → ℤ)) (fun ρ => Shape.Hom (Stage.S (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Stage.S
        (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2))) (fun ρ => Stage.laneMul (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        (Scenery.stage ρ.2.toScenery).D → (Scenery.stage ρ.2.toScenery).D → ℤ) (Lane z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q21) (FQ.Input.Map q34 q51 q51) (fun i => ⟨⟨PUnit.unit, q26
        (q28.run i)⟩, q29 i⟩) q55 q54 :); (Transfer.doneBase q28.stage _ q56 :) :); (Transfer.discharge _ _ (Lane z) _ _ (@Transfer.Prog.rep_readType q25 _ _ _ _ (@Transfer.Prog.models_push q25 (PUnit.{1}) _ q4 _ z.p _ q26
        (@Transfer.Prog.models_empty q25) q27)) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Production) q59 :) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _
        (@Transfer.Prog.models_push _ _ _ _ _ q21 _ q23 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.p _ q18 q22)) q24) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
        FQ.Frame) q33 _ q34.f _ (fun i => Production.frame (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i))))))) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q33 (frameOf._proof_1 z.p) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ q4 _ z.p _ q18 q22))) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q44 _ q51.val _ (fun i =>
        Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))))) q66 (@Transfer.Prog.rep_read _ _ _ _ _ q44 (Transfer.doneClose _ _ q48) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ q4 _ z.p _ q18 q22))) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ q4 _ z.p _ q18 q22)) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q44 _ q63.val _ (fun i =>
        Scenery.Raw (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))))) q67 q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.1.2.g) q44 _ q51.val _ (fun i => Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))))) q81
        (@Transfer.Prog.rep_read _ _ _ _ _ q44 (Transfer.doneClose _ _ q48) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ q4 _ z.p _ q18 q22))) :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))) (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ q4 _ z.p _ q18 q22) :);
        have q104 := (Rep.reidx (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q8 q9 q12) q15) q22 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery) (Pad z) _ j _ (fun i => q8 (q12.run (q15.run
        (q22.run i)))) q103 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q102) _ q105 :); have q107 := (@Transfer.Prog.models_push q22.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q93 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q44 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q44 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q44
        (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) q33 Transfer.Prog.empty q34.f) q51.val) q63.val) q51.val) (poke z j) (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q7.run (q12.run (q15.run
        (q22.run i))))))⟩, Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))))⟩, Scenery.Raw (q2 (q5.run (q7.run (q12.run (q15.run
        (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))))⟩, Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run
        (q15.run (q22.run i)))))))⟩) (fun i => Scenery.poke (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i))))))) (q8 (q12.run (q15.run
        (q22.run i))))) q82 q106 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q127) _ (@Transfer.Prog.models_push _ _ _ _ _ M _ _ q103 (@Rep.reidx _ _ _ M _ (@Rep.reidx _ _ _ M q13 q14 q15) q22)) :);
        have q129 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q44 _ q63.val _ (fun i => Scenery.Raw (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run
        (q22.run i)))))))) q81 q80 :); have q130 := (@Transfer.Prog.models_push q22.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q119 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q44 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q44 (Transfer.Prog.push
        ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) q33 Transfer.Prog.empty q34.f) q51.val) q63.val) q63.val) (strut z M) (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run
        (q7.run (q12.run (q15.run (q22.run i))))))⟩, Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))))⟩, Scenery.Raw (q2 (q5.run (q7.run
        (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))))⟩, Scenery.Raw (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run
        (q7.run (q12.run (q15.run (q22.run i)))))))⟩) (fun i => Scenery.strut (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i))))))) (q13 (q15.run
        (q22.run i)))) q129 q128 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q150) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q103 (@Rep.reidx _ _ _ k q16 q17 q22)) :);
        have q152 := (@Transfer.Prog.models_push q22.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q141
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q119 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q44 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q44 (Transfer.Prog.push
        ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) q33 Transfer.Prog.empty q34.f) q51.val) q63.val) q63.val) (strut z M)) (pick z k) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame
        (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i))))))⟩, Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))))⟩, Scenery.Raw (q2
        (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))))⟩, Scenery.Raw (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard
        (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))))⟩, Scenery.strut (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i))))))) (q13 (q15.run
        (q22.run i)))⟩) (fun i => Scenery.pick (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i))))))) (q16 (q22.run i))) q130 q151 :);
        have q153 := (@Transfer.Prog.models_push q22.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q141
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q93 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q44 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q44 (Transfer.Prog.push
        ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) q33 Transfer.Prog.empty q34.f) q51.val) q63.val) q51.val) (poke z j)) q64 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2
        (q5.run (q7.run (q12.run (q15.run (q22.run i))))))⟩, Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))))⟩, Scenery.Raw (q2 (q5.run
        (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))))⟩, Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2
        (q5.run (q7.run (q12.run (q15.run (q22.run i)))))))⟩, Scenery.poke (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i))))))) (q8 (q12.run (q15.run
        (q22.run i))))⟩) (fun i => Scenery.strut (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i))))))) (q13 (q15.run (q22.run i))) ∘ₗ Scenery.pick (q2
        (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i))))))) (q16 (q22.run i))) q107 (Transfer.Prog.rep_read _ _ _ _ _ q108 _ q152) :); (Transfer.tr_eq _ (fun
        (i : ShelfModel.Sample) => Shape.Hom (g := (Production.frame (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i))))))).g) (Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run
        (q7.run (q12.run (q15.run (q22.run i)))))))) (Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i)))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run (q22.run i))))))))) (lane z q21) (Knobs.Arr.comp
        (poke z j) q64) _ _ q62 (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q153) :) :); have q156 := (@Transfer.tr_ex q15.stage (Lane z) (fun i => (Scenery.stage (q2 (q5.run (q7.run (q12.run (q15.run i))))).toScenery).D → (Scenery.stage (q2
        (q5.run (q7.run (q12.run (q15.run i))))).toScenery).D → ℤ) (fun a => lane z a = Knobs.Arr.comp (poke z j) q64) (fun i a => Stage.laneMul (Scenery.stage (q2 (q5.run (q7.run (q12.run (q15.run i))))).toScenery) (Production.shard (q2
        (q5.run (q7.run (q12.run (q15.run i)))))) a = Scenery.poke (q2 (q5.run (q7.run (q12.run (q15.run i))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run i)))))) (q8 (q12.run (q15.run i))) ∘ₗ Scenery.strut (q2
        (q5.run (q7.run (q12.run (q15.run i))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q15.run i)))))) (q13 (q15.run i)) ∘ₗ Scenery.pick (q2 (q5.run (q7.run (q12.run (q15.run i))))).toScenery (Production.shard (q2
        (q5.run (q7.run (q12.run (q15.run i)))))) (q16 i)) q20 q155 :); have q159 := (fun (q157 : ShelfModel.Sample) => q0 (q2 (q5.run (q7.run (q12.run (q15.run q157))))) (q8 (q12.run (q15.run q157))) (q13 (q15.run q157)) (q16 q157) :);
        (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q156 q159) :) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q12) :); have q163 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q162 :); (Transfer.discharge _ _ _ _ _ q163 q161 :) :); (Transfer.discharge _ _
        (Beam z) _ _ q11 q164 :) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q167 := (Transfer.Prog.rep_readType _
        (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q166 :); (Transfer.discharge _ _ _ _ _ q167 q165 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q168 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q170 :)
      exact Transfer.doneClose _ _ q172); clear j k M; intro P j M k); exact ⟨_, P.block_eq ..⟩

theorem proj_lane (j k) :
    ∃ a, z.lane a = (z.poke j).comp (z.pick k) := by
  (suffices q0 : ∀ (P : Production) (j k : Scenery.Pad P.toScenery), ∃ a, Stage.laneMul (Scenery.stage P.toScenery) (Production.shard P) a = Scenery.poke P.toScenery (Production.shard P) j ∘ₗ Scenery.pick P.toScenery
     (Production.shard P) k from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed Production
      let q27 := fixed FQ.Frame
      let q37 := FQ.Input.shapes (input z)
      have q41 := fun (q29 : ShelfModel.Stage) => have q39 := (fun (q30 : ShelfModel.Sample → Production) (q31 : Rep q29 z.p q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q30
        (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q30 (@Transfer.Prog.models_empty q29) q31 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 z.p) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q27 _ ((input z).f) _ (fun i => Production.frame (q30 i)) (@Transfer.Prog.models_empty q29) q34 :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q35 :); have q38 := (@Transfer.Prog.fits q29 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
        (fun ρ => Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q37 (fun i => ⟨PUnit.unit, q30 i⟩) q32 q36 :); (Transfer.doneBase q29 _ q38 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Production) q39 :)
      let q44 := padWire z
      have q59 := @FQ.Input.knobs._proof_3 (input z) q44 (rawWire z) q44 (poke z j) (pick z k)
      have q74 := fun (q63 : ShelfModel.Stage) => have q72 := (fun (q64 : ShelfModel.Sample → Production) (q65 : Rep q63 z.p q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q64
        (@Transfer.Prog.models_empty q63) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q64 (@Transfer.Prog.models_empty q63) q65 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 z.p) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q27 _ ((input z).f) _ (fun i => Production.frame (q64 i)) (@Transfer.Prog.models_empty q63) q68 :);
        have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q69 :); have q71 := (@Transfer.Prog.fits q63 ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Stage.g (Scenery.stage ρ.2.toScenery) (Production.shard ρ.2)))
        (fun ρ => Scenery.Raw ρ.2.toScenery (Production.shard ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q37 (fun i => ⟨PUnit.unit, q64 i⟩) q66 q70 :); (Transfer.doneBase q63 _ q71 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 (Type 2) Production) q72 :)
      let q88 := FQ.Input.Map (input z) (rawWire z) q44
      have q97 := fun (q78 : ShelfModel.Stage) => have q95 := (fun (q79 : ShelfModel.Sample → Production) (q80 : Rep q78 z.p q79) => have q92 := (fun (q81 : Reidx q78) (q82 : (i : ShelfModel.Sample) → Scenery.Pad (q79
        (q81.run i)).toScenery) (q83 : Rep q81.stage j q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q27 _ ((input z).f) _ (fun i => Production.frame (q79 (q81.run i))) (@Transfer.Prog.models_empty q81.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q27 (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx q78 q4 _ z.p q79 q80 q81))) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q37 _ ((rawWire z).val) _ (fun i => Scenery.Raw (q79 (q81.run i)).toScenery (Production.shard (q79 (q81.run i)))) q84 (@Transfer.Prog.rep_read _ _ _ _ _ q37
        (Transfer.doneClose _ _ q74) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx q78 q4 _ z.p q79 q80 q81))) :); have q86 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q37 _ q44.val _ (fun i => Scenery.Stereo (q79 (q81.run i)).toScenery (Production.shard (q79 (q81.run i)))) q85 (@Transfer.Prog.rep_read _ _ _ _ _ q37 (Transfer.doneClose _ _ q41) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx q78 q4 _ z.p q79 q80 q81))) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q86 :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q79 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q80 q81) :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery.Pad ρ.2.toScenery) (Pad z) _ j _ q82 q89 q83 :); have q91 := (@Transfer.Prog.fits q81.stage ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Pad ρ.2.toScenery) (fun ρ => Shape.Hom (Scenery.Raw ρ.1.2.toScenery
        (Production.shard ρ.1.2)) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))) (fun ρ => Scenery.poke ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Scenery.Pad ρ.2.toScenery) (Pad z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) j) q88 (fun i => ⟨⟨PUnit.unit, q79 (q81.run i)⟩, q82 i⟩) q90 q87 :); (Transfer.doneBase q81.stage _ q91 :) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q79 (@Transfer.Prog.models_empty q78) q80 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q93 :);
        (Transfer.discharge _ _ _ _ _ q94 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 2) Production) q95 :)
      let q110 := FQ.Input.Map (input z) q44 (rawWire z)
      have q119 := fun (q100 : ShelfModel.Stage) => have q117 := (fun (q101 : ShelfModel.Sample → Production) (q102 : Rep q100 z.p q101) => have q114 := (fun (q103 : Reidx q100) (q104 : (i : ShelfModel.Sample) → Scenery.Pad (q101
        (q103.run i)).toScenery) (q105 : Rep q103.stage k q104) => have q106 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q27 _ ((input z).f) _ (fun i => Production.frame (q101 (q103.run i))) (@Transfer.Prog.models_empty q103.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q27 (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q103.stage) (@Rep.reidx q100 q4 _ z.p q101 q102 q103))) :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q37 _ q44.val _ (fun i => Scenery.Stereo (q101 (q103.run i)).toScenery (Production.shard (q101 (q103.run i)))) q106 (@Transfer.Prog.rep_read _ _ _ _ _ q37
        (Transfer.doneClose _ _ q41) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q103.stage) (@Rep.reidx q100 q4 _ z.p q101 q102 q103))) :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q37 _ ((rawWire z).val) _ (fun i => Scenery.Raw (q101 (q103.run i)).toScenery (Production.shard (q101 (q103.run i)))) q107 (@Transfer.Prog.rep_read _ _ _ _ _ q37 (Transfer.doneClose _ _ q74) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q103.stage) (@Rep.reidx q100 q4 _ z.p q101 q102 q103))) :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q108 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q101 (q103.run i)) (@Transfer.Prog.models_empty q103.stage) (Rep.reidx q102 q103) :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery.Pad ρ.2.toScenery) (Pad z) _ k _ q104 q111 q105 :); have q113 := (@Transfer.Prog.fits q103.stage ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Pad ρ.2.toScenery) (fun ρ => Shape.Hom (Scenery.Stereo ρ.1.2.toScenery
        (Production.shard ρ.1.2)) (Scenery.Raw ρ.1.2.toScenery (Production.shard ρ.1.2))) (fun ρ => Scenery.pick ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Scenery.Pad ρ.2.toScenery) (Pad z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) k) q110 (fun i => ⟨⟨PUnit.unit, q101 (q103.run i)⟩, q104 i⟩) q112 q109 :);
        (Transfer.doneBase q103.stage _ q113 :) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q101 (@Transfer.Prog.models_empty q100) q102 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Scenery.Pad ρ.2.toScenery) _ _ q115 :); (Transfer.discharge _ _ _ _ _ q116 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q100 (Type 2) Production) q117 :)
      have q137 := fun (q1 : ShelfModel.Stage) => have q135 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q133 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q130 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run (q7.run i))).toScenery) (q9 : Rep q7.stage j q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i =>
        q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q10 :); have q129 := (fun (q12 : Reidx q7.stage)
        (q13 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run (q7.run (q12.run i)))).toScenery) (q14 : Rep q12.stage k q13) => have q123 := (fun (q15 : Obj.El (Lane z)) (q16 : Reidx q12.stage)
        (q17 : (i : ShelfModel.Sample) → (Scenery.stage (q2 (q5.run (q7.run (q12.run (q16.run i))))).toScenery).D → (Scenery.stage (q2 (q5.run (q7.run (q12.run (q16.run i))))).toScenery).D → ℤ) (q18 : Rep q16.stage q15 q17) =>
        have q54 := (fun (q19 : ShelfModel.Stage) => have q52 := (fun (q20 : ShelfModel.Sample → Production) (q21 : Rep q19 z.p q20) => have q50 := (fun (q22 : Reidx q19) (q23 : (i : ShelfModel.Sample) → (Scenery.stage (q20
        (q22.run i)).toScenery).D → (Scenery.stage (q20 (q22.run i)).toScenery).D → ℤ) (q24 : Rep q22.stage q15 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q20 (q22.run i))
        (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q21 q22) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q27 _ ((input z).f) _
        (fun i => Production.frame (q20 (q22.run i))) (@Transfer.Prog.models_empty q22.stage) q26 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q20 (q22.run i))
        (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q21 q22) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q37 _ q44.val _
        (fun i => Scenery.Stereo (q20 (q22.run i)).toScenery (Production.shard (q20 (q22.run i)))) q28 q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q37 _ q44.val _ (fun i => Scenery.Stereo (q20
        (q22.run i)).toScenery (Production.shard (q20 (q22.run i)))) q45 q43 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
        (Scenery.stage ρ.2.toScenery).D → (Scenery.stage ρ.2.toScenery).D → ℤ) (Lane z) _ q15 _ q23 q42 q24 :); have q49 := (@Transfer.Prog.fits q22.stage
        ((ρ : (_ : PUnit.{1}) × Production) × ((Scenery.stage ρ.2.toScenery).D → (Scenery.stage ρ.2.toScenery).D → ℤ)) (fun ρ => Shape.Hom (Stage.S (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Stage.S
        (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2))) (fun ρ => Stage.laneMul (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        (Scenery.stage ρ.2.toScenery).D → (Scenery.stage ρ.2.toScenery).D → ℤ) (Lane z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q15) (FQ.Input.Map (input z) q44 q44) (fun i => ⟨⟨PUnit.unit, q20
        (q22.run i)⟩, q23 i⟩) q48 q47 :); (Transfer.doneBase q22.stage _ q49 :) :); (Transfer.discharge _ _ (Lane z) _ _ (@Transfer.Prog.rep_readType q19 _ _ _ _ (@Transfer.Prog.models_push q19 (PUnit.{1}) _ q4 _ z.p _ q20
        (@Transfer.Prog.models_empty q19) q21)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 2) Production) q52 :) :); have q55 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q12) q16 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q12.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
        (Scenery.stage ρ.2.toScenery).D → (Scenery.stage ρ.2.toScenery).D → ℤ) (Lane z) _ q15 _ q17 q56 q18 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q57 :); have q60 := (Transfer.Prog.models_push _
        (fun ρ => FQ.Frame) q27 _ ((input z).f) _ (fun i => Production.frame (q2 (q5.run (q7.run (q12.run (q16.run i)))))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q27 (frameOf._proof_1 z.p) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q16.stage) q55)) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q56 :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.2.g) q37 _ q44.val _ (fun i => Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q16.run i))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q16.run i))))))) q60 q61 :);
        have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ q56 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q37 _ ((rawWire z).val) _ (fun i => Scenery.Raw (q2 (q5.run (q7.run (q12.run
        (q16.run i))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q16.run i))))))) q62 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q37 _ q44.val _ (fun i => Scenery.Stereo (q2 (q5.run (q7.run
        (q12.run (q16.run i))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q16.run i))))))) q76 q61 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q97) _
        (@Transfer.Prog.models_push _ _ _ _ _ j _ _ q56 (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q8 q9 q12) q16)) :); have q99 := (@Transfer.Prog.models_push q16.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q88 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q37 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q37 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q37
        (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) q27 Transfer.Prog.empty (input z).f) q44.val) (rawWire z).val) q44.val) (poke z j) (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q7.run (q12.run
        (q16.run i)))))⟩, Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q16.run i))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q16.run i))))))⟩, Scenery.Raw (q2 (q5.run (q7.run (q12.run (q16.run i))))).toScenery
        (Production.shard (q2 (q5.run (q7.run (q12.run (q16.run i))))))⟩, Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q16.run i))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q16.run i))))))⟩) (fun i => Scenery.poke (q2
        (q5.run (q7.run (q12.run (q16.run i))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q16.run i)))))) (q8 (q12.run (q16.run i)))) q77 q98 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q119) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q56 (@Rep.reidx _ _ _ k q13 q14 q16)) :); have q121 := (@Transfer.Prog.models_push q16.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q110 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q88 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q37 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q37 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q37
        (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) q27 Transfer.Prog.empty (input z).f) q44.val) (rawWire z).val) q44.val) (poke z j)) (pick z k) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q7.run (q12.run
        (q16.run i)))))⟩, Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q16.run i))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q16.run i))))))⟩, Scenery.Raw (q2 (q5.run (q7.run (q12.run (q16.run i))))).toScenery
        (Production.shard (q2 (q5.run (q7.run (q12.run (q16.run i))))))⟩, Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q16.run i))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q16.run i))))))⟩, Scenery.poke (q2 (q5.run
        (q7.run (q12.run (q16.run i))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q16.run i)))))) (q8 (q12.run (q16.run i)))⟩) (fun i => Scenery.pick (q2 (q5.run (q7.run (q12.run (q16.run i))))).toScenery (Production.shard
        (q2 (q5.run (q7.run (q12.run (q16.run i)))))) (q13 (q16.run i))) q99 q120 :); (Transfer.tr_eq _ (fun (i : ShelfModel.Sample) => Shape.Hom (g := (Production.frame (q2 (q5.run (q7.run (q12.run (q16.run i)))))).g) (Scenery.Stereo (q2
        (q5.run (q7.run (q12.run (q16.run i))))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run (q16.run i))))))) (Scenery.Stereo (q2 (q5.run (q7.run (q12.run (q16.run i))))).toScenery (Production.shard (q2 (q5.run (q7.run
        (q12.run (q16.run i)))))))) (lane z q15) (Knobs.Arr.comp (poke z j) (pick z k)) _ _ q58 (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q121) :) :); have q124 := (@Transfer.tr_ex q12.stage (Lane z) (fun i => (Scenery.stage (q2 (q5.run
        (q7.run (q12.run i)))).toScenery).D → (Scenery.stage (q2 (q5.run (q7.run (q12.run i)))).toScenery).D → ℤ) (fun a => lane z a = Knobs.Arr.comp (poke z j) (pick z k)) (fun i a => Stage.laneMul (Scenery.stage (q2 (q5.run (q7.run
        (q12.run i)))).toScenery) (Production.shard (q2 (q5.run (q7.run (q12.run i))))) a = Scenery.poke (q2 (q5.run (q7.run (q12.run i)))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run i))))) (q8 (q12.run i)) ∘ₗ Scenery.pick (q2
        (q5.run (q7.run (q12.run i)))).toScenery (Production.shard (q2 (q5.run (q7.run (q12.run i))))) (q13 i)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx q3 q5) q7) q12))) q123 :); have q127 := (fun (q125 : ShelfModel.Sample) => q0 (q2 (q5.run (q7.run (q12.run q125)))) (q8 (q12.run q125)) (q13 q125) :); (Transfer.doneBase q12.stage _
        (Transfer.finish _ _ q124 q127) :) :); (Transfer.discharge _ _ _ _ _ q11 q129 :) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
        (Rep.reidx q3 q5) :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q131 :); (Transfer.discharge _ _ _ _ _ q132 q130 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q135 :)
      exact Transfer.doneClose _ _ q137); clear j k; intro P j k); classical
  have h := P.block_eq P.shard j k 1
  rw [P.strut_one, LinearMap.id_comp] at h
  exact ⟨_,h⟩

end OAI.NumberTheory.EllipticRank.Casting.Performance
