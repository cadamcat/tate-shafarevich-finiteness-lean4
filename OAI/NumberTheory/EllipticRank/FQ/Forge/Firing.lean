-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Stock
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Panel
public import OAI.NumberTheory.EllipticRank.FQ.Press.Song

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open Classical
variable {z : Input}

def gap (v : Mode z) (d : ℝˢ) : ℝˢ := Transfer.Prog.read ((_ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × ℝ) (fun ρ => ℝ) (fun ρ => DFunLike.coe (δ (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) d) (fixed ℝ) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q15 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2
                                             (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                             (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q5 q9 q6 :); have q13 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage d q7) =>
                                             have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q7 q10 q8 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => DFunLike.coe (δ ρ.1.2) ρ.2) _ (fixed ℝ) _ q11
                                             (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q13 :) :); (Transfer.discharge _ _
                                             (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q15 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q17 :)
                                           exact Transfer.doneClose _ _ q19))
def bar (v : Mode z) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => ℝ) (fun ρ => hurdle (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option
  (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) (fixed ℝ) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2
                                    (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                    (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => hurdle ρ.1.2 ρ.2) _
                                    (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                    (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q12 :)
                                  exact Transfer.doneClose _ _ q14))

theorem gap_cases (v : Mode z) (d : ℝˢ) :
    |gap v d| ≤ |d| := by (suffices q0 : ∀ (capture : Frame), ∀ (x5 : Option capture.K.V), ∀ (x6 : ℝ), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (DFunLike.coe (δ x5) x6)) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x6) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              let q9 := fixed ℝ
                              have q10 := @internal_abs ℝ Real.linearOrder Real.instAddGroup (gap v d)
                              have q18 := fun (q11 : ShelfModel.Stage) => have q16 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q11 (gap v d) q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (gap v d) _ q12
                                (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q9 _ q14 (@Transfer.tr_std q11 Type ℝ) :); (Transfer.doneBase q11 _ q15 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℝ) q16 :)
                              have q37 := fun (q19 : ShelfModel.Stage) => have q35 := (fun (q20 : ShelfModel.Sample → Frame) (q21 : Rep q19 z.f q20) => have q33 := (fun (q22 : Reidx q19) (q23 : (i : ShelfModel.Sample) → Option (q20
                                (q22.run i)).K.V) (q24 : Rep q22.stage v q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q20 (q22.run i)) (@Transfer.Prog.models_empty q22.stage)
                                (Rep.reidx q21 q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q23 q27 q24 :); have q31 := (fun (q25 : ShelfModel.Sample → ℝ) (q26 : Rep q22.stage d q25) =>
                                have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ d _ q25 q28 q26 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => DFunLike.coe (δ ρ.1.2) ρ.2) _ q9 _ q29
                                (@Transfer.tr_std q22.stage Type ℝ) :); (Transfer.doneBase q22.stage _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage Type ℝ) q31 :) :); (Transfer.discharge _ _ (modes z) _ _
                                (@Transfer.Prog.rep_readType q19 _ _ _ _ (@Transfer.Prog.models_push q19 (PUnit.{1}) _ _ _ z.f _ q20 (@Transfer.Prog.models_empty q19) q21)) q33 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 2) Frame) q35 :)
                              have q45 := @internal_abs ℝ Real.linearOrder Real.instAddGroup d
                              have q53 := fun (q46 : ShelfModel.Stage) => have q51 := (fun (q47 : ShelfModel.Sample → ℝ) (q48 : Rep q46 d q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ d _ q47
                                (@Transfer.Prog.models_empty q46) q48 :); have q50 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q9 _ q49 (@Transfer.tr_std q46 Type ℝ) :); (Transfer.doneBase q46 _ q50 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type ℝ) q51 :)
                              have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q63 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
                                (q6 : Rep q4.stage v q5) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                have q39 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q5 q38 q6 :); have q61 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage d q7) =>
                                have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ d _ q7 q39 q8 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q40 :); have q42 := (Transfer.Prog.models_push _
                                (fun ρ => ℝ) q9 _ (gap v d) _ (fun i => DFunLike.coe (δ (q5 i)) (q7 i)) (@Transfer.Prog.models_empty q4.stage) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q42 :);
                                have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (|gap v d|) _ (fun i => |DFunLike.coe (δ (q5 i)) (q7 i)|) (@Transfer.Prog.models_empty q4.stage) (Transfer.rep_rewrite _ _ _ q10 _ _ q43) :);
                                have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ d _ q7 (@Transfer.Prog.models_empty q4.stage) q8 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q54 :);
                                have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (|d|) _ (fun i => |q7 i|) q44 (Transfer.rep_rewrite _ _ _ q45 _ _ q55) :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                ρ.1.2 ≤ ρ.2) _ _ q56 :); have q59 := (fun (q58 : ShelfModel.Sample) => q0 (q2 (q4.run q58)) (q5 q58) (q7 q58) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q57 q59) :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q61 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q65 :)
                              exact Transfer.doneClose _ _ q67); clear v d; intro capture v d); cases v <;> simp [δ]

theorem bar_mod (v : Mode z) : z.G.Mod (bar v) := by
  rcases show bar v = 1 ∨ bar v = z.D from by
    (suffices q0 : ∀ (capture : Frame) (v : Option capture.K.V), hurdle capture v = 1 ∨ hurdle capture v = capture.depth from (by
        set_option backward.isDefEq.respectTransparency false in
        have q20 := fun (q7 : ShelfModel.Stage) => have q18 := (fun (q8 : ShelfModel.Sample → Frame) (q9 : Rep q7 z.f q8) => have q16 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → Option (q8 (q10.run i)).K.V)
          (q12 : Rep q10.stage v q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => hurdle ρ.1.2 ρ.2) _ (fixed ℝ) _ q14
          (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q15 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ z.f _ q8
          (@Transfer.Prog.models_empty q7) q9)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Frame) q18 :)
        have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
          (q6 : Rep q4.stage v q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q5 q21 q6 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q22 :); have q24 := (Transfer.tr_eq _ _
          (bar v) _ _ _ q23 (@Transfer.tr_std q4.stage ℝ 1) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.D._proof_1 z) _ q21 :); have q26 := (Transfer.tr_eq _ _ (bar v) (Input.D z) _ _ q23 q25 :); have q28 := (fun
          (q27 : ShelfModel.Sample) => q0 (q2 (q4.run q27)) (q5 q27) :); have q29 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q24 q26) q28 :); (Transfer.doneBase q4.stage _ q29 :) :); (Transfer.discharge _ _ (modes z) _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q32 :)
        exact Transfer.doneClose _ _ q34); clear v; intro capture v); cases v <;> simp [hurdle]
    with h|h <;> rw [h] <;> (first
                             | (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                let q4 := Tropic.Step.one q3
                                let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                have q7 := fun (q1 : ¬Scale.Mod z.G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3
                                  (Scale.v z.G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Scale.v z.G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                exact byContradiction q7)
                             | (set_option backward.isDefEq.respectTransparency false in
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                let q5 := Tropic.Step.one q4
                                have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                have q8 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                have q10 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.D z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => Tropic.Op.sub q4
                                                                      (Input.D z) (Input.B z))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Input.B z) fun h => Tropic.Op.sub q4 (Input.B z) (Input.l z)) (Tropic.fork q4 6 (fun h =>
                                  Input.l z) fun h => Tropic.Op.sub q4 (Input.l z) (Input.L z))) }) 3 (Tropic.Op.sub q4 (Input.D z) (Input.B z)) 15 rfl rfl
                                have q11 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.D z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => Tropic.Op.sub q4
                                                                      (Input.D z) (Input.B z))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Input.B z) fun h => Tropic.Op.sub q4 (Input.B z) (Input.l z)) (Tropic.fork q4 6 (fun h =>
                                  Input.l z) fun h => Tropic.Op.sub q4 (Input.l z) (Input.L z))) }) 4 (Input.B z) 15 rfl rfl
                                have q12 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.D z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => Tropic.Op.sub q4
                                                                      (Input.D z) (Input.B z))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Input.B z) fun h => Tropic.Op.sub q4 (Input.B z) (Input.l z)) (Tropic.fork q4 6 (fun h =>
                                  Input.l z) fun h => Tropic.Op.sub q4 (Input.l z) (Input.L z))) }) 1 (Input.D z) 15 rfl rfl
                                have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q4 (Input.D z) (Input.B z))
                                have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 15 rfl rfl) _ _ q11 (@Tropic.Op.subRow q4 _ _)) _
                                  (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                have q15 := Tropic.Lin.ofZero _ _ true (Input.D z) _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                have q16 := And.left (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                                have q17 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Input.D z) (Input.B z))) (Tropic.Op.leSub q4 (Input.D z) (Input.B z)) q16
                                have q18 := Tropic.Lin.ofGood _ _ _ (Input.D z) _ _ _ q10 q17
                                have q19 := Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q18
                                have q20 := And.right (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                                have q21 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Input.B z) (Input.l z))) (Tropic.Op.leSub q4 (Input.B z) (Input.l z)) q20
                                have q22 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.D z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => Tropic.Op.sub q4
                                                                      (Input.D z) (Input.B z))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Input.B z) fun h => Tropic.Op.sub q4 (Input.B z) (Input.l z)) (Tropic.fork q4 6 (fun h =>
                                  Input.l z) fun h => Tropic.Op.sub q4 (Input.l z) (Input.L z))) }) 5 (Tropic.Op.sub q4 (Input.B z) (Input.l z)) 15 rfl rfl
                                have q23 := Tropic.Lin.ofGood _ _ _ (Input.D z) _ _ _ q22 q21
                                have q24 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.D z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => Tropic.Op.sub q4
                                                                      (Input.D z) (Input.B z))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Input.B z) fun h => Tropic.Op.sub q4 (Input.B z) (Input.l z)) (Tropic.fork q4 6 (fun h =>
                                  Input.l z) fun h => Tropic.Op.sub q4 (Input.l z) (Input.L z))) }) 2 (Input.L z) 15 rfl rfl
                                have q25 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.D z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => Tropic.Op.sub q4
                                                                      (Input.D z) (Input.B z))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Input.B z) fun h => Tropic.Op.sub q4 (Input.B z) (Input.l z)) (Tropic.fork q4 6 (fun h =>
                                  Input.l z) fun h => Tropic.Op.sub q4 (Input.l z) (Input.L z))) }) 7 (Tropic.Op.sub q4 (Input.l z) (Input.L z)) 15 rfl rfl
                                have q26 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Input.l z) (Input.L z))) (Tropic.Op.leSub q4 (Input.l z) (Input.L z)) (And.left q8)
                                have q27 := Tropic.Lin.ofGood _ _ _ (Input.D z) _ _ _ q25 q26
                                have q39 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.D z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => Tropic.Op.sub q4
                                                                      (Input.D z) (Input.B z))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Input.B z) fun h => Tropic.Op.sub q4 (Input.B z) (Input.l z)) (Tropic.fork q4 6 (fun h =>
                                  Input.l z) fun h => Tropic.Op.sub q4 (Input.l z) (Input.L z))) }) 0 q5 15 rfl rfl
                                have q42 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.D z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => Tropic.Op.sub q4
                                                                   (Input.D z) (Input.B z))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Input.B z) fun h => Tropic.Op.sub q4 (Input.B z) (Input.l z)) (Tropic.fork q4 6 (fun h => Input.l z)
                                  fun h => Tropic.Op.sub q4 (Input.l z) (Input.L z))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 15 1)))))) 15 rfl rfl
                                have q44 := fun (q1 : ¬Scale.Mod z.G (Input.D z)) => have q33 := (fun (q30 : Tropic.Good q4 true true (Input.D z)) => have q31 := (Tropic.Step.sign_zero q4 (Input.D z) (@And.left _ _ (@And.right _ _
                                  (@Input.d_size z))) q30 :); (Tropic.Step.cmp_z q4 (Scale.v z.G) (Input.D z) q5 q1 q31 :) :); have q35 := (fun (q9 : ¬Tropic.Promo q4 true (Input.D z) (Input.L z)) => have q28 := (Tropic.Lin.plus _ _ _ _
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q23 _ q28 :); (Tropic.Lin.finish q4
                                  ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.D z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => Tropic.Op.sub q4 (Input.D z) (Input.B z)))
                                       (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Input.B z) fun h => Tropic.Op.sub q4 (Input.B z) (Input.l z)) (Tropic.fork q4 6 (fun h => Input.l z) fun h => Tropic.Op.sub q4 (Input.l z)
                                  (Input.L z))) }) true (Input.D z) true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot
                                  (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q29) 0
                                  (@Tropic.checked q4 _ _ 15 rfl rfl) q33 :) :); have q36 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q35) :); have q37 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Input.D z) q5 q1 :);
                                  have q38 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q36 q37 :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q39 (And.right q8) q38 (Tropic.Mag.rootMark q4 (Scale.v z.G)) :);
                                  have q41 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.weak q4 _ _ _ _ _ q12 _ _ q24 q36 q37 (@Tropic.Mag.twoMark q4 _)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q12 q1 q7 _ q41 q42 :);
                                  (Tropic.Mag.finish _ _ q43 :)
                                exact byContradiction q44))

def fuel (v : Mode z) (j : Key (abc z)) : Bed z := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Alphabet.Key (letters (delta% (delta% ρ.1).2))) (fun ρ => Material (delta% (delta% (delta% ρ.1).1).2))
  (fun ρ => temper (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Alphabet.Key (letters (delta% (delta% ρ.1).2))) (keys (abc z)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) j) (beds z) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q21 := (fun (q4 : Reidx q1)
                                                          (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
                                                          (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q7 :);
                                                          have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :);
                                                          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q9 :); have q19 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2
                                                          (q4.run (q11.run i))))) (q13 : Rep q11.stage j q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run i)))
                                                          (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5
                                                          (q11.run i)) q14 (@Rep.reidx _ _ _ v q5 q6 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) (keys (abc z)) _ j _ q12 q15 q13 :);
                                                          have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q14 :); have q18 := (@Transfer.Prog.fits q11.stage
                                                          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Alphabet.Key (letters ρ.1.2)) (fun ρ => Material ρ.1.1.2) (fun ρ => temper ρ.1.2 ρ.2) (Transfer.Prog.push
                                                          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key (letters ρ.1.2)) (keys (abc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V)
                                                          (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) j) (beds z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5
                                                          (q11.run i)⟩, q12 i⟩) q16 q17 :); (Transfer.doneBase q11.stage _ q18 :) :); (Transfer.discharge _ _ (keys (abc z)) _ _ q10 q19 :) :); (Transfer.discharge _ _ (modes z) _ _
                                                          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q21 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q23 :)
                                                        exact Transfer.doneClose _ _ q25))

theorem mirror_fuel (ω : Oracle.Eye) (v) {j} (h : (stock z).OpenKey j) :
    (fuel v j).Mirror ω := by
  rw [show fuel v j = raw j.tag (gap v j.time) from by (suffices q0 : ∀ (capture : Frame), ∀ (x7 : Option capture.K.V), ∀ {x8 : Alphabet.Key (letters capture)}, @Eq (Slab (Catalog.Sym (Catalog.tokens capture.C))) (temper x7 x8) (seed x8.tag
                                                          (DFunLike.coe (δ x7) x8.time)) from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have q36 := fun (q14 : ShelfModel.Stage) => have q34 := (fun (q15 : ShelfModel.Sample → Frame) (q16 : Rep q14 z.f q15) => have q32 := (fun (q17 : Reidx q14)
                                                             (q18 : (i : ShelfModel.Sample) → Option (q15 (q17.run i)).K.V) (q19 : Rep q17.stage v q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
                                                             (abc z) _ (fun i => letters (q15 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _
                                                             (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx q14 _ _ z.f q15 q16 q17))) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             Alphabet.Key ρ.2) _ _ q20 :); have q30 := (fun (q22 : Reidx q17.stage) (q23 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q15 (q17.run (q22.run i)))))
                                                             (q24 : Rep q22.stage j q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q15 (q17.run (q22.run i)))
                                                             (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q16 q17) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q18
                                                             (q22.run i)) q25 (@Rep.reidx _ _ _ v q18 q19 q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) (keys (abc z)) _ j _ q23 q26 q24 :);
                                                             have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q25 :); have q29 := (@Transfer.Prog.fits q22.stage
                                                             ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Alphabet.Key (letters ρ.1.2)) (fun ρ => Material ρ.1.1.2) (fun ρ => temper ρ.1.2 ρ.2) (Transfer.Prog.push
                                                             ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key (letters ρ.1.2)) (keys (abc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V)
                                                             (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) j) (beds z) (fun i => ⟨⟨⟨PUnit.unit, q15 (q17.run (q22.run i))⟩, q18
                                                             (q22.run i)⟩, q23 i⟩) q27 q28 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _ (keys (abc z)) _ _ q21 q30 :) :); (Transfer.discharge _ _ (modes z) _ _
                                                             (@Transfer.Prog.rep_readType q14 _ _ _ _ (@Transfer.Prog.models_push q14 (PUnit.{1}) _ _ _ z.f _ q15 (@Transfer.Prog.models_empty q14) q16)) q32 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Frame) q34 :)
                                                           have q63 := fun (q45 : ShelfModel.Stage) => have q61 := (fun (q46 : ShelfModel.Sample → Frame) (q47 : Rep q45 z.f q46) => have q59 := (fun (q48 : Reidx q45)
                                                             (q49 : (i : ShelfModel.Sample) → Option (q46 (q48.run i)).K.V) (q50 : Rep q48.stage v q49) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                             (fun i => q46 (q48.run i)) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q47 q48) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V)
                                                             (modes z) _ v _ q49 q53 q50 :); have q57 := (fun (q51 : ShelfModel.Sample → ℝ) (q52 : Rep q48.stage (Key.time j) q51) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                             (fixed ℝ) _ (Key.time j) _ q51 q54 q52 :); have q56 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => DFunLike.coe (δ ρ.1.2) ρ.2) _ (fixed ℝ) _ q55
                                                             (@Transfer.tr_std q48.stage Type ℝ) :); (Transfer.doneBase q48.stage _ q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48.stage Type ℝ) q57 :) :);
                                                             (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q45 _ _ _ _ (@Transfer.Prog.models_push q45 (PUnit.{1}) _ _ _ z.f _ q46
                                                             (@Transfer.Prog.models_empty q45) q47)) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 (Type 2) Frame) q61 :)
                                                           have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q76 := (fun (q4 : Reidx q1)
                                                             (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
                                                             (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q7 :);
                                                             have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :);
                                                             have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q9 :); have q74 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2
                                                             (q4.run (q11.run i))))) (q13 : Rep q11.stage j q12) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run i)))
                                                             (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5
                                                             (q11.run i)) q37 (@Rep.reidx _ _ _ v q5 q6 q11) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) (keys (abc z)) _ j _ q12 q38 q13 :);
                                                             have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _
                                                             (fun i => letters (q2 (q4.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q37) :);
                                                             have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.2) (keys (abc z)) _ j _ q12 q41 q13 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.tag._proof_1
                                                             (abc z) j) _ q42 :); have q44 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Tag) (tags (abc z))
                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Key.tag j) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run i))⟩) (fun i =>
                                                             (q12 i).tag) q37 q43 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.time._proof_1 (abc z) j) _ q42 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                             (Key.time j) _ (fun i => (q12 i).time) q38 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q65 :); have q67 := (Transfer.Prog.models_push _
                                                             (fun ρ => ℝ) (fixed ℝ) _ (gap v (Key.time j)) _ (fun i => DFunLike.coe (δ (q5 (q11.run i))) (q12 i).time) q44 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
                                                             (@raw._proof_1 z (Key.tag j) (gap v (Key.time j))) _ q67 :); have q69 := (Transfer.tr_eq _ _ (fuel v j) (raw (Key.tag j) (gap v (Key.time j))) _ _ q40 q68 :); have q72 := (fun
                                                             (q70 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run q70))) (q5 (q11.run q70)) (q12 q70) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q69 q72) :) :);
                                                             (Transfer.discharge _ _ (keys (abc z)) _ _ q10 q74 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                             (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q78 :)
                                                           exact Transfer.doneClose _ _ q80); clear v j h; intro capture v j); rfl]
  exact h.1.2 _ _ (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := gap v (Key.time j)
                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                       let q5 := Tropic.Op.sub q4 |q2| q2
                       let q6 := Tropic.Op.sub q4 |q2| (Tropic.Op.neg q4 q2)
                       let q7 := Tropic.Step.one q4
                       let q8 := Tropic.Op.sub q4 |Key.time j| (Key.time j)
                       let q9 := Tropic.Op.neg q4 (Key.time j)
                       let q10 := Tropic.Op.sub q4 |Key.time j| q9
                       let q11 : (Tropic.Basis q4) := { base := 31, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.neg q4 q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.zero q4)) (Tropic.fork q4 3
                                                          (fun h => q5) (Tropic.fork q4 4 (fun h => |q2|) fun h => q6))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Key.time j) (Tropic.fork q4 7 (fun h => q7) fun h => q8))
                         (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => |Key.time j|) fun h => Tropic.Op.sub q4 |q2| |Key.time j|) (Tropic.fork q4 11 (fun h => q9) fun h => q10))) }
                       have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 3 q5 31 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 (|q2|) 31 rfl rfl) (Tropic.Op.subRow q4 (|q2|) q2)
                       have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 5 q6 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 0 _ 31 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 (|q2|) 31 rfl rfl) (@Tropic.Op.subRow q4 _ _)
                       have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                       have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 0 _ 31 rfl rfl) q2 _ (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 2 _ 31 rfl rfl)
                         (@Tropic.Op.negRow q4 q2))
                       have q16 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q14)
                       have q17 := Tropic.spot_intro q4 q11 2 (Tropic.Step.zero q4) 31 rfl rfl
                       have q18 := Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Lin.ofGood _ _ false q2 true _ _ q17 rfl)
                       let q20 := Tropic.Step.two q4
                       have q21 := Tropic.spot_intro q4 q11 6 (Key.time j) 31 rfl rfl
                       have q25 := fun (q23 : Tropic.Good q4 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q23)
                       have q32 := Tropic.spot_intro q4 q11 9 (|Key.time j|) 31 rfl rfl
                       have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 12 q10 31 rfl rfl) _ _ (Tropic.spot_intro q4 q11 11 q9 31 rfl rfl) _ _ q32 (Tropic.Op.subRow q4 (|Key.time j|) q9)
                       have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q8 _ (Tropic.spot_intro q4 q11 8 q8 31 rfl rfl) _ _ q21 _ _ (@Tropic.spot_intro q4 q11 9 _ 31 rfl rfl)
                         (@Tropic.Op.subRow q4 _ _))) _ q33
                       have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q9 _ (@Tropic.spot_intro q4 q11 11 q9 31 rfl rfl) _ _ q21 _ _ q17 (@Tropic.Op.negRow q4 _))) _ q34
                       have q36 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                       have q37 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q17 (Tropic.Step.of_zero _ _ true q36)
                       have q38 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q37
                       have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 q11 _ (@Tropic.Lin.radd q4 q11 q8 _ (Tropic.spot_intro q4 q11 8 q8 31 rfl rfl) _ _ q21 _ _ q32 (@Tropic.Op.subRow q4 _ _)) 2) _ (@Tropic.Lin.rzTimes q4 q11 _
                         (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 10 _ 31 rfl rfl) _ _ q32 _ _ (Tropic.spot_intro q4 q11 4 (|q2|) 31 rfl rfl) (@Tropic.Op.subRow q4 _ _)) 2)
                       have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ q13) _ q41
                       have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 0 _ 31 rfl rfl) q2 _ (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) _ _ q17
                         (@Tropic.Op.negRow q4 q2)) _ (Tropic.Lin.rzNeg _ _ _ q12)) _ q42
                       have q44 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q17 (Tropic.Step.of_zero _ _ false q36)
                       have q53 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q11 5 q6 31 rfl rfl) (@Tropic.Op.maxY q4 q2 _)
                       have q56 := Tropic.spot_intro q4 q11 10 (Tropic.Op.sub q4 |q2| |Key.time j|) 31 rfl rfl
                       have q57 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 |q2| |Key.time j|)) (Tropic.Op.leSub q4 (|q2|) (|Key.time j|)) (@gap_cases z v (Key.time j))
                       have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q56 q57) 2
                       have q86 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ q17 (Tropic.Step.of_zero _ _ false q36)
                       have q95 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q4 q11 3 q5 31 rfl rfl) (@Tropic.Op.maxX q4 q2 _)
                       have q98 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (@Tropic.Lin.ofGood q4 q11 _ q6 _ _ _ q56 q57) 2
                       have q121 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot
                         (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 1)))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 31 1))) 2))) 31 rfl rfl
                       have q123 := fun (q1 : ¬Scale.Mod z.G q2) => have q30 := (fun (q22 : Tropic.Cmp q4 q20 q2 (Key.time j)) => have q26 := (Tropic.Step.cmp_link _ _ _ _ q22 (Tropic.Step.cmp_z q4 (Scale.v z.G) q2 q7 q1) :);
                         have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q4 q11 7 q7 31 rfl rfl) (And.right h) q26 (Tropic.Mag.rootMark q4 (Scale.v z.G)) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) _ _ q21 q22 (Tropic.Step.cmp_z q4 (Scale.v z.G) q2 q7 q1) (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro q4 q11 7 q7 31 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) q1 q25 _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) (@Tropic.checked q4 q11 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :);
                         have q80 := (fun (q19 : Tropic.Cmp q4 q20 q2 q5) => have q46 := (Tropic.Step.cmp_link _ _ _ _ q19 (Tropic.Step.cmp_z q4 (Scale.v z.G) q2 q7 q1) :); have q49 := (fun (q45 : Tropic.Promo q4 true q5 (Key.time j)) =>
                         have q47 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45) q46 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) q30 q47 _
                         (@Tropic.Mag.plus q4 q11 q20 _ (@Tropic.Mag.weak q4 q11 q20 q20 q2 _ (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) q5 _ (Tropic.spot_intro q4 q11 3 q5 31 rfl rfl) q19 (Tropic.Step.cmp_z q4 (Scale.v z.G) q2 q7 q1)
                         (@Tropic.Mag.rootMark q4 q20)) _ (@Tropic.Mag.weak q4 q11 q20 q20 q5 _ (Tropic.spot_intro q4 q11 3 q5 31 rfl rfl) _ _ q21 (Tropic.Step.promo_cmp _ _ _ _ q45) q46 (@Tropic.Mag.rootMark q4 q20)))
                         (@Tropic.checked q4 q11 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))
                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q49) 2 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 2)) q44 _ q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _
                         (Tropic.Lin.ofZero _ _ true q5 _ q43) _ q51 :); have q63 := (fun (q60 : Tropic.Good q4 true true q5) => have q61 := (Tropic.Step.sign_zero _ q5 (@Tropic.Op.maxX q4 q2 _) q60 :); (Tropic.Step.cmp_link _ _ _ _ q19
                         (Tropic.Step.cmp_z q4 (Scale.v z.G) q2 q7 q1) q61 :) :); have q65 := (fun (q40 : ¬Tropic.Cmp q4 q20 q5 q8) => have q54 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q11 8 q8 31 rfl rfl) q40 :);
                         have q55 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) q54 2 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 5)) q53 _
                         (Tropic.Lin.plus _ _ _ _ _ q55 _ q58) :); (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.spot_intro q4 q11 3 q5 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot
                         (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) 2)))
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 31 10))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q59) 0 (@Tropic.checked q4 q11 _ 31 rfl rfl) q63 :) :); have q66 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q65) q46 :);
                         have q67 := (Tropic.Step.of_zero _ q10 true (Tropic.Op.maxComp q4 (Key.time j) q9 q66) :); have q68 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q11 12 q10 31 rfl rfl) q67 :); have q73 := (fun
                         (q70 : Tropic.Good q4 true true q8) => have q71 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxX q4 (Key.time j) q9) q70 :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q65) q46 q71 :) :); have q75 := (fun
                         (q31 : ¬Tropic.Promo q4 false q8 (Key.time j)) => have q39 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q31) 2 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ q39
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q68 :); (Tropic.Lin.finish q4 q11 true q8 true (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro q4 q11 8 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus
                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q69) 0 (@Tropic.checked q4 q11 _ 31 rfl rfl) q73 :) :);
                         have q76 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q75) :); have q77 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q4 q11 8 q8 31 rfl rfl) _ _ q21 q76 q66 (Tropic.Mag.rootMark q4 q20) :);
                         have q78 := (Tropic.Mag.plus _ _ _ _ q77 _ (@Tropic.Mag.plus q4 q11 q20 _ (@Tropic.Mag.weak q4 q11 q20 q20 q2 _ (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) q5 _ (Tropic.spot_intro q4 q11 3 q5 31 rfl rfl) q19
                         (Tropic.Step.cmp_z q4 (Scale.v z.G) q2 q7 q1) (Tropic.Mag.rootMark q4 q20)) _ (@Tropic.Mag.weak q4 q11 q20 q20 q5 _ (Tropic.spot_intro q4 q11 3 q5 31 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 8 q8 31 rfl rfl)
                         (byContradiction q65) q46 (Tropic.Mag.rootMark q4 q20))) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) q30 (Tropic.Step.cmp_link _ q20 _ _ q76 q66) _ q78
                         (@Tropic.checked q4 q11 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 3 q5 31 rfl rfl) q80 :); have q118 := (fun
                         (q82 : Tropic.Cmp q4 q20 q2 q6) => have q88 := (Tropic.Step.cmp_link _ _ _ _ q82 (Tropic.Step.cmp_z q4 (Scale.v z.G) q2 q7 q1) :); have q91 := (fun (q87 : Tropic.Promo q4 true q6 (Key.time j)) =>
                         have q89 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.promo_cmp _ _ _ _ q87) q88 :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) q30 q89 _
                         (@Tropic.Mag.plus q4 q11 q20 _ (@Tropic.Mag.weak q4 q11 q20 q20 q2 _ (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 5 q6 31 rfl rfl) q82 (Tropic.Step.cmp_z q4 (Scale.v z.G) q2 q7 q1)
                         (Tropic.Mag.rootMark q4 q20)) _ (@Tropic.Mag.weak q4 q11 q20 q20 q6 _ (Tropic.spot_intro q4 q11 5 q6 31 rfl rfl) _ _ q21 (Tropic.Step.promo_cmp _ _ _ _ q87) q88 (Tropic.Mag.rootMark q4 q20)))
                         (@Tropic.checked q4 q11 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :) :); have q92 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))
                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q91) 2 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 2)) q86 _ q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ _
                         (@Tropic.Lin.ofZero q4 q11 _ q6 _ q43) _ q93 :); have q103 := (fun (q100 : Tropic.Good q4 true true q6) => have q101 := (Tropic.Step.sign_zero _ q6 (@Tropic.Op.maxY q4 q2 _) q100 :);
                         (Tropic.Step.cmp_link _ _ _ _ q82 (Tropic.Step.cmp_z q4 (Scale.v z.G) q2 q7 q1) q101 :) :); have q105 := (fun (q85 : ¬Tropic.Cmp q4 q20 q6 q8) => have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                         (Tropic.spot_intro q4 q11 8 q8 31 rfl rfl) q85 :); have q97 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) q96 2 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                         (Nat.pow 31 3)) q95 _ (Tropic.Lin.plus _ _ _ _ _ q97 _ q98) :); (Tropic.Lin.finish q4 q11 true q6 true (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q4 q11 5 q6 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10))
                         (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 31 6))) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 31 10))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q94 _ q99) 0 (@Tropic.checked q4 q11 _ 31 rfl rfl) q103 :) :); have q106 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q105) q88 :);
                         have q107 := (Tropic.Step.of_zero _ q10 true (Tropic.Op.maxComp q4 (Key.time j) q9 q106) :); have q108 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q11 12 q10 31 rfl rfl) q107 :); have q113 := (fun
                         (q110 : Tropic.Good q4 true true q8) => have q111 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxX q4 (Key.time j) q9) q110 :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q105) q88 q111 :) :); have q115 := (fun
                         (q83 : ¬Tropic.Promo q4 false q8 (Key.time j)) => have q84 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q83) 2 :); have q109 := (Tropic.Lin.plus _ _ _ _ _ q84
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q108 :); (Tropic.Lin.finish q4 q11 true q8 true (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro q4 q11 8 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus
                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q109) 0 (@Tropic.checked q4 q11 _ 31 rfl rfl) q113 :) :);
                         have q116 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q115) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) q30
                         (Tropic.Step.cmp_link _ q20 _ _ q116 q106) _ (@Tropic.Mag.plus q4 q11 q20 _ (@Tropic.Mag.weak q4 q11 q20 q20 q2 _ (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 5 q6 31 rfl rfl) q82
                         (Tropic.Step.cmp_z q4 (Scale.v z.G) q2 q7 q1) (Tropic.Mag.rootMark q4 q20)) _ (@Tropic.Mag.plus q4 q11 q20 _ (@Tropic.Mag.weak q4 q11 q20 q20 q6 _ (Tropic.spot_intro q4 q11 5 q6 31 rfl rfl) q8 _
                         (Tropic.spot_intro q4 q11 8 q8 31 rfl rfl) (byContradiction q105) q88 (Tropic.Mag.rootMark q4 q20)) _ (@Tropic.Mag.weak q4 q11 q20 q20 q8 _ (Tropic.spot_intro q4 q11 8 q8 31 rfl rfl) _ _ q21 q116 q106
                         (Tropic.Mag.rootMark q4 q20)))) (@Tropic.checked q4 q11 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :); have q119 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q11 5 q6 31 rfl rfl) q118 :);
                         have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 3)) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q119 :);
                         (Tropic.Lin.finish q4 q11 false q2 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q4 q11 1 q2 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5))
                            (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q120) 1 q121 (Tropic.Step.cmp_z q4 (Scale.v z.G) q2 q7 q1) :)
                       exact byContradiction q123))

def root (g : Guard (abc z)) : HFinset (keys (abc z)) := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Claim (letters (delta% ρ.2)))) (fun ρ => Finset (Alphabet.Key (letters (delta% (delta% ρ.1).2)))) (fun ρ => roots
  (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Claim (letters (delta% ρ.2)))) (HFinset (claims (abc z))) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
  (delta% z.2)) g) (HFinset (keys (abc z))) (by
                                                             (set_option backward.isDefEq.respectTransparency false in
                                                              have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _
                                                                (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                Alphabet.Claim ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims (abc z)) _ (fun i => Alphabet.Claim (letters
                                                                (q2 i))) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q8 :); have q20 := (fun (q10 : Reidx q1)
                                                                (q11 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q10.run i))))) (q12 : Rep q10.stage g q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _
                                                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q10))) :);
                                                                have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _
                                                                (keys (abc z)) _ (fun i => Alphabet.Key (letters (q2 (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                Finset ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
                                                                (Rep.reidx q3 q10) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) (HFinset (claims (abc z))) _ g _ q11 q17 q12 :);
                                                                have q19 := (@Transfer.Prog.fits q10.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Claim (letters ρ.2))) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ =>
                                                                roots ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) (HFinset (claims (abc z))) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                Frame) (fixed Frame) Transfer.Prog.empty z.f) g) (HFinset (keys (abc z))) (fun i => ⟨⟨PUnit.unit, q2 (q10.run i)⟩, q11 i⟩) q18 q16 :); (Transfer.doneBase q10.stage _ q19 :) :);
                                                                (Transfer.discharge _ _ (HFinset (claims (abc z))) _ _ q9 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q22 :)
                                                              exact Transfer.doneClose _ _ q24))

theorem fits_root {g} (h : (stock z).Ok g) : (stock z).Fits (root g) := by
  rw [show root g = splice g (opack fun c => (Claim.expr c).support) from by (suffices q0 : ∀ (capture : Frame), ∀ {x5 : Finset (Alphabet.Claim (letters capture))}, @Eq (Finset (Alphabet.Key (letters capture))) (roots x5) (@Finset.biUnion
                                                                                (Alphabet.Claim (letters capture)) (Alphabet.Key (letters capture)) _ x5 (fun (c : Alphabet.Claim (letters capture)) => @DFinsupp.support (Alphabet.Key
                                                                                (letters capture)) (fun k => (letters capture).Coef k.tag c.target) _ (fun (i : Alphabet.Key (letters capture)) => @NegZeroClass.toZero
                                                                                ((letters capture).Coef i.tag c.target) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef i.tag c.target) (@SubtractionMonoid.toSubNegZeroMonoid
                                                                                ((letters capture).Coef i.tag c.target) (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef i.tag c.target)
                                                                                (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef i.tag c.target) ((letters capture).group i.tag c.target)))))) (fun (i : Alphabet.Key
                                                                                (letters capture)) => fun (x : (letters capture).Coef i.tag c.target) => @instDecidableNot (@Eq ((letters capture).Coef i.tag c.target) x (@OfNat.ofNat
                                                                                ((letters capture).Coef i.tag c.target) (nat_lit 0) (@Zero.toOfNat0 ((letters capture).Coef i.tag c.target) (@NegZeroClass.toZero
                                                                                ((letters capture).Coef i.tag c.target) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef i.tag c.target) (@SubtractionMonoid.toSubNegZeroMonoid
                                                                                ((letters capture).Coef i.tag c.target) (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef i.tag c.target)
                                                                                (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef i.tag c.target) ((letters capture).group i.tag c.target))))))))) (@propDecidable (@Eq
                                                                                ((letters capture).Coef i.tag c.target) x (@OfNat.ofNat ((letters capture).Coef i.tag c.target) (nat_lit 0) (@Zero.toOfNat0
                                                                                ((letters capture).Coef i.tag c.target) (@NegZeroClass.toZero ((letters capture).Coef i.tag c.target) (@SubNegZeroMonoid.toNegZeroClass
                                                                                ((letters capture).Coef i.tag c.target) (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef i.tag c.target)
                                                                                (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef i.tag c.target) (@AddCommGroup.toDivisionAddCommMonoid
                                                                                ((letters capture).Coef i.tag c.target) ((letters capture).group i.tag c.target))))))))))) c.expr)) from (by
                                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                                 let q6 := fixed Alphabet
                                                                                 let q9 := claims (abc z)
                                                                                 let q15 := HFinset q9
                                                                                 let q32 := HFinset (keys (abc z))
                                                                                 have q39 := fun (q16 : ShelfModel.Stage) => have q37 := (fun (q17 : ShelfModel.Sample → Frame) (q18 : Rep q16 z.f q17) =>
                                                                                   have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q17 (@Transfer.Prog.models_empty q16) q18 :);
                                                                                   have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _
                                                                                   (fun i => letters (q17 i)) (@Transfer.Prog.models_empty q16) q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q21 :);
                                                                                   have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Claim (letters (q17 i)))
                                                                                   (@Transfer.Prog.models_empty q16) q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q23 :); have q36 := (fun (q25 : Reidx q16)
                                                                                   (q26 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q17 (q25.run i))))) (q27 : Rep q25.stage g q26) => have q28 := (Transfer.Prog.models_push _
                                                                                   (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q17 (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6
                                                                                   (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx q16 _ _ z.f q17 q18 q25))) :);
                                                                                   have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                                                                   (GermKit.U.standard (Type 1)) _ (keys (abc z)) _ (fun i => Alphabet.Key (letters (q17 (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) q29 :);
                                                                                   have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                                                   (fun i => q17 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q18 q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Finset
                                                                                   (Alphabet.Claim (letters ρ.2))) q15 _ g _ q26 q33 q27 :); have q35 := (@Transfer.Prog.fits q25.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Claim
                                                                                   (letters ρ.2))) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => roots ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset
                                                                                   (Alphabet.Claim (letters ρ.2))) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) g) q32 (fun i => ⟨⟨PUnit.unit, q17
                                                                                   (q25.run i)⟩, q26 i⟩) q34 q31 :); (Transfer.doneBase q25.stage _ q35 :) :); (Transfer.discharge _ _ q15 _ _ q24 q36 :) :);
                                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 2) Frame) q37 :)
                                                                                 let q43 := opack fun (c : Obj.El q9) => Expr.support (Claim.expr c)
                                                                                 have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _
                                                                                   (fun ρ => Frame) (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :);
                                                                                   have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
                                                                                   have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                                                                   (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Claim (letters (q2 i))) (@Transfer.Prog.models_empty q1) q8 :);
                                                                                   have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q10 :); have q68 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Finset
                                                                                   (Alphabet.Claim (letters (q2 (q12.run i))))) (q14 : Rep q12.stage g q13) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                                                   (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Finset
                                                                                   (Alphabet.Claim (letters ρ.2))) q15 _ g _ q13 q40 q14 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q41 :);
                                                                                   have q44 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Claim (letters (q2 (q12.run i))))
                                                                                   (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _
                                                                                   (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ q40))) :); have q45 := (Transfer.Prog.models_push _
                                                                                   (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _ (fun i => Alphabet.Key (letters (q2 (q12.run i)))) q44
                                                                                   (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q12.stage)
                                                                                   (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ q40))) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                   Finset ρ.1.2) q15 _ g _ q13 q45 q14 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _ (fun i =>
                                                                                   Alphabet.Key (letters (q2 (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                                   (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ q40))) :);
                                                                                   have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q47 :); have q60 := (fun (q49 : Obj.El q9) (q50 : Reidx q12.stage)
                                                                                   (q51 : (i : ShelfModel.Sample) → Alphabet.Claim (letters (q2 (q12.run (q50.run i))))) (q52 : Rep q50.stage q49 q51) => have q53 := (@Expr.support._proof_1
                                                                                   (abc z) (Claim.target q49) (Claim.expr q49) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q12.run
                                                                                   (q50.run i)))) (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _
                                                                                   (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q12) q50))) :);
                                                                                   have q55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) q9 _ q49 _ q51 q54 q52 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                   (@Claim.target._proof_1 (abc z) q49) _ q55 :); have q57 := (@Transfer.Prog.models_push q50.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets
                                                                                   (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q6 Transfer.Prog.empty (abc z)) (Claim.target q49) (fun i => ⟨PUnit.unit, letters (q2 (q12.run
                                                                                   (q50.run i)))⟩) (fun i => (q51 i).target) q54 q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.expr._proof_1 (abc z) q49) _ q55 :);
                                                                                   have q59 := (@Transfer.Prog.models_push q50.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs
                                                                                   (Claim.target q49)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                   Alphabet) q6 Transfer.Prog.empty (abc z)) (Claim.target q49)) (Claim.expr q49) (fun i => ⟨⟨PUnit.unit, letters (q2 (q12.run (q50.run i)))⟩, (q51 i).target⟩)
                                                                                   (fun i => (q51 i).expr) q57 q58 :); (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q59 :) :); have q61 := (opack_rep q9 q32 (fun c => Expr.support
                                                                                   (Claim.expr c)) _ _ (fun (i : ShelfModel.Sample) => fun (c : Alphabet.Claim (letters (q2 (q12.run i)))) => @DFinsupp.support (Alphabet.Key (letters (q2
                                                                                   (q12.run i)))) (fun k => (letters (q2 (q12.run i))).Coef k.tag c.target) _ _ (fun (x34 : Alphabet.Key (letters (q2 (q12.run i)))) => fun (x : (letters (q2
                                                                                   (q12.run i))).Coef x34.tag c.target) => @instDecidableNot (x = 0) (propDecidable (x = 0))) c.expr) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6
                                                                                   (abc._proof_1 z) _ q40))) q48 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Finset ρ.1.2) (Arr q9 q32) _ q43 _ (fun
                                                                                   (i : ShelfModel.Sample) => fun (c : Alphabet.Claim (letters (q2 (q12.run i)))) => @DFinsupp.support (Alphabet.Key (letters (q2 (q12.run i)))) (fun k =>
                                                                                   (letters (q2 (q12.run i))).Coef k.tag c.target) _ _ (fun (x34 : Alphabet.Key (letters (q2 (q12.run i)))) => fun (x : (letters (q2
                                                                                   (q12.run i))).Coef x34.tag c.target) => @instDecidableNot (x = 0) (propDecidable (x = 0))) c.expr) q46 q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                   (@splice._proof_1 q9 (keys (abc z)) g q43) _ q62 :); have q64 := (Transfer.tr_eq _ _ (root g) (splice g q43) _ _ q42 q63 :); have q66 := (fun
                                                                                   (q65 : ShelfModel.Sample) => @q0 (q2 (q12.run q65)) (q13 q65) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q64 q66) :) :);
                                                                                   (Transfer.discharge _ _ q15 _ _ q11 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q69 :)
                                                                                 exact Transfer.doneClose _ _ q71); clear g h; intro capture g); ext; simp [roots]]
  refine (stock z).fits_splice _ _ h.1 fun c m => ?_
  rw [show (opack fun c => (Claim.expr c).support) c = (Claim.expr c).support
      from by (suffices q0 : ∀ (capture : Frame), ∀ (x7 : Alphabet.Claim (letters capture)), @Eq (Finset (Alphabet.Key (letters capture))) ((fun (c : Alphabet.Claim (letters capture)) => @DFinsupp.support (Alphabet.Key (letters capture))
                 (fun (k : Alphabet.Key (letters capture)) => (letters capture).Coef (@Alphabet.Key.tag (letters capture) k) (@Alphabet.Claim.target (letters capture) c)) (fun (a b : Alphabet.Key (letters capture)) => propDecidable (@Eq
                 (Alphabet.Key (letters capture)) a b)) (fun (i : Alphabet.Key (letters capture)) => @NegZeroClass.toZero ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c))
                 (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef
                 (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target
                 (letters capture) c)) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) ((letters capture).group (@Alphabet.Key.tag
                 (letters capture) i) (@Alphabet.Claim.target (letters capture) c))))))) (fun (i : Alphabet.Key (letters capture)) (x : (letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target
                 (letters capture) c)) => @instDecidableNot (@Eq ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) x (@OfNat.ofNat ((letters capture).Coef (@Alphabet.Key.tag
                 (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) (nat_lit 0) (@Zero.toOfNat0 ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c))
                 (@NegZeroClass.toZero ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef (@Alphabet.Key.tag
                 (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c))
                 (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef
                 (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) ((letters capture).group (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)))))))))) (propDecidable
                 (@Eq ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) x (@OfNat.ofNat ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target
                 (letters capture) c)) (nat_lit 0) (@Zero.toOfNat0 ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) (@NegZeroClass.toZero ((letters capture).Coef
                 (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target
                 (letters capture) c)) (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) (@SubtractionCommMonoid.toSubtractionMonoid
                 ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef (@Alphabet.Key.tag (letters capture) i)
                 (@Alphabet.Claim.target (letters capture) c)) ((letters capture).group (@Alphabet.Key.tag (letters capture) i) (@Alphabet.Claim.target (letters capture) c)))))))))))) (@Alphabet.Claim.expr (letters capture) c)) x7)
                 (@DFinsupp.support (Alphabet.Key (letters capture)) (fun k => (letters capture).Coef k.tag x7.target) _ (fun (i : Alphabet.Key (letters capture)) => @NegZeroClass.toZero ((letters capture).Coef i.tag x7.target)
                 (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef i.tag x7.target) (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef i.tag x7.target) (@SubtractionCommMonoid.toSubtractionMonoid
                 ((letters capture).Coef i.tag x7.target) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef i.tag x7.target) ((letters capture).group i.tag x7.target)))))) (fun (i : Alphabet.Key (letters capture)) => fun
                 (x : (letters capture).Coef i.tag x7.target) => @instDecidableNot (@Eq ((letters capture).Coef i.tag x7.target) x (@OfNat.ofNat ((letters capture).Coef i.tag x7.target) (nat_lit 0) (@Zero.toOfNat0
                 ((letters capture).Coef i.tag x7.target) (@NegZeroClass.toZero ((letters capture).Coef i.tag x7.target) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef i.tag x7.target) (@SubtractionMonoid.toSubNegZeroMonoid
                 ((letters capture).Coef i.tag x7.target) (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef i.tag x7.target) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef i.tag x7.target)
                 ((letters capture).group i.tag x7.target))))))))) (@propDecidable (@Eq ((letters capture).Coef i.tag x7.target) x (@OfNat.ofNat ((letters capture).Coef i.tag x7.target) (nat_lit 0) (@Zero.toOfNat0
                 ((letters capture).Coef i.tag x7.target) (@NegZeroClass.toZero ((letters capture).Coef i.tag x7.target) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef i.tag x7.target) (@SubtractionMonoid.toSubNegZeroMonoid
                 ((letters capture).Coef i.tag x7.target) (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef i.tag x7.target) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef i.tag x7.target)
                 ((letters capture).group i.tag x7.target))))))))))) x7.expr) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let q11 := claims (abc z)
                  let q12 := HFinset (keys (abc z))
                  let q13 := opack fun (c : Obj.El q11) => Expr.support (Claim.expr c)
                  have q36 := @Expr.support._proof_1 (abc z) (Claim.target c) (Claim.expr c)
                  have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters
                    (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q6 :); have q46 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Alphabet.Claim (letters
                    (q2 (q8.run i)))) (q10 : Rep q8.stage c q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage)
                    (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q8))) :);
                    have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q11 _ (fun i => Alphabet.Claim (letters (q2
                    (q8.run i)))) (@Transfer.Prog.models_empty q8.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q12 _ (fun i => Finset (Alphabet.Key (letters (q2 (q8.run i))))) q16
                    (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q14))) :); have q31 := (fun (q18 : Obj.El q11)
                    (q19 : Reidx q8.stage) (q20 : (i : ShelfModel.Sample) → Alphabet.Claim (letters (q2 (q8.run (q19.run i))))) (q21 : Rep q19.stage q18 q20) => have q22 := (@Expr.support._proof_1 (abc z) (Claim.target q18)
                    (Claim.expr q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q8.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q8) q19) :);
                    have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q8.run (q19.run i))))
                    (@Transfer.Prog.models_empty q19.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) q11 _ q18 _ q20 q25 q21 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.target._proof_1
                    (abc z) q18) _ q26 :); have q28 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                    (fixed Alphabet) Transfer.Prog.empty (abc z)) (Claim.target q18) (fun i => ⟨PUnit.unit, letters (q2 (q8.run (q19.run i)))⟩) (fun i => (q20 i).target) q25 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@Claim.expr._proof_1 (abc z) q18) _ q26 :); have q30 := (@Transfer.Prog.models_push q19.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs (Claim.target q18))
                    (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (Claim.target q18))
                    (Claim.expr q18) (fun i => ⟨⟨PUnit.unit, letters (q2 (q8.run (q19.run i)))⟩, (q20 i).target⟩) (fun i => (q20 i).expr) q28 q29 :); (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q30 :) :); have q32 := (opack_rep q11 q12
                    (fun c => Expr.support (Claim.expr c)) _ _ (fun (i : ShelfModel.Sample) => fun (x26 : Alphabet.Claim (letters (q2 (q8.run i)))) => @DFinsupp.support (Alphabet.Key (letters (q2 (q8.run i)))) (fun k => (letters (q2
                    (q8.run i))).Coef k.tag x26.target) _ _ (fun (x27 : Alphabet.Key (letters (q2 (q8.run i)))) => fun (x : (letters (q2 (q8.run i))).Coef x27.tag x26.target) => @instDecidableNot (x = 0) (propDecidable
                    (x = 0))) x26.expr) q15 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q14))) q31 :);
                    have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q11 q12) _ q13 _ (fun (i : ShelfModel.Sample) => fun (x26 : Alphabet.Claim (letters (q2 (q8.run i)))) => @DFinsupp.support (Alphabet.Key (letters (q2
                    (q8.run i)))) (fun k => (letters (q2 (q8.run i))).Coef k.tag x26.target) _ _ (fun (x27 : Alphabet.Key (letters (q2 (q8.run i)))) => fun (x : (letters (q2 (q8.run i))).Coef x27.tag x26.target) => @instDecidableNot (x = 0)
                    (propDecidable (x = 0))) x26.expr) q17 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q11 _ c _ q9 q33 q10 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q11 q12 q13 c) _ q34 :);
                    have q37 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) q11 _ c _ q9 q14 q10 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.target._proof_1 (abc z) c) _ q37 :);
                    have q39 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z))
                    (Claim.target c) (fun i => ⟨PUnit.unit, letters (q2 (q8.run i))⟩) (fun i => (q9 i).target) q14 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.expr._proof_1 (abc z) c) _ q37 :);
                    have q41 := (@Transfer.Prog.models_push q8.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs (Claim.target c)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                    ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (Claim.target c)) (Claim.expr c) (fun i => ⟨⟨PUnit.unit, letters (q2
                    (q8.run i))⟩, (q9 i).target⟩) (fun i => (q9 i).expr) q39 q40 :); have q42 := (Transfer.tr_eq _ _ (ieval q13 c) (Expr.support (Claim.expr c)) _ _ q35 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q41) :); have q44 := (fun
                    (q43 : ShelfModel.Sample) => q0 (q2 (q8.run q43)) (q9 q43) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q42 q44) :) :); (Transfer.discharge _ _ q11 _ _ q7 q46 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q47 :)
                  exact Transfer.doneClose _ _ q49); clear c m; intro capture c); rfl]
  exact (h.2 c m).2.2.1

def firings (x : Bed z) : Obj.{1} := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Assign (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab
  (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) x)

/-- Internal assignment. -/
abbrev Firing (x : Bed z) : Type 1 := firings x

namespace Firing
variable {x y : Bed z} (p : Firing x) (v : Mode z)

def send (j : Key (abc z)) : Link x (fuel v j) := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Assign (delta% ρ.2)) × Alphabet.Key (letters
  (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2).A →+ (delta% ρ.2).tag.r.Band) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
  (Catalog.tokens (delta% ρ.2).C))) × Assign (delta% ρ.2)) (fun ρ => Alphabet.Key (letters (delta% (delta% (delta% ρ.1).1).2))) (keys (abc z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens
  (delta% ρ.2).C))) (fun ρ => Assign (delta% ρ.2)) (firings x) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty (delta% z.2)) x) p) j) (links x (fuel v j)) (by
                                                      (set_option backward.isDefEq.respectTransparency false in
                                                       let q20 := keys (abc z)
                                                       have q51 := fun (q30 : ShelfModel.Stage) => have q49 := (fun (q31 : ShelfModel.Sample → Frame) (q32 : Rep q30 z.f q31) => have q47 := (fun (q33 : Reidx q30)
                                                         (q34 : (i : ShelfModel.Sample) → Option (q31 (q33.run i)).K.V) (q35 : Rep q33.stage v q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _
                                                         (fun i => letters (q31 (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _
                                                         (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx q30 _ _ z.f q31 q32 q33))) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                         Alphabet.Key ρ.2) _ _ q36 :); have q46 := (fun (q38 : Reidx q33.stage) (q39 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q31 (q33.run (q38.run i)))))
                                                         (q40 : Rep q38.stage j q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q31 (q33.run (q38.run i)))
                                                         (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q32 q33) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q34
                                                         (q38.run i)) q41 (@Rep.reidx _ _ _ v q34 q35 q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) q20 _ j _ q39 q42 q40 :);
                                                         have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q41 :); have q45 := (@Transfer.Prog.fits q38.stage
                                                         ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Alphabet.Key (letters ρ.1.2)) (fun ρ => Material ρ.1.1.2) (fun ρ => temper ρ.1.2 ρ.2) (Transfer.Prog.push
                                                         ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key (letters ρ.1.2)) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
                                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) j) (beds z) (fun i => ⟨⟨⟨PUnit.unit, q31 (q33.run (q38.run i))⟩, q34
                                                         (q38.run i)⟩, q39 i⟩) q43 q44 :); (Transfer.doneBase q38.stage _ q45 :) :); (Transfer.discharge _ _ q20 _ _ q37 q46 :) :); (Transfer.discharge _ _ (modes z) _ _
                                                         (@Transfer.Prog.rep_readType q30 _ _ _ _ (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ z.f _ q31 (@Transfer.Prog.models_empty q30) q32)) q47 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 2) Frame) q49 :)
                                                       have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q62 := (fun (q4 : Reidx q1)
                                                         (q5 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                         (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                         (Catalog.tokens ρ.2.C))) (beds z) _ x _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q8 :); have q61 := (fun (q10 : Reidx q4.stage)
                                                         (q11 : (i : ShelfModel.Sample) → Assign (q5 (q10.run i))) (q12 : Rep q10.stage p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
                                                         (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q13 :);
                                                         have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :);
                                                         have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q15 :); have q60 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2
                                                         (q4.run (q10.run (q17.run i)))))) (q19 : Rep q17.stage j q18) => have q58 := (fun (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q10.run (q17.run
                                                         (q21.run i))))).K.V) (q23 : Rep q21.stage v q22) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q21 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q24 :); have q26 := (Rep.reidx (@Rep.reidx _ _ _ x _
                                                         (@Rep.reidx _ _ _ x q5 q6 q10) q17) q21 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q5 (q10.run (q17.run
                                                         (q21.run i)))) q25 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _ (fun i => q11 (q17.run (q21.run i))) q27 (Rep.reidx
                                                         (Rep.reidx q12 q17) q21) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.1.2)) q20 _ j _ (fun i => q18 (q21.run i)) q28
                                                         (@Rep.reidx _ q20 _ j q18 q19 q21) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q22 q25 q23 :); have q53 := (Transfer.Prog.models_push _
                                                         (fun ρ => Alphabet.Key (letters ρ.1.2)) q20 _ j _ (fun i => q18 (q21.run i)) q52 (Rep.reidx q19 q21) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _
                                                         (Transfer.doneClose _ _ q51) _ q53 :); have q55 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab
                                                         (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z)
                                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) (fuel v j) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run (q21.run i))))⟩, q5 (q10.run
                                                         (q17.run (q21.run i)))⟩) (fun i => temper (q22 i) (q18 (q21.run i))) q27 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q55 :);
                                                         have q57 := (@Transfer.Prog.fits q21.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Alphabet.Key (letters ρ.1.1.2))
                                                         (fun ρ => ρ.1.1.2.A →+ ρ.2.tag.r.Band) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2)
                                                         (fun ρ => Alphabet.Key (letters ρ.1.1.2)) q20 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings x)
                                                         (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                         (fixed Frame) Transfer.Prog.empty z.f) x) p) j) (links x (fuel v j)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run (q21.run i))))⟩, q5 (q10.run (q17.run (q21.run i)))⟩, q11
                                                         (q17.run (q21.run i))⟩, q18 (q21.run i)⟩) q29 q56 :); (Transfer.doneBase q21.stage _ q57 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q10) q17))) q58 :) :);
                                                         (Transfer.discharge _ _ q20 _ _ q16 q60 :) :); (Transfer.discharge _ _ (firings x) _ _ q9 q61 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q62 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q64 :)
                                                       exact Transfer.doneClose _ _ q66))

def panel (g : Guard (abc z)) : Song x v := Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Assign (delta% ρ.2)) × Option
  (delta% (delta% (delta% ρ.1).1).2).K.V) × Finset (Alphabet.Claim (letters (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) (fun ρ => Test (Clock.ports (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (delta% (delta% ρ.1).2))
  (delta% (delta% (delta% (delta% ρ.1).1).1).2).A) (fun ρ => Assign.panel (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
  (Catalog.tokens (delta% ρ.2).C))) × Assign (delta% ρ.2)) × Option (delta% (delta% (delta% ρ.1).1).2).K.V) (fun ρ => Finset (Alphabet.Claim (letters (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) (HFinset (claims (abc z)))
  (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Assign (delta% ρ.2)) (fun ρ => Option (delta% (delta% (delta% ρ.1).1).2).K.V) (modes z) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Assign (delta% ρ.2)) (firings x) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C)))
  (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) x) p) v) g) (songs x v) (by
                                                (set_option backward.isDefEq.respectTransparency false in
                                                 have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q41 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab
                                                   (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                                   (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q5 q7 q6 :);
                                                   have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q8 :); have q40 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Assign (q5 (q10.run i)))
                                                   (q12 : Rep q10.stage p q11) => have q38 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q10.run (q13.run i)))).K.V) (q15 : Rep q13.stage v q14) =>
                                                   have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx
                                                   (Rep.reidx q3 q4) q10) q13) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
                                                   (abc z) _ (fun i => letters (q2 (q4.run (q10.run (q13.run i))))) (@Transfer.Prog.models_empty q13.stage) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   Alphabet.Claim ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims (abc z)) _ (fun i => Alphabet.Claim (letters (q2 (q4.run
                                                   (q10.run (q13.run i)))))) (@Transfer.Prog.models_empty q13.stage) q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q20 :); have q36 := (fun
                                                   (q22 : Reidx q13.stage) (q23 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q4.run (q10.run (q13.run (q22.run i)))))))) (q24 : Rep q22.stage g q23) =>
                                                   have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
                                                   (q10.run (q13.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q5 q6 q10) q13) q22 :);
                                                   have q28 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q5 (q10.run (q13.run (q22.run i)))) q26 q27 :);
                                                   have q29 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _ (fun i => q11 (q13.run (q22.run i))) q28 (Rep.reidx (Rep.reidx q12 q13) q22) :);
                                                   have q30 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ v _ (fun i => q14 (q22.run i)) q29 (@Rep.reidx _ _ _ v q14 q15 q22) :);
                                                   have q31 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) (HFinset (claims (abc z))) _ g _ q23 q30 q24 :); have q32 := (Transfer.Prog.models_push _
                                                   (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q14 (q22.run i)) q26 (@Rep.reidx _ _ _ v q14 q15 q22) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                   (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q5 (q10.run (q13.run (q22.run i)))) q32 q27 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Test
                                                   (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q33 :); have q35 := (@Transfer.Prog.fits q22.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                                   (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V) × Finset (Alphabet.Claim (letters ρ.1.1.1.2))) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.2) ρ.1.1.1.2.A) (fun ρ =>
                                                   Assign.panel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V) (fun ρ =>
                                                   Finset (Alphabet.Claim (letters ρ.1.1.1.2))) (HFinset (claims (abc z))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2)
                                                   (fun ρ => Option ρ.1.1.2.K.V) (modes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings x) (Transfer.Prog.push
                                                   ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) p) v) g)
                                                   (songs x v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q13.run (q22.run i))))⟩, q5 (q10.run (q13.run (q22.run i)))⟩, q11 (q13.run (q22.run i))⟩, q14 (q22.run i)⟩, q23 i⟩) q31 q34 :);
                                                   (Transfer.doneBase q22.stage _ q35 :) :); (Transfer.discharge _ _ (HFinset (claims (abc z))) _ _ q21 q36 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q10))) q38 :) :); (Transfer.discharge _ _
                                                   (firings x) _ _ q9 q40 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                   (@Transfer.Prog.models_empty q1) q3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q43 :)
                                                 exact Transfer.doneClose _ _ q45))

set_option maxHeartbeats 4000000 in
def pre (f : Link y x) : Firing y := Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Assign
  (delta% (delta% ρ.1).2)) × Slab.Hom (delta% (delta% ρ.1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Assign (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Assign.pre (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Assign (delta% (delta% ρ.1).2)) (fun ρ => Slab.Hom (delta% (delta% ρ.1).2)
  (delta% (delta% (delta% ρ.1).1).2)) (links y x) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ =>
  Assign (delta% (delta% ρ.1).2)) (firings x) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (beds z)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) x) y) p) f) (firings y)
  (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q37 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab
                                            (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                            (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q5 q7 q6 :);
                                            have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q8 :); have q36 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Assign (q5 (q10.run i)))
                                            (q12 : Rep q10.stage p q11) => have q34 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q10.run (q13.run i)))).C)))
                                            (q15 : Rep q13.stage y q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage)
                                            (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ y _ q14 q16 q15 :);
                                            have q18 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q5 (q10.run (q13.run i))) q17 (@Rep.reidx _ _ _ x _
                                            (@Rep.reidx _ _ _ x q5 q6 q10) q13) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q18 :); have q33 := (fun (q20 : Reidx q13.stage)
                                            (q21 : (i : ShelfModel.Sample) → Slab.Hom (q14 (q20.run i)) (q5 (q10.run (q13.run (q20.run i))))) (q22 : Rep q20.stage f q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx
                                            (Rep.reidx q3 q4) q10) q13) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q13.run (q20.run i)))))
                                            (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q5 q6 q10) q13) q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Slab
                                            (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q5 (q10.run (q13.run (q20.run i)))) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                            (Catalog.tokens ρ.1.2.C))) (beds z) _ y _ (fun i => q14 (q20.run i)) q26 (@Rep.reidx _ _ _ y q14 q15 q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.1.2) (firings x) _ p _
                                            (fun i => q11 (q13.run (q20.run i))) q27 (Rep.reidx (Rep.reidx q12 q13) q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links y x) _ f _ q21 q28 q22 :);
                                            have q30 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ y _ (fun i => q14 (q20.run i)) q24 (@Rep.reidx _ _ _ y q14 q15 q20) :);
                                            have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q30 :); have q32 := (@Transfer.Prog.fits q20.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                            (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Assign ρ.1.2) × Slab.Hom ρ.1.2 ρ.1.1.2) (fun ρ => Assign ρ.1.1.2) (fun ρ => Assign.pre ρ.1.2 ρ.2) (Transfer.Prog.push
                                            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Assign ρ.1.2) (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links y x)
                                            (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.1.2) (firings x)
                                            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push
                                            ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) y) p) f)
                                            (firings y) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q13.run (q20.run i))))⟩, q5 (q10.run (q13.run (q20.run i)))⟩, q14 (q20.run i)⟩, q11 (q13.run (q20.run i))⟩, q21 i⟩) q29 q31 :);
                                            (Transfer.doneBase q20.stage _ q32 :) :); (Transfer.discharge _ _ (links y x) _ _ q19 q33 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q10))) q34 :) :); (Transfer.discharge _ _
                                            (firings x) _ _ q9 q36 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                            (@Transfer.Prog.models_empty q1) q3)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q39 :)
                                          exact Transfer.doneClose _ _ q41))

theorem panel_pre (g) (f : Link y x) :
    (p.pre f).panel v g = (p.panel v g).pull f := by (suffices q0 : ∀ (capture : Frame) (v : Option capture.K.V) {y x : Slab (Catalog.Sym (Catalog.tokens capture.C))} (p : Assign x) (f : Slab.Hom y x) (g : Finset (Alphabet.Claim
                                                        (letters capture))), Assign.panel (Assign.pre p f) v g = Test.pull (Assign.panel p v g) (DFunLike.coe f) from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         let q4 := fixed Frame
                                                         let q8 := modes z
                                                         let q12 := beds z
                                                         let q35 := claims (abc z)
                                                         let q41 := HFinset q35
                                                         have q85 := fun (q42 : ShelfModel.Stage) => have q83 := (fun (q43 : ShelfModel.Sample → Frame) (q44 : Rep q42 z.f q43) => have q81 := (fun (q45 : Reidx q42)
                                                           (q46 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q43 (q45.run i)).C))) (q47 : Rep q45.stage y q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Frame) q4 _ z.f _ (fun i => q43 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q44 q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                           (Catalog.tokens ρ.2.C))) q12 _ y _ q46 q48 q47 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q49 :); have q80 := (fun (q51 : Reidx q45.stage)
                                                           (q52 : (i : ShelfModel.Sample) → Assign (q46 (q51.run i))) (q53 : Rep q51.stage (pre p f) q52) => have q78 := (fun (q54 : Reidx q51.stage) (q55 : (i : ShelfModel.Sample) → Option
                                                           (q43 (q45.run (q51.run (q54.run i)))).K.V) (q56 : Rep q54.stage v q55) => have q57 := (Rep.reidx (Rep.reidx (Rep.reidx q44 q45) q51) q54 :); have q58 := (Transfer.Prog.models_push _
                                                           (fun ρ => Frame) q4 _ z.f _ (fun i => q43 (q45.run (q51.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (abc._proof_1 z) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q43 (q45.run (q51.run (q54.run i)))))
                                                           (@Transfer.Prog.models_empty q54.stage) q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _
                                                           (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q35 _ (fun i => Alphabet.Claim (letters (q43 (q45.run (q51.run (q54.run i)))))) (@Transfer.Prog.models_empty q54.stage) q61 :);
                                                           have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q62 :); have q77 := (fun (q64 : Reidx q54.stage) (q65 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters
                                                           (q43 (q45.run (q51.run (q54.run (q64.run i)))))))) (q66 : Rep q64.stage g q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q43 (q45.run
                                                           (q51.run (q54.run (q64.run i))))) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx q57 q64) :); have q68 := (Rep.reidx (@Rep.reidx _ q12 _ y _
                                                           (@Rep.reidx _ q12 _ y q46 q47 q51) q54) q64 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 _ y _ (fun i => q46 (q51.run
                                                           (q54.run (q64.run i)))) q67 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings y) _ (pre p f) _ (fun i => q52 (q54.run (q64.run i))) q69 (Rep.reidx
                                                           (Rep.reidx q53 q54) q64) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) q8 _ v _ (fun i => q55 (q64.run i)) q70 (@Rep.reidx _ q8 _ v q55 q56 q64) :);
                                                           have q72 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q41 _ g _ q65 q71 q66 :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Option ρ.2.K.V) q8 _ v _ (fun i => q55 (q64.run i)) q67 (@Rep.reidx _ q8 _ v q55 q56 q64) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                           (Catalog.tokens ρ.1.2.C))) q12 _ y _ (fun i => q46 (q51.run (q54.run (q64.run i)))) q73 q68 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Test
                                                           (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q74 :); have q76 := (@Transfer.Prog.fits q64.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                                           (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V) × Finset (Alphabet.Claim (letters ρ.1.1.1.2))) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.2) ρ.1.1.1.2.A) (fun ρ =>
                                                           Assign.panel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V)
                                                           (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q41 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2)
                                                           (fun ρ => Option ρ.1.1.2.K.V) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings y)
                                                           (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) y)
                                                           (pre p f)) v) g) (songs y v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q43 (q45.run (q51.run (q54.run (q64.run i))))⟩, q46 (q51.run (q54.run (q64.run i)))⟩, q52 (q54.run (q64.run i))⟩, q55
                                                           (q64.run i)⟩, q65 i⟩) q72 q75 :); (Transfer.doneBase q64.stage _ q76 :) :); (Transfer.discharge _ _ q41 _ _ q63 q77 :) :); (Transfer.discharge _ _ q8 _ _
                                                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _
                                                           (Rep.reidx q44 q45) q51))) q78 :) :); (Transfer.discharge _ _ (firings y) _ _ q50 q80 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q42 _ _ _ _
                                                           (@Transfer.Prog.models_push q42 (PUnit.{1}) _ q4 _ z.f _ q43 (@Transfer.Prog.models_empty q42) q44)) q81 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 2) Frame) q83 :)
                                                         have q129 := fun (q89 : ShelfModel.Stage) => have q127 := (fun (q90 : ShelfModel.Sample → Frame) (q91 : Rep q89 z.f q90) => have q125 := (fun (q92 : Reidx q89)
                                                           (q93 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q90 (q92.run i)).C))) (q94 : Rep q92.stage x q93) => have q95 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Frame) q4 _ z.f _ (fun i => q90 (q92.run i)) (@Transfer.Prog.models_empty q92.stage) (Rep.reidx q91 q92) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                           (Catalog.tokens ρ.2.C))) q12 _ x _ q93 q95 q94 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q96 :); have q124 := (fun (q98 : Reidx q92.stage)
                                                           (q99 : (i : ShelfModel.Sample) → Assign (q93 (q98.run i))) (q100 : Rep q98.stage p q99) => have q122 := (fun (q101 : Reidx q98.stage) (q102 : (i : ShelfModel.Sample) → Slab
                                                           (Catalog.Sym (Catalog.tokens (q90 (q92.run (q98.run (q101.run i)))).C))) (q103 : Rep q101.stage y q102) => have q104 := (Rep.reidx (Rep.reidx (Rep.reidx q91 q92) q98) q101 :);
                                                           have q105 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q90 (q92.run (q98.run (q101.run i)))) (@Transfer.Prog.models_empty q101.stage) q104 :);
                                                           have q106 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 _ y _ q102 q105 q103 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Slab
                                                           (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ (fun i => q93 (q98.run (q101.run i))) q106 (@Rep.reidx _ q12 _ x _ (@Rep.reidx _ q12 _ x q93 q94 q98) q101) :);
                                                           have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q107 :); have q121 := (fun (q109 : Reidx q101.stage) (q110 : (i : ShelfModel.Sample) → Slab.Hom (q102
                                                           (q109.run i)) (q93 (q98.run (q101.run (q109.run i))))) (q111 : Rep q109.stage f q110) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q90 (q92.run
                                                           (q98.run (q101.run (q109.run i))))) (@Transfer.Prog.models_empty q109.stage) (Rep.reidx q104 q109) :); have q113 := (Rep.reidx (@Rep.reidx _ q12 _ x _
                                                           (@Rep.reidx _ q12 _ x q93 q94 q98) q101) q109 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 _ x _ (fun i => q93 (q98.run
                                                           (q101.run (q109.run i)))) q112 q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ y _ (fun i => q102 (q109.run i)) q114
                                                           (@Rep.reidx _ q12 _ y q102 q103 q109) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.1.2) (firings x) _ p _ (fun i => q99 (q101.run (q109.run i))) q115 (Rep.reidx
                                                           (Rep.reidx q100 q101) q109) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links y x) _ f _ q110 q116 q111 :);
                                                           have q118 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 _ y _ (fun i => q102 (q109.run i)) q112 (@Rep.reidx _ q12 _ y q102 q103 q109) :);
                                                           have q119 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q118 :); have q120 := (@Transfer.Prog.fits q109.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab
                                                           (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Assign ρ.1.2) × Slab.Hom ρ.1.2 ρ.1.1.2) (fun ρ => Assign ρ.1.1.2) (fun ρ =>
                                                           Assign.pre ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym
                                                           (Catalog.tokens ρ.1.2.C))) × Assign ρ.1.2) (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links y x) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                                           (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.1.2) (firings x) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                                           (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
                                                           (Catalog.tokens ρ.2.C))) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) x) y) p) f) (firings y) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q90 (q92.run (q98.run
                                                           (q101.run (q109.run i))))⟩, q93 (q98.run (q101.run (q109.run i)))⟩, q102 (q109.run i)⟩, q99 (q101.run (q109.run i))⟩, q110 i⟩) q117 q119 :);
                                                           (Transfer.doneBase q109.stage _ q120 :) :); (Transfer.discharge _ _ (links y x) _ _ q108 q121 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q91 q92) q98))) q122 :) :); (Transfer.discharge _ _
                                                           (firings x) _ _ q97 q124 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q89 _ _ _ _ (@Transfer.Prog.models_push q89 (PUnit.{1}) _ q4 _ z.f _ q90
                                                           (@Transfer.Prog.models_empty q89) q91)) q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q89 (Type 2) Frame) q127 :)
                                                         have q187 := fun (q144 : ShelfModel.Stage) => have q185 := (fun (q145 : ShelfModel.Sample → Frame) (q146 : Rep q144 z.f q145) => have q183 := (fun (q147 : Reidx q144)
                                                           (q148 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q145 (q147.run i)).C))) (q149 : Rep q147.stage x q148) => have q150 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Frame) q4 _ z.f _ (fun i => q145 (q147.run i)) (@Transfer.Prog.models_empty q147.stage) (Rep.reidx q146 q147) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Slab
                                                           (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 _ x _ q148 q150 q149 :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q151 :); have q182 := (fun
                                                           (q153 : Reidx q147.stage) (q154 : (i : ShelfModel.Sample) → Assign (q148 (q153.run i))) (q155 : Rep q153.stage p q154) => have q180 := (fun (q156 : Reidx q153.stage)
                                                           (q157 : (i : ShelfModel.Sample) → Option (q145 (q147.run (q153.run (q156.run i)))).K.V) (q158 : Rep q156.stage v q157) => have q159 := (Rep.reidx (Rep.reidx
                                                           (Rep.reidx q146 q147) q153) q156 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q145 (q147.run (q153.run (q156.run i))))
                                                           (@Transfer.Prog.models_empty q156.stage) q159 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q145 (q147.run (q153.run (q156.run i))))) (@Transfer.Prog.models_empty q156.stage) q161 :);
                                                           have q163 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
                                                           (Type 1)) _ q35 _ (fun i => Alphabet.Claim (letters (q145 (q147.run (q153.run (q156.run i)))))) (@Transfer.Prog.models_empty q156.stage) q163 :);
                                                           have q165 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q164 :); have q179 := (fun (q166 : Reidx q156.stage) (q167 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim
                                                           (letters (q145 (q147.run (q153.run (q156.run (q166.run i)))))))) (q168 : Rep q166.stage g q167) => have q169 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i =>
                                                           q145 (q147.run (q153.run (q156.run (q166.run i))))) (@Transfer.Prog.models_empty q166.stage) (Rep.reidx q159 q166) :); have q170 := (Rep.reidx (@Rep.reidx _ q12 _ x _
                                                           (@Rep.reidx _ q12 _ x q148 q149 q153) q156) q166 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 _ x _ (fun i => q148
                                                           (q153.run (q156.run (q166.run i)))) q169 q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _ (fun i => q154 (q156.run (q166.run i))) q171
                                                           (Rep.reidx (Rep.reidx q155 q156) q166) :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) q8 _ v _ (fun i => q157 (q166.run i)) q172
                                                           (@Rep.reidx _ q8 _ v q157 q158 q166) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q41 _ g _ q167 q173 q168 :);
                                                           have q175 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q157 (q166.run i)) q169 (@Rep.reidx _ q8 _ v q157 q158 q166) :);
                                                           have q176 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ (fun i => q148 (q153.run (q156.run (q166.run i)))) q175 q170 :);
                                                           have q177 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q176 :); have q178 := (@Transfer.Prog.fits q166.stage
                                                           ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V) × Finset (Alphabet.Claim (letters ρ.1.1.1.2)))
                                                           (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.2) ρ.1.1.1.2.A) (fun ρ => Assign.panel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab
                                                           (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V) (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q41 (Transfer.Prog.push
                                                           ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Option ρ.1.1.2.K.V) q8 (Transfer.Prog.push
                                                           ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings x) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab
                                                           (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) x) p) v) g) (songs x v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q145
                                                           (q147.run (q153.run (q156.run (q166.run i))))⟩, q148 (q153.run (q156.run (q166.run i)))⟩, q154 (q156.run (q166.run i))⟩, q157 (q166.run i)⟩, q167 i⟩) q174 q177 :);
                                                           (Transfer.doneBase q166.stage _ q178 :) :); (Transfer.discharge _ _ q41 _ _ q165 q179 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q146 q147) q153))) q180 :) :); (Transfer.discharge _ _
                                                           (firings x) _ _ q152 q182 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q144 _ _ _ _ (@Transfer.Prog.models_push q144 (PUnit.{1}) _ q4 _ z.f _ q145
                                                           (@Transfer.Prog.models_empty q144) q146)) q183 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q144 (Type 2) Frame) q185 :)
                                                         have q212 := fun (q1 : ShelfModel.Stage) => have q210 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q208 := (fun (q5 : Reidx q1)
                                                           (q6 : (i : ShelfModel.Sample) → Option (q2 (q5.run i)).K.V) (q7 : Rep q5.stage v q6) => have q206 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
                                                           (Catalog.tokens (q2 (q5.run (q9.run i))).C))) (q11 : Rep q9.stage y q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i)))
                                                           (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym
                                                           (Catalog.tokens ρ.2.C))) _ _ q13 :); have q205 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q5.run (q9.run
                                                           (q15.run i)))).C))) (q17 : Rep q15.stage x q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run i))))
                                                           (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                           (Catalog.tokens ρ.2.C))) q12 _ x _ q16 q18 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q19 :); have q204 := (fun (q21 : Reidx q15.stage)
                                                           (q22 : (i : ShelfModel.Sample) → Assign (q16 (q21.run i))) (q23 : Rep q21.stage p q22) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) q21 :);
                                                           have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q24 :);
                                                           have q26 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 _ y _ (fun i => q10 (q15.run (q21.run i))) q25 (Rep.reidx
                                                           (@Rep.reidx _ q12 _ y q10 q11 q15) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ (fun i => q16 (q21.run i)) q26
                                                           (Rep.reidx q17 q21) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q27 :); have q203 := (fun (q29 : Reidx q21.stage)
                                                           (q30 : (i : ShelfModel.Sample) → Slab.Hom (q10 (q15.run (q21.run (q29.run i)))) (q16 (q21.run (q29.run i)))) (q31 : Rep q29.stage f q30) =>
                                                           have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q29.stage)
                                                           (@Rep.reidx _ q4 _ z.f _ q24 q29)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q5.run (q9.run (q15.run
                                                           (q21.run (q29.run i))))))) (@Transfer.Prog.models_empty q29.stage) q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q33 :);
                                                           have q36 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q35 _ (fun i => Alphabet.Claim (letters (q2 (q5.run (q9.run (q15.run (q21.run
                                                           (q29.run i)))))))) (@Transfer.Prog.models_empty q29.stage) q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q36 :); have q136 := (Rep.reidx
                                                           (@Rep.reidx _ q8 _ v _ (@Rep.reidx _ q8 _ v _ (@Rep.reidx _ q8 _ v q6 q7 q9) q15) q21) q29 :); have q202 := (fun (q38 : Reidx q29.stage) (q39 : (i : ShelfModel.Sample) → Finset
                                                           (Alphabet.Claim (letters (q2 (q5.run (q9.run (q15.run (q21.run (q29.run (q38.run i)))))))))) (q40 : Rep q38.stage g q39) => have q86 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q21.run (q29.run (q38.run i))))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ q4 _ z.f _
                                                           (@Rep.reidx _ q4 _ z.f _ q24 q29) q38) :); have q87 := (Rep.reidx (@Rep.reidx _ q12 _ y _ (Rep.reidx (@Rep.reidx _ q12 _ y q10 q11 q15) q21) q29) q38 :);
                                                           have q88 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 _ y _ (fun i => q10 (q15.run (q21.run (q29.run (q38.run i))))) q86 q87 :);
                                                           have q130 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 _ x _ (fun i => q16 (q21.run (q29.run (q38.run i)))) q86 (@Rep.reidx _ q12 _ x _
                                                           (@Rep.reidx _ q12 _ x _ (Rep.reidx q17 q21) q29) q38) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ y _ (fun i => q10
                                                           (q15.run (q21.run (q29.run (q38.run i))))) q130 q87 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.1.2) (firings x) _ p _ (fun i => q22 (q29.run (q38.run i))) q131
                                                           (Rep.reidx (Rep.reidx q23 q29) q38) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links y x) _ f _ (fun i => q30 (q38.run i)) q132
                                                           (@Rep.reidx _ _ _ f q30 q31 q38) :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q129) _ q133 :); have q135 := (@Transfer.Prog.models_push q38.stage
                                                           ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings y) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab
                                                           (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) y) (pre p f) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run
                                                           (q21.run (q29.run (q38.run i))))))⟩, q10 (q15.run (q21.run (q29.run (q38.run i))))⟩) (fun i => Assign.pre (q22 (q29.run (q38.run i))) (q30 (q38.run i))) q88 q134 :);
                                                           have q137 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) q8 _ v _ (fun i => q6 (q9.run (q15.run (q21.run (q29.run (q38.run i)))))) q135 (Rep.reidx q136 q38) :);
                                                           have q138 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q41 _ g _ q39 q137 q40 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (Transfer.doneClose _ _ q85) _ q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q6 (q9.run (q15.run (q21.run (q29.run
                                                           (q38.run i)))))) q86 (Rep.reidx q136 q38) :); have q141 := (Rep.reidx (@Rep.reidx _ q12 _ x _ (Rep.reidx q17 q21) q29) q38 :); have q142 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ (fun i => q16 (q21.run (q29.run (q38.run i)))) q140 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Slab
                                                           (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q12 _ y _ (fun i => q10 (q15.run (q21.run (q29.run (q38.run i))))) q142 q87 :); have q188 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Assign ρ.2) (firings x) _ p _ (fun i => q22 (q29.run (q38.run i))) q130 (Rep.reidx (Rep.reidx q23 q29) q38) :); have q189 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Option ρ.1.1.2.K.V) q8 _ v _ (fun i => q6 (q9.run (q15.run (q21.run (q29.run (q38.run i)))))) q188 (Rep.reidx q136 q38) :); have q190 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q41 _ g _ q39 q189 q40 :); have q191 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q187) _ q190 :);
                                                           have q192 := (@Transfer.Prog.models_push q38.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym
                                                           (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab
                                                           (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q12 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ =>
                                                           Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                           Frame) q4 Transfer.Prog.empty z.f) v) x) y) (panel p v g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q21.run (q29.run (q38.run i))))))⟩, q6 (q9.run (q15.run (q21.run
                                                           (q29.run (q38.run i)))))⟩, q16 (q21.run (q29.run (q38.run i)))⟩, q10 (q15.run (q21.run (q29.run (q38.run i))))⟩) (fun i => Assign.panel (q22 (q29.run (q38.run i))) (q6 (q9.run
                                                           (q15.run (q21.run (q29.run (q38.run i)))))) (q39 i)) q143 q191 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links y x) _ f _ (fun i => q30
                                                           (q38.run i)) q192 (@Rep.reidx _ _ _ f q30 q31 q38) :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _ (@Song.pull._proof_1 z y x v (panel p v g) f) _ q193 :);
                                                           have q195 := (Transfer.tr_eq _ _ (panel (pre p f) v g) (Song.pull (panel p v g) f) _ _ q139 q194 :);
                                                           have q200 : (∀ (q196 : ShelfModel.Sample), Assign.panel (Assign.pre (q22 (q29.run (q38.run q196))) (q30 (q38.run q196))) (q6 (q9.run (q15.run (q21.run (q29.run (q38.run q196))))))
                                                             (q39 q196) = Test.pull (Assign.panel (q22 (q29.run (q38.run q196))) (q6 (q9.run (q15.run (q21.run (q29.run (q38.run q196)))))) (q39 q196)) (DFunLike.coe (q30
                                                             (q38.run q196)))) := (fun (q196 : ShelfModel.Sample) => let q197 := (q21.run (q29.run (q38.run q196)) :); let q198 := (q9.run (q15.run q197) :); (@q0 (q2 (q5.run q198)) (q6 q198)
                                                           (q10 (q15.run q197)) (q16 q197) (q22 (q29.run (q38.run q196))) (q30 (q38.run q196)) (q39 q196) :) :); (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q195 q200) :) :);
                                                           (Transfer.discharge _ _ q41 _ _ q37 q202 :) :); (Transfer.discharge _ _ (links y x) _ _ q28 q203 :) :); (Transfer.discharge _ _ (firings x) _ _ q20 q204 :) :);
                                                           (Transfer.discharge _ _ q12 _ _ q14 q205 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
                                                           (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q206 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                           (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q208 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q210 :)
                                                         exact Transfer.doneClose _ _ q212); clear x y p v panel_pre g f; intro capture v y x p f g); simp

def span (v : Mode z) (c : Claim (abc z)) := bar v + gap v c.offset

theorem good_panel (hx : x.Ready) {g} (hg : (stock z).Ok g) :
    (p.panel v g).Good := by
  have h : ∀ c ∈ g, Safe (Claim.sensor c) := fun c m => (hg.2 c m).1.2
  refine ⟨hx,?_,?_⟩
  · (suffices q0 : ∀ (capture : Frame) {g : Finset (Alphabet.Claim (letters capture))}, (∀ c ∈ g, SensorOk c.sensor) → ∀ (v : Option capture.K.V) {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} (p : Assign x), Test.Additive
       (Assign.panel p v g) ∧ Qualified (admits capture.book v) (Assign.panel p v g) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := claims (abc z)
        let q14 := HFinset q8
        have q101 := fun (q58 : ShelfModel.Stage) => have q99 := (fun (q59 : ShelfModel.Sample → Frame) (q60 : Rep q58 z.f q59) => have q97 := (fun (q61 : Reidx q58) (q62 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q59
          (q61.run i)).C))) (q63 : Rep q61.stage x q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q59 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q60 q61) :);
          have q65 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q62 q64 q63 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q65 :); have q96 := (fun
          (q67 : Reidx q61.stage) (q68 : (i : ShelfModel.Sample) → Assign (q62 (q67.run i))) (q69 : Rep q67.stage p q68) => have q94 := (fun (q70 : Reidx q67.stage) (q71 : (i : ShelfModel.Sample) → Option (q59 (q61.run (q67.run
          (q70.run i)))).K.V) (q72 : Rep q70.stage v q71) => have q73 := (Rep.reidx (Rep.reidx (Rep.reidx q60 q61) q67) q70 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q59 (q61.run (q67.run
          (q70.run i)))) (@Transfer.Prog.models_empty q70.stage) q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _
          (fun i => letters (q59 (q61.run (q67.run (q70.run i))))) (@Transfer.Prog.models_empty q70.stage) q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _
          (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Claim (letters (q59 (q61.run (q67.run (q70.run i)))))) (@Transfer.Prog.models_empty q70.stage) q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Finset ρ.2) _ _ q78 :); have q93 := (fun (q80 : Reidx q70.stage) (q81 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q59 (q61.run (q67.run (q70.run (q80.run i)))))))) (q82 : Rep q80.stage g q81) =>
          have q83 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q59 (q61.run (q67.run (q70.run (q80.run i))))) (@Transfer.Prog.models_empty q80.stage) (Rep.reidx q73 q80) :); have q84 := (Rep.reidx
          (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q62 q63 q67) q70) q80 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q62 (q67.run (q70.run
          (q80.run i)))) q83 q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _ (fun i => q68 (q70.run (q80.run i))) q85 (Rep.reidx (Rep.reidx q69 q70) q80) :); have q87 := (Transfer.Prog.models_push _
          (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ v _ (fun i => q71 (q80.run i)) q86 (@Rep.reidx _ _ _ v q71 q72 q80) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim
          (letters ρ.1.1.1.2))) q14 _ g _ q81 q87 q82 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q71 (q80.run i)) q83 (@Rep.reidx _ _ _ v q71 q72 q80) :);
          have q90 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q62 (q67.run (q70.run (q80.run i)))) q89 q84 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q90 :); have q92 := (@Transfer.Prog.fits q80.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V) × Finset
          (Alphabet.Claim (letters ρ.1.1.1.2))) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.2) ρ.1.1.1.2.A) (fun ρ => Assign.panel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V) (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q14 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Option ρ.1.1.2.K.V) (modes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings x) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) p) v) g) (songs x v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q59
          (q61.run (q67.run (q70.run (q80.run i))))⟩, q62 (q67.run (q70.run (q80.run i)))⟩, q68 (q70.run (q80.run i))⟩, q71 (q80.run i)⟩, q81 i⟩) q88 q91 :); (Transfer.doneBase q80.stage _ q92 :) :);
          (Transfer.discharge _ _ q14 _ _ q79 q93 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ _ _ z.f _ (Rep.reidx q60 q61) q67))) q94 :) :); (Transfer.discharge _ _ (firings x) _ _ q66 q96 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q58 _ _ _ _ (@Transfer.Prog.models_push q58
          (PUnit.{1}) _ _ _ z.f _ q59 (@Transfer.Prog.models_empty q58) q60)) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 (Type 2) Frame) q99 :)
        have q122 := fun (q1 : ShelfModel.Stage) => have q120 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i))
          (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i =>
          Alphabet.Claim (letters (q2 i))) (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q9 :); have q119 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Finset
          (Alphabet.Claim (letters (q2 (q11.run i))))) (q13 : Rep q11.stage g q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q11.run i)))
          (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q11.stage)
          (@Rep.reidx q1 _ _ z.f q2 q3 q11))) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q15 :); have q36 := (fun (q17 : Obj.El q8) (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → Alphabet.Claim
          (letters (q2 (q11.run (q18.run i))))) (q20 : Rep q18.stage q17 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage)
          (Rep.reidx (Rep.reidx q3 q11) q18) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2
          (q11.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
          (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Claim (letters (q2 (q11.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ g _ (fun i =>
          q12 (q18.run i)) q25 (@Rep.reidx _ q14 _ g q12 q13 q18) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q8 _ q17 _ q19 q26 q20 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q27 :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) q8 _ q17 _ q19 q23 q20 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.target._proof_1 (abc z) q17) _ q29 :);
          have q31 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Claim.target q17)
          (fun i => ⟨PUnit.unit, q2 (q11.run (q18.run i))⟩) (fun i => (q19 i).target) q21 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.sensor._proof_1 (abc z) q17) _ q29 :); have q33 := (@Transfer.Prog.models_push q18.stage
          ((ρ : (_ : PUnit.{1}) × Frame) × (letters ρ.2).Target) (fun ρ => (letters ρ.1.2).Sensor ρ.2) (sensors (Claim.target q17)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Target) (targets (abc z))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Claim.target q17)) (Claim.sensor q17) (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q18.run i))⟩, (q19 i).target⟩) (fun i => (q19 i).sensor) q31 q32 :);
          have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => SensorOk ρ.2) _ _ q33 :); (Transfer.tr_arrow _ (Safe (Claim.sensor q17)) _ _ q28 q34 :) :); have q37 := (Transfer.tr_all q8 _ (fun c => c ∈ g → Safe (Claim.sensor c)) (fun i c =>
          c ∈ q12 i → SensorOk c.sensor) q16 q36 :); have q118 := (fun (q38 : Reidx q11.stage) (q39 : ∀ (i : ShelfModel.Sample), ∀ c ∈ q12 (q38.run i), SensorOk c.sensor) => have q116 := (fun (q40 : Reidx q38.stage)
          (q41 : (i : ShelfModel.Sample) → Option (q2 (q11.run (q38.run (q40.run i)))).K.V) (q42 : Rep q40.stage v q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q38.run
          (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q38) q40) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q43 :);
          have q115 := (fun (q45 : Reidx q40.stage) (q46 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q11.run (q38.run (q40.run (q45.run i))))).C))) (q47 : Rep q45.stage x q46) => have q48 := (Rep.reidx (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q11) q38) q40) q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q38.run (q40.run (q45.run i)))))
          (@Transfer.Prog.models_empty q45.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q46 q49 q47 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Assign ρ.2) _ _ q50 :); have q114 := (fun (q52 : Reidx q45.stage) (q53 : (i : ShelfModel.Sample) → Assign (q46 (q52.run i))) (q54 : Rep q52.stage p q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q38.run (q40.run (q45.run (q52.run i)))))) (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ _ _ z.f _ q48 q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.2.K.V) (modes z) _ v _ (fun i => q41 (q45.run (q52.run i))) q55 (Rep.reidx (@Rep.reidx _ _ _ v q41 q42 q45) q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
          (beds z) _ x _ (fun i => q46 (q52.run i)) q56 (Rep.reidx q47 q52) :); have q102 := (Rep.reidx (@Rep.reidx _ q14 _ g _ (@Rep.reidx _ q14 _ g _ (@Rep.reidx _ q14 _ g q12 q13 q38) q40) q45) q52 :);
          have q103 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q46 (q52.run i)) q55 (Rep.reidx q47 q52) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2)
          (firings x) _ p _ q53 q103 q54 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ v _ (fun i => q41 (q45.run (q52.run i))) q104 (Rep.reidx (@Rep.reidx _ _ _ v q41 q42 q45) q52) :);
          have q106 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q14 _ g _ (fun i => q12 (q38.run (q40.run (q45.run (q52.run i))))) q105 q102 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q101) _ q106 :); have q108 := (@Transfer.Prog.models_push q52.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) (panel p v g) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q38.run (q40.run (q45.run (q52.run i)))))⟩, q41
          (q45.run (q52.run i))⟩, q46 (q52.run i)⟩) (fun i => Assign.panel (q53 i) (q41 (q45.run (q52.run i))) (q12 (q38.run (q40.run (q45.run (q52.run i)))))) q57 q107 :); have q109 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Test.Additive ρ.2 ∧ Qualified (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2) _ _ q108 :); have q112 := (fun (q110 : ShelfModel.Sample) => @q0 _ _ (q39 (q40.run (q45.run (q52.run q110)))) (q41 (q45.run (q52.run q110))) (q46 (q52.run q110))
          (q53 q110) :); have q113 := (Transfer.finish (Song.Clear (panel p v g)) _ q109 q112 :); (Transfer.doneBase q52.stage _ q113 :) :); (Transfer.discharge _ _ (firings x) _ _ q51 q114 :) :); (Transfer.discharge _ _
          (beds z) _ _ q44 q115 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _
          (Rep.reidx q3 q11) q38))) q116 :) :); (Transfer.dischargeProof _ _ _ h _ q37 q118 :) :); (Transfer.discharge _ _ q14 _ _ q10 q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q120 :)
        exact Transfer.doneClose _ _ q122); clear x p v good_panel hx g hg h; intro capture g h v x p)
    exact ⟨Test.additive_sum (fun c m => ((h c m).additive v).pull _),
      Qualified.sum (fun c m => ((h c m).qualified v).pull)⟩
  obtain ⟨H,m,l⟩ : ∃ H, z.G.Mod H ∧ ∀ c ∈ g, span v c ≤ H := by
    by_cases h : ∃ c, c ∈ g
    · obtain ⟨c,m,l⟩ : ∃ c ∈ g, ∀ i ∈ g, span v i ≤ span v c := by
        (suffices q0 : ∀ (capture : Frame) {g : Finset (Alphabet.Claim (letters capture))}, (∃ c, c ∈ g) → ∀ (v : Option capture.K.V), ∃ c ∈ g, ∀ i ∈ g, hurdle capture v + DFunLike.coe (δ v) i.offset ≤ hurdle capture v + DFunLike.coe
           (δ v) c.offset from (by
            set_option backward.isDefEq.respectTransparency false in
            let q6 := fixed Alphabet
            let q9 := claims (abc z)
            let q15 := HFinset q9
            let q70 := fixed ℝ
            have q78 := fun (q64 : ShelfModel.Stage) => have q76 := (fun (q65 : ShelfModel.Sample → Frame) (q66 : Rep q64 z.f q65) => have q74 := (fun (q67 : Reidx q64) (q68 : (i : ShelfModel.Sample) → Option (q65 (q67.run i)).K.V)
              (q69 : Rep q67.stage v q68) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q65 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q66 q67) :);
              have q72 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q68 q71 q69 :); have q73 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => hurdle ρ.1.2 ρ.2) _ q70 _ q72 (@Transfer.tr_std q67.stage Type ℝ) :);
              (Transfer.doneBase q67.stage _ q73 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q64 _ _ _ _ (@Transfer.Prog.models_push q64 (PUnit.{1}) _ _ _ z.f _ q65
              (@Transfer.Prog.models_empty q64) q66)) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 (Type 2) Frame) q76 :)
            have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 i))
              (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _
              (fun i => Alphabet.Claim (letters (q2 i))) (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q10 :); have q144 := (fun (q12 : Reidx q1)
              (q13 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q12.run i))))) (q14 : Rep q12.stage g q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2
              (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q12.stage)
              (@Rep.reidx q1 _ _ z.f q2 q3 q12))) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q16 :); have q30 := (fun (q18 : Obj.El q9) (q19 : Reidx q12.stage)
              (q20 : (i : ShelfModel.Sample) → Alphabet.Claim (letters (q2 (q12.run (q19.run i))))) (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q12.run
              (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q12) q19) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
              Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q12.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q24 :);
              have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Claim (letters (q2 (q12.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q25 :);
              have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q15 _ g _ (fun i => q13 (q19.run i)) q26 (@Rep.reidx _ q15 _ g q13 q14 q19) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.2) q9 _ q18 _ q20 q27 q21 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q28 :) :); have q31 := (@Transfer.tr_ex q12.stage q9 (fun i => Alphabet.Claim (letters (q2 (q12.run i)))) (fun c => c ∈ g) (fun i c =>
              c ∈ q13 i) q17 q30 :); have q143 := (fun (q32 : Reidx q12.stage) (q33 : ∀ (i : ShelfModel.Sample), ∃ c, c ∈ q13 (q32.run i)) => have q141 := (fun (q34 : Reidx q32.stage) (q35 : (i : ShelfModel.Sample) → Option (q2 (q12.run
              (q32.run (q34.run i)))).K.V) (q36 : Rep q34.stage v q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q12.run (q32.run (q34.run i)))) (@Transfer.Prog.models_empty q34.stage)
              (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q32) q34) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2
              (q12.run (q32.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q39 :); have q136 := (fun (q41 : Obj.El q9) (q42 : Reidx q34.stage)
              (q43 : (i : ShelfModel.Sample) → Alphabet.Claim (letters (q2 (q12.run (q32.run (q34.run (q42.run i))))))) (q44 : Rep q42.stage q41 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i =>
              letters (q2 (q12.run (q32.run (q34.run (q42.run i)))))) (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
              (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q32) q34) q42))) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q45 :);
              have q47 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Claim (letters (q2 (q12.run (q32.run (q34.run (q42.run i))))))) (@Transfer.Prog.models_empty q42.stage) q46 :);
              have q48 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q15 _ g _ (fun i => q13 (q32.run (q34.run (q42.run i)))) q47 (@Rep.reidx _ q15 _ g _ (@Rep.reidx _ q15 _ g _ (@Rep.reidx _ q15 _ g q13 q14 q32) q34) q42) :);
              have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ q41 _ q43 q48 q44 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q49 :); have q108 := (@instAddHy._proof_1 ℝ Real.instAdd (bar v) (gap v
              (Claim.offset q41)) :); have q127 := (fun (q109 : ShelfModel.Stage) => have q125 := (fun (q110 : ShelfModel.Sample → Frame) (q111 : Rep q109 z.f q110) => have q123 := (fun (q112 : Reidx q109)
              (q113 : (i : ShelfModel.Sample) → Option (q110 (q112.run i)).K.V) (q114 : Rep q112.stage v q113) => have q117 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q110 (q112.run i))
              (@Transfer.Prog.models_empty q112.stage) (Rep.reidx q111 q112) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q113 q117 q114 :); have q121 := (fun (q115 : ShelfModel.Sample → ℝ)
              (q116 : Rep q112.stage (Claim.offset q41) q115) => have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q70 _ (Claim.offset q41) _ q115 q118 q116 :); have q120 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => DFunLike.coe
              (δ ρ.1.2) ρ.2) _ q70 _ q119 (@Transfer.tr_std q112.stage Type ℝ) :); (Transfer.doneBase q112.stage _ q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q112.stage Type ℝ) q121 :) :); (Transfer.discharge _ _
              (modes z) _ _ (@Transfer.Prog.rep_readType q109 _ _ _ _ (@Transfer.Prog.models_push q109 (PUnit.{1}) _ _ _ z.f _ q110 (@Transfer.Prog.models_empty q109) q111)) q123 :) :); (Transfer.dischargeFixed _ _ _ _ _
              (@Transfer.tr_std q109 (Type 2) Frame) q125 :) :); have q134 := (fun (q51 : Obj.El q9) (q52 : Reidx q42.stage) (q53 : (i : ShelfModel.Sample) → Alphabet.Claim (letters (q2 (q12.run (q32.run (q34.run (q42.run (q52.run i))))))))
              (q54 : Rep q52.stage q51 q53) => have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ _ _ z.f _
              (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q32) q34) q42) q52)) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q12.run (q32.run (q34.run (q42.run
              (q52.run i))))))) (@Transfer.Prog.models_empty q52.stage) q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
              (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Claim (letters (q2 (q12.run (q32.run (q34.run (q42.run (q52.run i)))))))) (@Transfer.Prog.models_empty q52.stage) q57 :); have q59 := (Rep.reidx (@Rep.reidx _ q15 _ g _
              (@Rep.reidx _ q15 _ g _ (@Rep.reidx _ q15 _ g q13 q14 q32) q34) q42) q52 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q15 _ g _ (fun i => q13 (q32.run (q34.run (q42.run (q52.run i))))) q58 q59 :);
              have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ q51 _ q53 q60 q54 :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q61 :); have q63 := (@instAddHy._proof_1 ℝ Real.instAdd (bar v) (gap v
              (Claim.offset q51)) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q12.run (q32.run (q34.run (q42.run (q52.run i)))))) (@Transfer.Prog.models_empty q52.stage)
              (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q32) q34) q42) q52) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q35 (q42.run
              (q52.run i))) q79 (Rep.reidx (@Rep.reidx _ _ _ v q35 q36 q42) q52) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q70 _ (bar v) _
              (fun i => hurdle (q2 (q12.run (q32.run (q34.run (q42.run (q52.run i)))))) (q35 (q42.run (q52.run i)))) (@Transfer.Prog.models_empty q52.stage) q81 :); have q101 := (fun (q83 : ShelfModel.Stage) => have q99 := (fun
              (q84 : ShelfModel.Sample → Frame) (q85 : Rep q83 z.f q84) => have q97 := (fun (q86 : Reidx q83) (q87 : (i : ShelfModel.Sample) → Option (q84 (q86.run i)).K.V) (q88 : Rep q86.stage v q87) =>
              have q91 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q84 (q86.run i)) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx q85 q86) :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
              Option ρ.2.K.V) (modes z) _ v _ q87 q91 q88 :); have q95 := (fun (q89 : ShelfModel.Sample → ℝ) (q90 : Rep q86.stage (Claim.offset q51) q89) => have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q70 _
              (Claim.offset q51) _ q89 q92 q90 :); have q94 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => DFunLike.coe (δ ρ.1.2) ρ.2) _ q70 _ q93 (@Transfer.tr_std q86.stage Type ℝ) :); (Transfer.doneBase q86.stage _ q94 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q86.stage Type ℝ) q95 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q83 _ _ _ _ (@Transfer.Prog.models_push q83 (PUnit.{1}) _ _ _ z.f _ q84
              (@Transfer.Prog.models_empty q83) q85)) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83 (Type 2) Frame) q99 :) :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
              Alphabet.Claim ρ.2) q9 _ q51 _ q53 q56 q54 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.offset._proof_1 (abc z) q51) _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q70 _ (Claim.offset q51) _
              (fun i => (q53 i).offset) q80 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q101) _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q70 _ (gap v (Claim.offset q51)) _ (fun i =>
              DFunLike.coe (δ (q35 (q42.run (q52.run i)))) (q53 i).offset) q82 q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q70 _ (span v q51) _ (fun i => hurdle (q2 (q12.run (q32.run (q34.run (q42.run (q52.run i))))))
              (q35 (q42.run (q52.run i))) + DFunLike.coe (δ (q35 (q42.run (q52.run i)))) (q53 i).offset) (@Transfer.Prog.models_empty q52.stage) (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q106) :);
              have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.offset._proof_1 (abc z) q41) _ (@Transfer.Prog.models_push _ _ _ q9 _ q41 _ _ q56 (@Rep.reidx _ q9 _ q41 q43 q44 q52)) :); have q129 := (Transfer.Prog.models_push _
              (fun ρ => ℝ) q70 _ (Claim.offset q41) _ (fun i => (q43 (q52.run i)).offset) q80 q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q127) _ q129 :); have q131 := (Transfer.Prog.models_push _
              (fun ρ => ℝ) q70 _ (gap v (Claim.offset q41)) _ (fun i => DFunLike.coe (δ (q35 (q42.run (q52.run i)))) (q43 (q52.run i)).offset) q82 q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q70 _ (span v q41) _
              (fun i => hurdle (q2 (q12.run (q32.run (q34.run (q42.run (q52.run i)))))) (q35 (q42.run (q52.run i))) + DFunLike.coe (δ (q35 (q42.run (q52.run i)))) (q43 (q52.run i)).offset) q107
              (Transfer.Prog.rep_read _ _ _ _ _ q108 _ q131) :); have q133 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q132 :); (Transfer.tr_arrow _ _ _ _ q62 q133 :) :); have q135 := (Transfer.tr_all q9 _ (fun i =>
              i ∈ g → span v i ≤ span v q41) (fun i i_1 => i_1 ∈ q13 (q32.run (q34.run (q42.run i))) → hurdle (q2 (q12.run (q32.run (q34.run (q42.run i))))) (q35 (q42.run i)) + DFunLike.coe (δ (q35 (q42.run i))) i_1.offset ≤ hurdle (q2
              (q12.run (q32.run (q34.run (q42.run i))))) (q35 (q42.run i)) + DFunLike.coe (δ (q35 (q42.run i))) (q43 i).offset) q46 q134 :); (Transfer.tr_and _ _ _ _ q50 q135 :) :); have q137 := (Transfer.tr_ex q9 _ (fun c =>
              c ∈ g ∧ ∀ i ∈ g, span v i ≤ span v c) (fun i c => c ∈ q13 (q32.run (q34.run i)) ∧ ∀ i_1 ∈ q13 (q32.run (q34.run i)), hurdle (q2 (q12.run (q32.run (q34.run i)))) (q35 i) + DFunLike.coe (δ (q35 i)) i_1.offset ≤ hurdle (q2
              (q12.run (q32.run (q34.run i)))) (q35 i) + DFunLike.coe (δ (q35 i)) c.offset) q40 q136 :); have q139 := (fun (q138 : ShelfModel.Sample) => q0 _ (q33 (q34.run q138)) (q35 q138) :); (Transfer.doneBase q34.stage _
              (Transfer.finish _ _ q137 q139) :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
              (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q12) q32))) q141 :) :); (Transfer.dischargeProof _ _ _ h _ q31 q143 :) :); (Transfer.discharge _ _ q15 _ _ q11 q144 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q145 :)
            exact Transfer.doneClose _ _ q147); rename_i qc0; clear v good_panel g hg qc0 h; intro capture g h v); exact Finset.exists_max_image _ _ h
      exact ⟨_, by unfold span; (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := Claim.offset c
                                 let q3 := gap v q2
                                 let q4 := bar v + q3
                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                 let q7 := Tropic.Op.sub q6 |q3| q3
                                 let q8 := Tropic.Op.sub q6 |q3| (Tropic.Op.neg q6 q3)
                                 let q9 := Tropic.Step.one q6
                                 let q10 := Tropic.Op.sub q6 |q2| q2
                                 let q11 := Tropic.Op.neg q6 q2
                                 let q12 := Tropic.Op.sub q6 |q2| q11
                                 let q13 : (Tropic.Basis q6) := { base := 31, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => bar v) (Tropic.fork q6 1 (fun h => q3) fun h => q4)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                    (fun h => Tropic.Op.neg q6 q3) fun h => Tropic.Step.zero q6) (Tropic.fork q6 5 (fun h => q7) fun h => |q3|))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7
                                   (fun h => q8) fun h => q9) (Tropic.fork q6 9 (fun h => q2) fun h => q10)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => |q2|) fun h => Tropic.Op.sub q6 |q3| |q2|) (Tropic.fork q6 13 (fun h => q11)
                                   fun h => q12))) }
                                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 0 (bar v) 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q3 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) (@Eq.refl (Obj.El
                                   (fixed ℝ)) q4)
                                 have q15 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) 2
                                 have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 3 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q6 q13 1 q3 31 rfl rfl) _ _
                                   (@Tropic.spot_intro q6 q13 4 _ 31 rfl rfl) (@Tropic.Op.negRow q6 q3))
                                 have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 5 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q3 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 6 (|q3|) 31 rfl rfl) (Tropic.Op.subRow q6
                                   (|q3|) q3)
                                 have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q8 _ (@Tropic.spot_intro q6 q13 7 q8 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 3 _ 31 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q13 6 (|q3|) 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                 have q19 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
                                 have q20 := Tropic.spot_intro q6 q13 4 (Tropic.Step.zero q6) 31 rfl rfl
                                 have q21 := Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Lin.ofGood _ _ false q4 false _ _ q20 rfl)
                                 let q23 := Tropic.Step.two q6
                                 have q26 := fun (q24 : Tropic.Good q6 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q24)
                                 have q36 := And.left (@And.right _ _ (@And.right _ _ hg c m))
                                 have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 14 q12 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 13 q11 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 11 (|q2|) 31 rfl rfl) (Tropic.Op.subRow q6
                                   (|q2|) q11)
                                 have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q10 _ (Tropic.spot_intro q6 q13 10 q10 31 rfl rfl) q2 _ (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) _ _
                                   (@Tropic.spot_intro q6 q13 11 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ q2))) _ q43
                                 have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q11 _ (@Tropic.spot_intro q6 q13 13 q11 31 rfl rfl) q2 _ (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) _ _ q20
                                   (@Tropic.Op.negRow q6 q2))) _ q44
                                 have q46 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                 have q47 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q20 (Tropic.Step.of_zero _ _ true q46)
                                 have q48 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q47
                                 have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q13 _ (@Tropic.Lin.radd q6 q13 q10 _ (Tropic.spot_intro q6 q13 10 q10 31 rfl rfl) q2 _ (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q13 11 (|q2|) 31 rfl rfl) (@Tropic.Op.subRow q6 _ q2)) 2) _ (@Tropic.Lin.rzTimes q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 12 _ 31 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q13 11 (|q2|) 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 6 (|q3|) 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)) 2)
                                 have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q8 _ (@Tropic.spot_intro q6 q13 7 q8 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 3 _ 31 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q13 6 (|q3|) 31 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q52
                                 have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 3 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q6 q13 1 q3 31 rfl rfl) _ _ q20
                                   (@Tropic.Op.negRow q6 q3)) _ (@Tropic.Lin.rzNeg q6 q13 _ q17)) _ q53
                                 have q55 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q20 (Tropic.Step.of_zero _ _ false q46)
                                 have q65 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q6 q13 7 q8 31 rfl rfl) (@Tropic.Op.maxY q6 q3 _)
                                 have q68 := Tropic.spot_intro q6 q13 12 (Tropic.Op.sub q6 |q3| |q2|) 31 rfl rfl
                                 have q69 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 |q3| |q2|)) (Tropic.Op.leSub q6 (|q3|) (|q2|)) (@gap_cases z v q2)
                                 have q70 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q68 q69) 2
                                 have q99 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q20 (Tropic.Step.of_zero _ _ false q46)
                                 have q109 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q6 q13 5 q7 31 rfl rfl) (@Tropic.Op.maxX q6 q3 _)
                                 have q112 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (@Tropic.Lin.ofGood q6 q13 _ q8 _ _ _ q68 q69) 2
                                 have q136 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                                   (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot
                                   (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 3)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))))) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 2))) 31 rfl rfl
                                 have q138 := fun (q1 : ¬Scale.Mod z.G q4) => have q31 := (fun (q22 : Tropic.Cmp q6 q23 q4 (bar v)) => have q27 := (Tropic.Step.cmp_link _ _ _ _ q22 (Tropic.Step.cmp_z q6 (Scale.v z.G) q4 q9 q1) :);
                                   have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 0 (bar v) 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 8 q9 31 rfl rfl) (@bar_mod z v) q27 (Tropic.Mag.rootMark q6 (Scale.v z.G)) :);
                                   have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 (bar v) 31 rfl rfl) q22 (Tropic.Step.cmp_z q6 (Scale.v z.G) q4 q9 q1)
                                   (Tropic.Mag.twoMark q6 (Scale.v z.G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 8 q9 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) q1 q26 _
                                   (Tropic.Mag.plus _ _ _ _ q28 _ q29) (@Tropic.checked q6 q13 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 0
                                   (bar v) 31 rfl rfl) q31 :); have q33 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 0)) q32 2 :); have q41 := (fun (q35 : Tropic.Cmp q6 q23 q4 q2) =>
                                   have q37 := (Tropic.Step.cmp_link _ _ _ _ q35 (Tropic.Step.cmp_z q6 (Scale.v z.G) q4 q9 q1) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q13 8 q9 31 rfl rfl) q36 q37 (Tropic.Mag.rootMark q6 (Scale.v z.G)) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) q35 (Tropic.Step.cmp_z q6 (Scale.v z.G) q4 q9 q1) (Tropic.Mag.twoMark q6 (Scale.v z.G)) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q13 8 q9 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) q1 q26 _ (Tropic.Mag.plus _ _ _ _ q38 _ q39) (@Tropic.checked q6 q13 _ 31 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ q40 :) :); have q92 := (fun (q34 : Tropic.Cmp q6 q23 q4 q7) => have q57 := (Tropic.Step.cmp_link _ _ _ _ q34 (Tropic.Step.cmp_z q6 (Scale.v z.G) q4 q9 q1) :); have q60 := (fun
                                   (q56 : Tropic.Promo q6 true q7 q2) => have q58 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q56) q57 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) q41 q58 _ (@Tropic.Mag.plus q6 q13 q23 _ (@Tropic.Mag.weak q6 q13 q23 q23 q4 _
                                   (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) q7 _ (Tropic.spot_intro q6 q13 5 q7 31 rfl rfl) q34 (Tropic.Step.cmp_z q6 (Scale.v z.G) q4 q9 q1) (@Tropic.Mag.rootMark q6 q23)) _
                                   (@Tropic.Mag.weak q6 q13 q23 q23 q7 _ (Tropic.spot_intro q6 q13 5 q7 31 rfl rfl) q2 _ (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q56) q57 (@Tropic.Mag.rootMark q6 q23)))
                                   (@Tropic.checked q6 q13 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) q60 :);
                                   have q62 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q61 2 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 4)) q55 _ q62 :);
                                   have q64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q54) _ q63 :); have q75 := (fun (q72 : Tropic.Good q6 true true q7) => have q73 := (Tropic.Step.sign_zero _ q7
                                   (@Tropic.Op.maxX q6 q3 _) q72 :); (Tropic.Step.cmp_link _ _ _ _ q34 (Tropic.Step.cmp_z q6 (Scale.v z.G) q4 q9 q1) q73 :) :); have q77 := (fun (q51 : ¬Tropic.Cmp q6 q23 q7 q10) =>
                                   have q66 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 10 q10 31 rfl rfl) q51 :); have q67 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 10))) q66 2 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 7)) q65 _ (Tropic.Lin.plus _ _ _ _ _ q67 _ q70) :); (Tropic.Lin.finish q6 q13 true q7 true (Tropic.Pack.spot
                                   (Nat.pow 31 5)) (Tropic.spot_intro q6 q13 5 q7 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                                   (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot
                                   (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot
                                   (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot
                                   (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) 2)))
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 12))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q71) 0 (@Tropic.checked q6 q13 _ 31 rfl rfl) q75 :) :); have q78 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q77) q57 :);
                                   have q79 := (Tropic.Step.of_zero _ q12 true (Tropic.Op.maxComp q6 q2 q11 q78) :); have q80 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q13 14 q12 31 rfl rfl) q79 :); have q85 := (fun
                                   (q82 : Tropic.Good q6 true true q10) => have q83 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxX q6 q2 q11) q82 :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q77) q57 q83 :) :); have q87 := (fun
                                   (q42 : ¬Tropic.Promo q6 false q10 q2) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) q42 :); have q50 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                   (Nat.pow 31 9)) q49 2 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q80 :); (Tropic.Lin.finish q6 q13 true q10 true (Tropic.Pack.spot (Nat.pow 31 10))
                                   (Tropic.spot_intro q6 q13 10 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot
                                   (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot
                                   (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 11)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 9)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 14))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q81) 0 (@Tropic.checked q6 q13 _ 31 rfl rfl) q85 :) :); have q88 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q87) :);
                                   have q89 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q13 10 q10 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) q88 q78 (Tropic.Mag.rootMark q6 q23) :);
                                   have q90 := (Tropic.Mag.plus _ _ _ _ q89 _ (@Tropic.Mag.plus q6 q13 q23 _ (@Tropic.Mag.weak q6 q13 q23 q23 q4 _ (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) q7 _
                                   (Tropic.spot_intro q6 q13 5 q7 31 rfl rfl) q34 (Tropic.Step.cmp_z q6 (Scale.v z.G) q4 q9 q1) (Tropic.Mag.rootMark q6 q23)) _ (@Tropic.Mag.weak q6 q13 q23 q23 q7 _
                                   (Tropic.spot_intro q6 q13 5 q7 31 rfl rfl) q10 _ (Tropic.spot_intro q6 q13 10 q10 31 rfl rfl) (byContradiction q77) q57 (Tropic.Mag.rootMark q6 q23))) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) q41 (Tropic.Step.cmp_link _ q23 _ _ q88 q78) _ q90 (@Tropic.checked q6 q13 _ 31 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ q91 :) :); have q93 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q13 5 q7 31 rfl rfl) q92 :); have q132 := (fun (q94 : Tropic.Cmp q6 q23 q4 q8) =>
                                   have q101 := (Tropic.Step.cmp_link _ _ _ _ q94 (Tropic.Step.cmp_z q6 (Scale.v z.G) q4 q9 q1) :); have q104 := (fun (q100 : Tropic.Promo q6 true q8 q2) => have q102 := (Tropic.Step.cmp_link _ q23 _ _
                                   (Tropic.Step.promo_cmp _ _ _ _ q100) q101 :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) q41 q102 _
                                   (@Tropic.Mag.plus q6 q13 q23 _ (@Tropic.Mag.weak q6 q13 q23 q23 q4 _ (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) q8 _ (Tropic.spot_intro q6 q13 7 q8 31 rfl rfl) q94 (Tropic.Step.cmp_z q6
                                   (Scale.v z.G) q4 q9 q1) (Tropic.Mag.rootMark q6 q23)) _ (@Tropic.Mag.weak q6 q13 q23 q23 q8 _ (Tropic.spot_intro q6 q13 7 q8 31 rfl rfl) q2 _ (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl)
                                   (Tropic.Step.promo_cmp _ _ _ _ q100) q101 (Tropic.Mag.rootMark q6 q23))) (@Tropic.checked q6 q13 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :) :); have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) q104 :); have q106 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q105 2 :); have q107 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.spot (Nat.pow 31 4)) q99 _ q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q8 _ q54) _ q107 :); have q117 := (fun (q114 : Tropic.Good q6 true true q8) =>
                                   have q115 := (Tropic.Step.sign_zero _ q8 (@Tropic.Op.maxY q6 q3 _) q114 :); (Tropic.Step.cmp_link _ _ _ _ q94 (Tropic.Step.cmp_z q6 (Scale.v z.G) q4 q9 q1) q115 :) :); have q119 := (fun
                                   (q98 : ¬Tropic.Cmp q6 q23 q8 q10) => have q110 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 10 q10 31 rfl rfl) q98 :); have q111 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 10))) q110 2 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 5)) q109 _ (Tropic.Lin.plus _ _ _ _ _ q111 _ q112) :);
                                   (Tropic.Lin.finish q6 q13 true q8 true (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q6 q13 7 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.times (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 9))) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) 2) (Tropic.Pack.times
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q113) 0 (@Tropic.checked q6 q13 _ 31 rfl rfl) q117 :) :); have q120 := (Tropic.Step.cmp_link _ _ _ _
                                   (byContradiction q119) q101 :); have q121 := (Tropic.Step.of_zero _ q12 true (Tropic.Op.maxComp q6 q2 q11 q120) :); have q122 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                                   (Tropic.spot_intro q6 q13 14 q12 31 rfl rfl) q121 :); have q127 := (fun (q124 : Tropic.Good q6 true true q10) => have q125 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxX q6 q2 q11) q124 :);
                                   (Tropic.Step.cmp_link _ _ _ _ (byContradiction q119) q101 q125 :) :); have q129 := (fun (q95 : ¬Tropic.Promo q6 false q10 q2) => have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) q95 :); have q97 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 9)) q96 2 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ q97 (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 14))) q122 :); (Tropic.Lin.finish q6 q13 true q10 true (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q6 q13 10 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))))
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 9)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q123) 0
                                   (@Tropic.checked q6 q13 _ 31 rfl rfl) q127 :) :); have q130 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q129) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) q41 (Tropic.Step.cmp_link _ q23 _ _ q130 q120) _ (@Tropic.Mag.plus q6 q13 q23 _
                                   (@Tropic.Mag.weak q6 q13 q23 q23 q4 _ (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) q8 _ (Tropic.spot_intro q6 q13 7 q8 31 rfl rfl) q94 (Tropic.Step.cmp_z q6 (Scale.v z.G) q4 q9 q1)
                                   (Tropic.Mag.rootMark q6 q23)) _ (@Tropic.Mag.plus q6 q13 q23 _ (@Tropic.Mag.weak q6 q13 q23 q23 q8 _ (Tropic.spot_intro q6 q13 7 q8 31 rfl rfl) q10 _ (Tropic.spot_intro q6 q13 10 q10 31 rfl rfl)
                                   (byContradiction q119) q101 (Tropic.Mag.rootMark q6 q23)) _ (@Tropic.Mag.weak q6 q13 q23 q23 q10 _ (Tropic.spot_intro q6 q13 10 q10 31 rfl rfl) q2 _ (Tropic.spot_intro q6 q13 9 q2 31 rfl rfl) q130 q120
                                   (Tropic.Mag.rootMark q6 q23)))) (@Tropic.checked q6 q13 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :) :); have q133 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                   (Tropic.spot_intro q6 q13 7 q8 31 rfl rfl) q132 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q93 (Tropic.Pack.spot (Nat.pow 31 7)) q133 :);
                                   have q135 := (Tropic.Lin.plus _ _ _ _ _ q21 _ (Tropic.Lin.plus _ _ _ _ _ q33 _ q134) :);
                                   (Tropic.Lin.finish q6 q13 false q4 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q6 q13 2 q4 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) 2)
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))))) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 31 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.spot (Nat.pow 31 7))))) q135 1 q136 (Tropic.Step.cmp_z q6
                                   (Scale.v z.G) q4 q9 q1) :)
                                 exact byContradiction q138), l⟩
    · exact ⟨0,z.G.mod_zero,by grind⟩
  refine ⟨H,m,?_⟩
  (suffices q0 : ∀ (capture : Frame) {g : Finset (Alphabet.Claim (letters capture))}, (∀ c ∈ g, SensorOk c.sensor) → ∀ (v : Option capture.K.V) (H : ℝ), (∀ c ∈ g, hurdle capture v + DFunLike.coe
     (δ v) c.offset ≤ H) → ∀ {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} (p : Assign x), Test.Bounded (Assign.panel p v g) H from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed Alphabet
      let q9 := claims (abc z)
      let q15 := HFinset q9
      let q44 := modes z
      let q47 := fixed ℝ
      have q76 := fun (q63 : ShelfModel.Stage) => have q74 := (fun (q64 : ShelfModel.Sample → Frame) (q65 : Rep q63 z.f q64) => have q72 := (fun (q66 : Reidx q63) (q67 : (i : ShelfModel.Sample) → Option (q64 (q66.run i)).K.V)
        (q68 : Rep q66.stage v q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q64 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q65 q66) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q44 _ v _ q67 q69 q68 :); have q71 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => hurdle ρ.1.2 ρ.2) _ q47 _ q70 (@Transfer.tr_std q66.stage Type ℝ) :);
        (Transfer.doneBase q66.stage _ q71 :) :); (Transfer.discharge _ _ q44 _ _ (@Transfer.Prog.rep_readType q63 _ _ _ _ (@Transfer.Prog.models_push q63 (PUnit.{1}) _ _ _ z.f _ q64 (@Transfer.Prog.models_empty q63) q65)) q72 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 (Type 2) Frame) q74 :)
      have q168 := fun (q125 : ShelfModel.Stage) => have q166 := (fun (q126 : ShelfModel.Sample → Frame) (q127 : Rep q125 z.f q126) => have q164 := (fun (q128 : Reidx q125) (q129 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens
        (q126 (q128.run i)).C))) (q130 : Rep q128.stage x q129) => have q131 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q126 (q128.run i)) (@Transfer.Prog.models_empty q128.stage)
        (Rep.reidx q127 q128) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q129 q131 q130 :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q132 :);
        have q163 := (fun (q134 : Reidx q128.stage) (q135 : (i : ShelfModel.Sample) → Assign (q129 (q134.run i))) (q136 : Rep q134.stage p q135) => have q161 := (fun (q137 : Reidx q134.stage) (q138 : (i : ShelfModel.Sample) → Option (q126
        (q128.run (q134.run (q137.run i)))).K.V) (q139 : Rep q137.stage v q138) => have q140 := (Rep.reidx (Rep.reidx (Rep.reidx q127 q128) q134) q137 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
        (fun i => q126 (q128.run (q134.run (q137.run i)))) (@Transfer.Prog.models_empty q137.stage) q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q6 _ (abc z) _ (fun i => letters (q126 (q128.run (q134.run (q137.run i))))) (@Transfer.Prog.models_empty q137.stage) q142 :); have q144 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q143 :);
        have q145 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Claim (letters (q126 (q128.run (q134.run (q137.run i)))))) (@Transfer.Prog.models_empty q137.stage) q144 :);
        have q146 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q145 :); have q160 := (fun (q147 : Reidx q137.stage) (q148 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q126 (q128.run (q134.run (q137.run
        (q147.run i)))))))) (q149 : Rep q147.stage g q148) => have q150 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q126 (q128.run (q134.run (q137.run (q147.run i)))))
        (@Transfer.Prog.models_empty q147.stage) (Rep.reidx q140 q147) :); have q151 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q129 q130 q134) q137) q147 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Slab
        (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q129 (q134.run (q137.run (q147.run i)))) q150 q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _ (fun i => q135 (q137.run
        (q147.run i))) q152 (Rep.reidx (Rep.reidx q136 q137) q147) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) q44 _ v _ (fun i => q138 (q147.run i)) q153 (@Rep.reidx _ q44 _ v q138 q139 q147) :);
        have q155 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q15 _ g _ q148 q154 q149 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q44 _ v _ (fun i => q138
        (q147.run i)) q150 (@Rep.reidx _ q44 _ v q138 q139 q147) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q129 (q134.run (q137.run
        (q147.run i)))) q156 q151 :); have q158 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q157 :); have q159 := (@Transfer.Prog.fits q147.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V) × Finset (Alphabet.Claim (letters ρ.1.1.1.2))) (fun ρ => Test
        (Clock.ports ρ.1.1.1.1.2.K ρ.1.2) ρ.1.1.1.2.A) (fun ρ => Assign.panel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V)
        (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q15 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Option ρ.1.1.2.K.V) q44 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings x) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) p) v) g) (songs x v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q126 (q128.run (q134.run (q137.run (q147.run i))))⟩, q129 (q134.run (q137.run
        (q147.run i)))⟩, q135 (q137.run (q147.run i))⟩, q138 (q147.run i)⟩, q148 i⟩) q155 q158 :); (Transfer.doneBase q147.stage _ q159 :) :); (Transfer.discharge _ _ q15 _ _ q146 q160 :) :); (Transfer.discharge _ _ q44 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q127 q128) q134))) q161 :) :); (Transfer.discharge _ _
        (firings x) _ _ q133 q163 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q125 _ _ _ _ (@Transfer.Prog.models_push q125 (PUnit.{1}) _ _ _ z.f _ q126 (@Transfer.Prog.models_empty q125) q127)) q164 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q125 (Type 2) Frame) q166 :)
      have q197 := fun (q1 : ShelfModel.Stage) => have q195 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 i))
        (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i =>
        Alphabet.Claim (letters (q2 i))) (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q10 :); have q194 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Finset
        (Alphabet.Claim (letters (q2 (q12.run i))))) (q14 : Rep q12.stage g q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q12.run i))) (@Transfer.Prog.models_empty q12.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q12))) :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q16 :); have q37 := (fun (q18 : Obj.El q9) (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → Alphabet.Claim (letters (q2 (q12.run (q19.run i)))))
        (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q12) q19) :);
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q12.run (q19.run i))))
        (@Transfer.Prog.models_empty q19.stage) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _
        (fun i => Alphabet.Claim (letters (q2 (q12.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q15 _ g _ (fun i => q13 (q19.run i)) q26
        (@Rep.reidx _ q15 _ g q13 q14 q19) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ q18 _ q20 q27 q21 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) q9 _ q18 _ q20 q24 q21 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.target._proof_1 (abc z) q18) _ q30 :);
        have q32 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Claim.target q18)
        (fun i => ⟨PUnit.unit, q2 (q12.run (q19.run i))⟩) (fun i => (q20 i).target) q22 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.sensor._proof_1 (abc z) q18) _ q30 :); have q34 := (@Transfer.Prog.models_push q19.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × (letters ρ.2).Target) (fun ρ => (letters ρ.1.2).Sensor ρ.2) (sensors (Claim.target q18)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Target) (targets (abc z))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Claim.target q18)) (Claim.sensor q18) (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q19.run i))⟩, (q20 i).target⟩) (fun i => (q20 i).sensor) q32 q33 :);
        have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => SensorOk ρ.2) _ _ q34 :); (Transfer.tr_arrow _ (Safe (Claim.sensor q18)) _ _ q29 q35 :) :); have q38 := (Transfer.tr_all q9 _ (fun c => c ∈ g → Safe (Claim.sensor c)) (fun i c =>
        c ∈ q13 i → SensorOk c.sensor) q17 q37 :); have q193 := (fun (q39 : Reidx q12.stage) (q40 : ∀ (i : ShelfModel.Sample), ∀ c ∈ q13 (q39.run i), SensorOk c.sensor) => have q191 := (fun (q41 : Reidx q39.stage)
        (q42 : (i : ShelfModel.Sample) → Option (q2 (q12.run (q39.run (q41.run i)))).K.V) (q43 : Rep q41.stage v q42) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q12.run (q39.run
        (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q39) q41) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q48 :); have q50 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q12.run (q39.run (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q50 :);
        have q189 := (fun (q45 : ShelfModel.Sample → ℝ) (q46 : Rep q41.stage H q45) => have q109 := (fun (q52 : Obj.El q9) (q53 : Reidx q41.stage) (q54 : (i : ShelfModel.Sample) → Alphabet.Claim (letters (q2 (q12.run (q39.run (q41.run
        (q53.run i))))))) (q55 : Rep q53.stage q52 q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q12.run (q39.run (q41.run (q53.run i)))))) (@Transfer.Prog.models_empty q53.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q12) q39) q41) q53))) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i =>
        Alphabet.Claim (letters (q2 (q12.run (q39.run (q41.run (q53.run i))))))) (@Transfer.Prog.models_empty q53.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q15 _ g _ (fun i => q13 (q39.run (q41.run
        (q53.run i)))) q58 (@Rep.reidx _ q15 _ g _ (@Rep.reidx _ q15 _ g _ (@Rep.reidx _ q15 _ g q13 q14 q39) q41) q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ q52 _ q54 q59 q55 :);
        have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q60 :); have q62 := (@instAddHy._proof_1 ℝ Real.instAdd (bar v) (gap v (Claim.offset q52)) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q76) _ (@Transfer.Prog.models_push _ _ _ q44 _ v _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q12) q39) q41) q53)) (@Rep.reidx _ q44 _ v q42 q43 q53)) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q47 _ (bar v) _ (fun i => hurdle (q2 (q12.run (q39.run (q41.run (q53.run i))))) (q42 (q53.run i)))
        (@Transfer.Prog.models_empty q53.stage) q77 :); have q97 := (fun (q79 : ShelfModel.Stage) => have q95 := (fun (q80 : ShelfModel.Sample → Frame) (q81 : Rep q79 z.f q80) => have q93 := (fun (q82 : Reidx q79)
        (q83 : (i : ShelfModel.Sample) → Option (q80 (q82.run i)).K.V) (q84 : Rep q82.stage v q83) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q80 (q82.run i))
        (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q81 q82) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q44 _ v _ q83 q87 q84 :); have q91 := (fun (q85 : ShelfModel.Sample → ℝ) (q86 : Rep q82.stage
        (Claim.offset q52) q85) => have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q47 _ (Claim.offset q52) _ q85 q88 q86 :); have q90 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => DFunLike.coe (δ ρ.1.2) ρ.2) _ q47 _ q89
        (@Transfer.tr_std q82.stage Type ℝ) :); (Transfer.doneBase q82.stage _ q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q82.stage Type ℝ) q91 :) :); (Transfer.discharge _ _ q44 _ _
        (@Transfer.Prog.rep_readType q79 _ _ _ _ (@Transfer.Prog.models_push q79 (PUnit.{1}) _ _ _ z.f _ q80 (@Transfer.Prog.models_empty q79) q81)) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79
        (Type 2) Frame) q95 :) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) q9 _ q52 _ q54 q56 q55 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.offset._proof_1 (abc z) q52) _ q98 :);
        have q100 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q39) q41) q53 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q12.run (q39.run (q41.run (q53.run i)))))
        (@Transfer.Prog.models_empty q53.stage) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q44 _ v _ (fun i => q42 (q53.run i)) q101 (Rep.reidx q43 q53) :); have q103 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q47 _ (Claim.offset q52) _ (fun i => (q54 i).offset) q102 q99 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q97) _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q47 _
        (gap v (Claim.offset q52)) _ (fun i => DFunLike.coe (δ (q42 (q53.run i))) (q54 i).offset) q78 q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q47 _ (span v q52) _ (fun i => hurdle (q2 (q12.run (q39.run (q41.run
        (q53.run i))))) (q42 (q53.run i)) + DFunLike.coe (δ (q42 (q53.run i))) (q54 i).offset) (@Transfer.Prog.models_empty q53.stage) (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q105) :); have q107 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q47 _ H _ (fun i => q45 (q53.run i)) q106 (Rep.reidx q46 q53) :); have q108 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q107 :); (Transfer.tr_arrow _ _ _ _ q61 q108 :) :); have q110 := (Transfer.tr_all q9 _
        (fun c => c ∈ g → span v c ≤ H) (fun i c => c ∈ q13 (q39.run (q41.run i)) → hurdle (q2 (q12.run (q39.run (q41.run i)))) (q42 i) + DFunLike.coe (δ (q42 i)) c.offset ≤ q45 i) q51 q109 :); have q188 := (fun (q111 : Reidx q41.stage)
        (q112 : ∀ (i : ShelfModel.Sample), ∀ c ∈ q13 (q39.run (q41.run (q111.run i))), hurdle (q2 (q12.run (q39.run (q41.run (q111.run i))))) (q42 (q111.run i)) + DFunLike.coe (δ (q42 (q111.run i))) c.offset ≤ q45 (q111.run i)) =>
        have q186 := (fun (q113 : Reidx q111.stage) (q114 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q12.run (q39.run (q41.run (q111.run (q113.run i)))))).C))) (q115 : Rep q113.stage x q114) =>
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q12.run (q39.run (q41.run (q111.run (q113.run i)))))) (@Transfer.Prog.models_empty q113.stage) (@Rep.reidx _ _ _ z.f _
        (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q39) q41) q111) q113) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q114 q116 q115 :);
        have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q117 :); have q173 := (Rep.reidx (@Rep.reidx _ q15 _ g _ (@Rep.reidx _ q15 _ g _ (@Rep.reidx _ q15 _ g q13 q14 q39) q41) q111) q113 :); have q185 := (fun
        (q119 : Reidx q113.stage) (q120 : (i : ShelfModel.Sample) → Assign (q114 (q119.run i))) (q121 : Rep q119.stage p q120) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q12.run
        (q39.run (q41.run (q111.run (q113.run (q119.run i))))))) (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q12) q39) q41) q111) q113) q119) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q44 _ v _ (fun i => q42 (q111.run (q113.run (q119.run i)))) q122 (@Rep.reidx _ q44 _ v _ (@Rep.reidx _ q44 _ v _
        (@Rep.reidx _ q44 _ v q42 q43 q111) q113) q119) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q114 (q119.run i)) q123
        (@Rep.reidx _ _ _ x q114 q115 q119) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q114 (q119.run i)) q122 (@Rep.reidx _ _ _ x q114 q115 q119) :);
        have q170 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _ q120 q169 q121 :); have q171 := (Rep.reidx (@Rep.reidx _ q44 _ v _ (@Rep.reidx _ q44 _ v q42 q43 q111) q113) q119 :);
        have q172 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) q44 _ v _ (fun i => q42 (q111.run (q113.run (q119.run i)))) q170 q171 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim
        (letters ρ.1.1.1.2))) q15 _ g _ (fun i => q13 (q39.run (q41.run (q111.run (q113.run (q119.run i)))))) q172 (Rep.reidx q173 q119) :); have q175 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q168) _ q174 :);
        have q176 := (@Transfer.Prog.models_push q119.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q44
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) (panel p v g) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run (q39.run (q41.run (q111.run (q113.run (q119.run i))))))⟩, q42 (q111.run (q113.run
        (q119.run i)))⟩, q114 (q119.run i)⟩) (fun i => Assign.panel (q120 i) (q42 (q111.run (q113.run (q119.run i)))) (q13 (q39.run (q41.run (q111.run (q113.run (q119.run i))))))) q124 q175 :); have q177 := (Rep.reidx (Rep.reidx
        (Rep.reidx q46 q111) q113) q119 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q47 _ H _ (fun i => q45 (q111.run (q113.run (q119.run i)))) q176 q177 :); have q179 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Test.Bounded ρ.1.2 ρ.2) _ _ q178 :); have q183 := (fun (q180 : ShelfModel.Sample) => have q181 := (q40 (q41.run (q111.run (q113.run (q119.run q180)))) :); (@q0 _ _ q181 _ _ (q112 (q113.run (q119.run q180))) (q114 (q119.run q180))
        (q120 q180) :) :); have q184 := (Transfer.finish (Song.Bound (panel p v g) H) _ q179 q183 :); (Transfer.doneBase q119.stage _ q184 :) :); (Transfer.discharge _ _ (firings x) _ _ q118 q185 :) :); (Transfer.discharge _ _ (beds z) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q39) q41) q111))) q186 :) :);
        (Transfer.dischargeProof _ _ _ l _ q110 q188 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage Type ℝ) q189 :) :); (Transfer.discharge _ _ q44 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q12) q39))) q191 :) :); (Transfer.dischargeProof _ _ _ h _ q38 q193 :) :);
        (Transfer.discharge _ _ q15 _ _ q11 q194 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q195 :)
      exact Transfer.doneClose _ _ q197); clear x p v good_panel hx g hg h H m l; intro capture g h v H l x p)
  exact Test.bounded_sum.mpr fun c j =>
    Test.bounded_pull.mpr (((h c j).bounded v).mono (l c j))

def Agree (s : HFinset (keys (abc z))) (p q : Firing x) :=
  Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters (delta% ρ.2)))) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Assign (delta% ρ.2)) × Assign (delta% (delta% ρ.1).2))
    (fun ρ => ∀ j ∈ (delta% (delta% (delta% (delta% ρ.1).1).1).2), (delta% (delta% ρ.1).2) j = (delta% ρ.2) j) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters (delta% ρ.2)))) × Slab (Catalog.Sym
    (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Assign (delta% ρ.2)) (fun ρ => Assign (delta% (delta% ρ.1).2)) (firings x) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters (delta% ρ.2)))) × Slab
    (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Assign (delta% ρ.2)) (firings x) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters (delta% ρ.2)))) (fun ρ => Slab (Catalog.Sym
    (Catalog.tokens (delta% (delta% ρ.1).2).C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters (delta% ρ.2)))) (HFinset (keys (abc z))) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
    (fixed Frame) Transfer.Prog.empty (delta% z.2)) s) x) p) q)

theorem agree_iff (s) (q : Firing x) :
    Agree s p q ↔ ∀ j ∈ s, p.send v j = q.send v j := by (suffices qqq0 : ∀ (capture : Frame), ∀ (x8 : Finset (Alphabet.Key (letters capture))), ∀ {x9 : Slab (Catalog.Sym
                                                            (Catalog.tokens capture.C))}, ∀ (x10 : Assign x9), ∀ (x11 : Assign x9), ∀ (x12 : Option capture.K.V), @Iff (∀ j ∈ x8, x10 j = x11 j) (∀ (j : Alphabet.Key
                                                            (letters capture)), (j ∈ x8) → @Eq (Slab.Hom x9 (temper x12 j)) (x10 j) (x11 j)) from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             let qq4 := fixed Frame
                                                             let qq7 := fixed Alphabet
                                                             let qq10 := keys (abc z)
                                                             let qq16 := HFinset qq10
                                                             let qq20 := beds z
                                                             let qq27 := firings x
                                                             have qq188 := fun (qq1 : ShelfModel.Stage) => have qq186 := (fun (qq2 : ShelfModel.Sample → Frame) (qq3 : Rep qq1 z.f qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Frame) qq4 _ z.f _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq5 :);
                                                               have qq8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq2 i)) (@Transfer.Prog.models_empty qq1) qq6 :);
                                                               have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq8 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
                                                               (Type 1)) _ qq10 _ (fun i => Alphabet.Key (letters (qq2 i))) (@Transfer.Prog.models_empty qq1) qq9 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               Finset ρ.2) _ _ qq11 :); have qq185 := (fun (qq13 : Reidx qq1) (qq14 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (qq2 (qq13.run i)))))
                                                               (qq15 : Rep qq13.stage s qq14) => have qq183 := (fun (qq17 : Reidx qq13.stage) (qq18 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq2 (qq13.run
                                                               (qq17.run i))).C))) (qq19 : Rep qq17.stage x qq18) => have qq21 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq17.run i)))
                                                               (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx (Rep.reidx qq3 qq13) qq17) :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                               (Catalog.tokens ρ.2.C))) qq20 _ x _ qq18 qq21 qq19 :); have qq23 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq22 :); have qq182 := (fun (qq24 : Reidx qq17.stage)
                                                               (qq25 : (i : ShelfModel.Sample) → Assign (qq18 (qq24.run i))) (qq26 : Rep qq24.stage p qq25) => have qq28 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq13) qq17) qq24 :);
                                                               have qq29 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq17.run (qq24.run i)))) (@Transfer.Prog.models_empty qq24.stage) qq28 :);
                                                               have qq30 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 _ x _ (fun i => qq18 (qq24.run i)) qq29
                                                               (@Rep.reidx _ qq20 _ x qq18 qq19 qq24) :); have qq31 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq30 :); have qq181 := (fun (qq32 : Reidx qq24.stage)
                                                               (qq33 : (i : ShelfModel.Sample) → Assign (qq18 (qq24.run (qq32.run i)))) (qq34 : Rep qq32.stage q qq33) => have qq179 := (fun (qq35 : Reidx qq32.stage)
                                                               (qq36 : (i : ShelfModel.Sample) → Option (qq2 (qq13.run (qq17.run (qq24.run (qq32.run (qq35.run i)))))).K.V) (qq37 : Rep qq35.stage v qq36) => have qq38 := (Rep.reidx
                                                               (@Rep.reidx _ qq16 _ s _ (@Rep.reidx _ qq16 _ s _ (@Rep.reidx _ qq16 _ s qq14 qq15 qq17) qq24) qq32) qq35 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq17.run (qq24.run (qq32.run (qq35.run i)))))) (@Transfer.Prog.models_empty qq35.stage) (@Rep.reidx _ qq4 _ z.f _
                                                               (@Rep.reidx _ qq4 _ z.f _ qq28 qq32) qq35) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) qq16 _ s _ (fun i => qq14 (qq17.run
                                                               (qq24.run (qq32.run (qq35.run i))))) qq39 qq38 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq20 _ x _ (fun i => qq18
                                                               (qq24.run (qq32.run (qq35.run i)))) qq40 (@Rep.reidx _ qq20 _ x _ (@Rep.reidx _ qq20 _ x _ (@Rep.reidx _ qq20 _ x qq18 qq19 qq24) qq32) qq35) :);
                                                               have qq42 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) qq27 _ p _ (fun i => qq25 (qq32.run (qq35.run i))) qq41 (Rep.reidx (Rep.reidx qq26 qq32) qq35) :);
                                                               have qq43 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.1.2) qq27 _ q _ (fun i => qq33 (qq35.run i)) qq42 (Rep.reidx qq34 qq35) :);
                                                               have qq44 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ j ∈ ρ.1.1.1.2, ρ.1.2 j = ρ.2 j) _ _ qq43 :); have qq172 := (fun (qq45 : Obj.El qq10) (qq46 : Reidx qq35.stage)
                                                               (qq47 : (i : ShelfModel.Sample) → Alphabet.Key (letters (qq2 (qq13.run (qq17.run (qq24.run (qq32.run (qq35.run (qq46.run i))))))))) (qq48 : Rep qq46.stage qq45 qq47) =>
                                                               have qq49 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq17.run (qq24.run (qq32.run (qq35.run (qq46.run i)))))))
                                                               (@Transfer.Prog.models_empty qq46.stage) (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ qq28 qq32) qq35) qq46) :);
                                                               have qq50 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq49 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq2
                                                               (qq13.run (qq17.run (qq24.run (qq32.run (qq35.run (qq46.run i)))))))) (@Transfer.Prog.models_empty qq46.stage) qq50 :); have qq52 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               Alphabet.Key ρ.2) _ _ qq51 :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq10 _ (fun i => Alphabet.Key (letters (qq2 (qq13.run
                                                               (qq17.run (qq24.run (qq32.run (qq35.run (qq46.run i))))))))) (@Transfer.Prog.models_empty qq46.stage) qq52 :); have qq54 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Finset ρ.2) qq16 _ s _ (fun i => qq14 (qq17.run (qq24.run (qq32.run (qq35.run (qq46.run i)))))) qq53 (@Rep.reidx _ qq16 _ s _ qq38 qq46) :);
                                                               have qq55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) qq10 _ qq45 _ qq47 qq54 qq48 :); have qq56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq55 :);
                                                               have qq106 := (fun (qq85 : ShelfModel.Stage) => have qq104 := (fun (qq86 : ShelfModel.Sample → Frame) (qq87 : Rep qq85 z.f qq86) => have qq102 := (fun (qq88 : Reidx qq85)
                                                               (qq89 : (i : ShelfModel.Sample) → Option (qq86 (qq88.run i)).K.V) (qq90 : Rep qq88.stage v qq89) => have qq91 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _
                                                               (fun i => letters (qq86 (qq88.run i))) (@Transfer.Prog.models_empty qq88.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _
                                                               (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq88.stage) (@Rep.reidx qq85 qq4 _ z.f qq86 qq87 qq88))) :); have qq92 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               Alphabet.Key ρ.2) _ _ qq91 :); have qq101 := (fun (qq93 : Reidx qq88.stage) (qq94 : (i : ShelfModel.Sample) → Alphabet.Key (letters (qq86 (qq88.run (qq93.run i)))))
                                                               (qq95 : Rep qq93.stage qq45 qq94) => have qq96 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq86 (qq88.run (qq93.run i)))
                                                               (@Transfer.Prog.models_empty qq93.stage) (Rep.reidx (Rep.reidx qq87 qq88) qq93) :); have qq97 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i =>
                                                               qq89 (qq93.run i)) qq96 (@Rep.reidx _ _ _ v qq89 qq90 qq93) :); have qq98 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key
                                                               (letters ρ.1.2)) qq10 _ qq45 _ qq94 qq97 qq95 :); have qq99 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ qq96 :);
                                                               have qq100 := (@Transfer.Prog.fits qq93.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Alphabet.Key (letters ρ.1.2)) (fun ρ => Material ρ.1.1.2) (fun ρ =>
                                                               temper ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key (letters ρ.1.2)) qq10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
                                                               (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) v) qq45) qq20 (fun i => ⟨⟨⟨PUnit.unit, qq86 (qq88.run
                                                               (qq93.run i))⟩, qq89 (qq93.run i)⟩, qq94 i⟩) qq98 qq99 :); (Transfer.doneBase qq93.stage _ qq100 :) :); (Transfer.discharge _ _ qq10 _ _ qq92 qq101 :) :);
                                                               (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType qq85 _ _ _ _ (@Transfer.Prog.models_push qq85 (PUnit.{1}) _ qq4 _ z.f _ qq86
                                                               (@Transfer.Prog.models_empty qq85) qq87)) qq102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq85 (Type 2) Frame) qq104 :) :); have qq120 := (fun
                                                               (qq57 : ShelfModel.Stage) => have qq118 := (fun (qq58 : ShelfModel.Sample → Frame) (qq59 : Rep qq57 z.f qq58) => have qq116 := (fun (qq60 : Reidx qq57)
                                                               (qq61 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq58 (qq60.run i)).C))) (qq62 : Rep qq60.stage x qq61) => have qq63 := (Transfer.Prog.models_push _
                                                               (fun ρ => Frame) qq4 _ z.f _ (fun i => qq58 (qq60.run i)) (@Transfer.Prog.models_empty qq60.stage) (Rep.reidx qq59 qq60) :); have qq64 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 _ x _ qq61 qq63 qq62 :); have qq65 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq64 :); have qq115 := (fun
                                                               (qq66 : Reidx qq60.stage) (qq67 : (i : ShelfModel.Sample) → Assign (qq61 (qq66.run i))) (qq68 : Rep qq66.stage p qq67) => have qq69 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Alphabet) qq7 _ (abc z) _ (fun i => letters (qq58 (qq60.run (qq66.run i)))) (@Transfer.Prog.models_empty qq66.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _
                                                               (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq66.stage) (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq59 qq60) qq66))) :);
                                                               have qq70 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq69 :); have qq114 := (fun (qq71 : Reidx qq66.stage) (qq72 : (i : ShelfModel.Sample) → Alphabet.Key
                                                               (letters (qq58 (qq60.run (qq66.run (qq71.run i)))))) (qq73 : Rep qq71.stage qq45 qq72) => have qq74 := (Rep.reidx (Rep.reidx (Rep.reidx qq59 qq60) qq66) qq71 :);
                                                               have qq75 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq58 (qq60.run (qq66.run (qq71.run i)))) (@Transfer.Prog.models_empty qq71.stage) qq74 :);
                                                               have qq76 := (Transfer.Prog.rep_readType _ (fun ρ => Option ρ.2.K.V) _ _ qq75 :); have qq113 := (fun (qq77 : Reidx qq71.stage) (qq78 : (i : ShelfModel.Sample) → Option (qq58
                                                               (qq60.run (qq66.run (qq71.run (qq77.run i))))).K.V) (qq79 : Rep qq77.stage v qq78) => have qq80 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq58
                                                               (qq60.run (qq66.run (qq71.run (qq77.run i))))) (@Transfer.Prog.models_empty qq77.stage) (Rep.reidx qq74 qq77) :); have qq81 := (Rep.reidx (@Rep.reidx _ qq20 _ x _
                                                               (@Rep.reidx _ qq20 _ x qq61 qq62 qq66) qq71) qq77 :); have qq82 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 _ x _ (fun i => qq61
                                                               (qq66.run (qq71.run (qq77.run i)))) qq80 qq81 :); have qq83 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) qq27 _ p _ (fun i => qq67 (qq71.run (qq77.run i))) qq82
                                                               (Rep.reidx (Rep.reidx qq68 qq71) qq77) :); have qq84 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.1.2)) qq10 _ qq45 _ (fun i => qq72 (qq77.run i)) qq83
                                                               (@Rep.reidx _ qq10 _ qq45 qq72 qq73 qq77) :); have qq107 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ qq78 qq80 qq79 :);
                                                               have qq108 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) qq10 _ qq45 _ (fun i => qq72 (qq77.run i)) qq107 (Rep.reidx qq73 qq77) :);
                                                               have qq109 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq106) _ qq108 :); have qq110 := (@Transfer.Prog.models_push qq77.stage
                                                               ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq20 (Transfer.Prog.push
                                                               ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) x) (fuel v qq45)
                                                               (fun i => ⟨⟨PUnit.unit, qq58 (qq60.run (qq66.run (qq71.run (qq77.run i))))⟩, qq61 (qq66.run (qq71.run (qq77.run i)))⟩) (fun i => temper (qq78 i) (qq72
                                                               (qq77.run i))) qq82 qq109 :); have qq111 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ qq110 :); have qq112 := (@Transfer.Prog.fits qq77.stage
                                                               ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Alphabet.Key (letters ρ.1.1.2)) (fun ρ => ρ.1.1.2.A →+ ρ.2.tag.r.Band)
                                                               (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Alphabet.Key
                                                               (letters ρ.1.1.2)) qq10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) qq27 (Transfer.Prog.push
                                                               ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) x) p) qq45)
                                                               (links x (fuel v qq45)) (fun i => ⟨⟨⟨⟨PUnit.unit, qq58 (qq60.run (qq66.run (qq71.run (qq77.run i))))⟩, qq61 (qq66.run (qq71.run (qq77.run i)))⟩, qq67 (qq71.run
                                                               (qq77.run i))⟩, qq72 (qq77.run i)⟩) qq84 qq111 :); (Transfer.doneBase qq77.stage _ qq112 :) :); (Transfer.discharge _ _ (modes z) _ _ qq76 qq113 :) :);
                                                               (Transfer.discharge _ _ qq10 _ _ qq70 qq114 :) :); (Transfer.discharge _ _ qq27 _ _ qq65 qq115 :) :); (Transfer.discharge _ _ qq20 _ _ (@Transfer.Prog.rep_readType qq57 _ _ _ _
                                                               (@Transfer.Prog.models_push qq57 (PUnit.{1}) _ qq4 _ z.f _ qq58 (@Transfer.Prog.models_empty qq57) qq59)) qq116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq57
                                                               (Type 2) Frame) qq118 :) :); have qq121 := (Rep.reidx (@Rep.reidx _ qq20 _ x _ (@Rep.reidx _ qq20 _ x _ (@Rep.reidx _ qq20 _ x qq18 qq19 qq24) qq32) qq35) qq46 :);
                                                               have qq122 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 _ x _ (fun i => qq18 (qq24.run (qq32.run (qq35.run
                                                               (qq46.run i))))) qq49 qq121 :); have qq123 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) qq27 _ p _ (fun i => qq25 (qq32.run (qq35.run (qq46.run i)))) qq122
                                                               (@Rep.reidx _ qq27 _ p _ (Rep.reidx (Rep.reidx qq26 qq32) qq35) qq46) :); have qq124 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key
                                                               (letters ρ.1.1.2)) qq10 _ qq45 _ qq47 qq123 qq48 :); have qq125 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq120) _ qq124 :); have qq167 := (fun
                                                               (qq126 : ShelfModel.Stage) => have qq165 := (fun (qq127 : ShelfModel.Sample → Frame) (qq128 : Rep qq126 z.f qq127) => have qq163 := (fun (qq129 : Reidx qq126)
                                                               (qq130 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq127 (qq129.run i)).C))) (qq131 : Rep qq129.stage x qq130) => have qq132 := (Transfer.Prog.models_push _
                                                               (fun ρ => Frame) qq4 _ z.f _ (fun i => qq127 (qq129.run i)) (@Transfer.Prog.models_empty qq129.stage) (Rep.reidx qq128 qq129) :); have qq133 := (Transfer.Prog.models_push _
                                                               (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 _ x _ qq130 qq132 qq131 :); have qq134 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq133 :);
                                                               have qq162 := (fun (qq135 : Reidx qq129.stage) (qq136 : (i : ShelfModel.Sample) → Assign (qq130 (qq135.run i))) (qq137 : Rep qq135.stage q qq136) =>
                                                               have qq138 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq127 (qq129.run (qq135.run i)))) (@Transfer.Prog.models_empty qq135.stage)
                                                               (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq135.stage)
                                                               (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq128 qq129) qq135))) :); have qq139 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq138 :); have qq161 := (fun
                                                               (qq140 : Reidx qq135.stage) (qq141 : (i : ShelfModel.Sample) → Alphabet.Key (letters (qq127 (qq129.run (qq135.run (qq140.run i)))))) (qq142 : Rep qq140.stage qq45 qq141) =>
                                                               have qq143 := (Rep.reidx (Rep.reidx (Rep.reidx qq128 qq129) qq135) qq140 :); have qq144 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq127 (qq129.run
                                                               (qq135.run (qq140.run i)))) (@Transfer.Prog.models_empty qq140.stage) qq143 :); have qq145 := (Transfer.Prog.rep_readType _ (fun ρ => Option ρ.2.K.V) _ _ qq144 :);
                                                               have qq160 := (fun (qq146 : Reidx qq140.stage) (qq147 : (i : ShelfModel.Sample) → Option (qq127 (qq129.run (qq135.run (qq140.run (qq146.run i))))).K.V)
                                                               (qq148 : Rep qq146.stage v qq147) => have qq149 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq127 (qq129.run (qq135.run (qq140.run (qq146.run i)))))
                                                               (@Transfer.Prog.models_empty qq146.stage) (Rep.reidx qq143 qq146) :); have qq150 := (Rep.reidx (@Rep.reidx _ qq20 _ x _
                                                               (@Rep.reidx _ qq20 _ x qq130 qq131 qq135) qq140) qq146 :); have qq151 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 _ x _ (fun i =>
                                                               qq130 (qq135.run (qq140.run (qq146.run i)))) qq149 qq150 :); have qq152 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) qq27 _ q _ (fun i => qq136 (qq140.run
                                                               (qq146.run i))) qq151 (Rep.reidx (Rep.reidx qq137 qq140) qq146) :); have qq153 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.1.2)) qq10 _ qq45 _ (fun i =>
                                                               qq141 (qq146.run i)) qq152 (@Rep.reidx _ qq10 _ qq45 qq141 qq142 qq146) :); have qq154 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V)
                                                               (modes z) _ v _ qq147 qq149 qq148 :); have qq155 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) qq10 _ qq45 _ (fun i => qq141 (qq146.run i)) qq154
                                                               (Rep.reidx qq142 qq146) :); have qq156 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq106) _ qq155 :); have qq157 := (@Transfer.Prog.models_push qq146.stage
                                                               ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq20 (Transfer.Prog.push
                                                               ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) x) (fuel v qq45)
                                                               (fun i => ⟨⟨PUnit.unit, qq127 (qq129.run (qq135.run (qq140.run (qq146.run i))))⟩, qq130 (qq135.run (qq140.run (qq146.run i)))⟩) (fun i => temper (qq147 i) (qq141
                                                               (qq146.run i))) qq151 qq156 :); have qq158 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ qq157 :); have qq159 := (@Transfer.Prog.fits qq146.stage
                                                               ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Alphabet.Key (letters ρ.1.1.2)) (fun ρ => ρ.1.1.2.A →+ ρ.2.tag.r.Band)
                                                               (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Alphabet.Key
                                                               (letters ρ.1.1.2)) qq10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) qq27 (Transfer.Prog.push
                                                               ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) x) q) qq45)
                                                               (links x (fuel v qq45)) (fun i => ⟨⟨⟨⟨PUnit.unit, qq127 (qq129.run (qq135.run (qq140.run (qq146.run i))))⟩, qq130 (qq135.run (qq140.run (qq146.run i)))⟩, qq136 (qq140.run
                                                               (qq146.run i))⟩, qq141 (qq146.run i)⟩) qq153 qq158 :); (Transfer.doneBase qq146.stage _ qq159 :) :); (Transfer.discharge _ _ (modes z) _ _ qq145 qq160 :) :);
                                                               (Transfer.discharge _ _ qq10 _ _ qq139 qq161 :) :); (Transfer.discharge _ _ qq27 _ _ qq134 qq162 :) :); (Transfer.discharge _ _ qq20 _ _
                                                               (@Transfer.Prog.rep_readType qq126 _ _ _ _ (@Transfer.Prog.models_push qq126 (PUnit.{1}) _ qq4 _ z.f _ qq127 (@Transfer.Prog.models_empty qq126) qq128)) qq163 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq126 (Type 2) Frame) qq165 :) :); have qq168 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) qq27 _ q _ (fun i =>
                                                               qq33 (qq35.run (qq46.run i))) qq122 (@Rep.reidx _ qq27 _ q _ (Rep.reidx qq34 qq35) qq46) :); have qq169 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key
                                                               (letters ρ.1.1.2)) qq10 _ qq45 _ qq47 qq168 qq48 :); have qq170 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq167) _ qq169 :); have qq171 := (Transfer.tr_eq _
                                                               (fun i => Slab.Hom (qq18 (qq24.run (qq32.run (qq35.run (qq46.run i))))) (temper (qq36 (qq46.run i)) (qq47 i))) (send p v qq45) (send q v qq45) _ _ qq125 qq170 :);
                                                               (Transfer.tr_arrow _ _ _ _ qq56 qq171 :) :); have qq173 := (Transfer.tr_all qq10 _ (fun j => j ∈ s → send p v j = send q v j) (fun i j => j ∈ qq14 (qq17.run (qq24.run (qq32.run
                                                               (qq35.run i)))) → qq25 (qq32.run (qq35.run i)) j = qq33 (qq35.run i) j) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq7 _ _ _ _
                                                               (@Transfer.Prog.models_empty qq35.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ qq39))) qq172 :);
                                                               have qq177 : (∀ (qq174 : ShelfModel.Sample), (∀ j ∈ qq14 (qq17.run (qq24.run (qq32.run (qq35.run qq174)))), qq25 (qq32.run (qq35.run qq174)) j = qq33
                                                                 (qq35.run qq174) j) ↔ ∀ j ∈ qq14 (qq17.run (qq24.run (qq32.run (qq35.run qq174)))), qq25 (qq32.run (qq35.run qq174)) j = qq33 (qq35.run qq174) j) := (fun
                                                               (qq174 : ShelfModel.Sample) => let qq175 := (qq24.run (qq32.run (qq35.run qq174)) :); (@qqq0 (qq2 (qq13.run (qq17.run qq175))) (qq14 (qq17.run qq175)) (qq18 qq175) (qq25
                                                               (qq32.run (qq35.run qq174))) (qq33 (qq35.run qq174)) (qq36 qq174) :) :); have qq178 := (Transfer.finish _ _ (Transfer.tr_iff (Agree s p q) _ _ _ qq44 qq173) qq177 :);
                                                               (Transfer.doneBase qq35.stage _ qq178 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                               (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ qq4 _ z.f _ qq28 qq32))) qq179 :) :); (Transfer.discharge _ _ qq27 _ _ qq31 qq181 :) :);
                                                               (Transfer.discharge _ _ qq27 _ _ qq23 qq182 :) :); (Transfer.discharge _ _ qq20 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                               (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 qq4 _ z.f qq2 qq3 qq13))) qq183 :) :); (Transfer.discharge _ _ qq16 _ _ qq12 qq185 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Frame) qq186 :)
                                                             exact Transfer.doneClose _ _ qq188); clear x p v agree_iff s q; intro capture s x p q v); rfl

theorem panel_agree {s} {p q : Firing x} (h : Agree s p q) {g}
    (l : root g ≤ s) : p.panel v g = q.panel v g := by
  (suffices qqq0 : ∀ (capture : Frame) {s : Finset (Alphabet.Key (letters capture))} {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {p q : Assign x}, (∀ j ∈ s, p j = q j) → ∀ {g : Finset (Alphabet.Claim
     (letters capture))}, (∀ ⦃i : Alphabet.Key (letters capture)⦄, i ∈ roots g → i ∈ s) → ∀ (v : Option capture.K.V), Assign.panel p v g = Assign.panel q v g from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq4 := fixed Frame
      let qq7 := fixed Alphabet
      let qq10 := keys (abc z)
      let qq16 := HFinset qq10
      let qq20 := beds z
      let qq27 := firings x
      let qq46 := claims (abc z)
      let qq52 := HFinset qq46
      have qq87 := fun (qq65 : ShelfModel.Stage) => have qq85 := (fun (qq66 : ShelfModel.Sample → Frame) (qq67 : Rep qq65 z.f qq66) => have qq68 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ qq66
        (@Transfer.Prog.models_empty qq65) qq67 :); have qq69 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq68 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq66 i))
        (@Transfer.Prog.models_empty qq65) qq69 :); have qq71 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ qq70 :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq46 _
        (fun i => Alphabet.Claim (letters (qq66 i))) (@Transfer.Prog.models_empty qq65) qq71 :); have qq73 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq72 :); have qq84 := (fun (qq74 : Reidx qq65)
        (qq75 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (qq66 (qq74.run i))))) (qq76 : Rep qq74.stage g qq75) => have qq77 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq66
        (qq74.run i))) (@Transfer.Prog.models_empty qq74.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq74.stage)
        (@Rep.reidx qq65 qq4 _ z.f qq66 qq67 qq74))) :); have qq78 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq77 :); have qq79 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq10 _
        (fun i => Alphabet.Key (letters (qq66 (qq74.run i)))) (@Transfer.Prog.models_empty qq74.stage) qq78 :); have qq80 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq79 :); have qq81 := (Transfer.Prog.models_push _
        (fun ρ => Frame) qq4 _ z.f _ (fun i => qq66 (qq74.run i)) (@Transfer.Prog.models_empty qq74.stage) (Rep.reidx qq67 qq74) :); have qq82 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim
        (letters ρ.2))) qq52 _ g _ qq75 qq81 qq76 :); have qq83 := (@Transfer.Prog.fits qq74.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Claim (letters ρ.2))) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => roots ρ.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) qq52 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) g) qq16 (fun i => ⟨⟨PUnit.unit, qq66
        (qq74.run i)⟩, qq75 i⟩) qq82 qq80 :); (Transfer.doneBase qq74.stage _ qq83 :) :); (Transfer.discharge _ _ qq52 _ _ qq73 qq84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq65 (Type 2) Frame) qq85 :)
      let qq104 := modes z
      have qq148 := fun (qq105 : ShelfModel.Stage) => have qq146 := (fun (qq106 : ShelfModel.Sample → Frame) (qq107 : Rep qq105 z.f qq106) => have qq144 := (fun (qq108 : Reidx qq105) (qq109 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
        (Catalog.tokens (qq106 (qq108.run i)).C))) (qq110 : Rep qq108.stage x qq109) => have qq111 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq106 (qq108.run i)) (@Transfer.Prog.models_empty qq108.stage)
        (Rep.reidx qq107 qq108) :); have qq112 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 _ x _ qq109 qq111 qq110 :); have qq113 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Assign ρ.2) _ _ qq112 :); have qq143 := (fun (qq114 : Reidx qq108.stage) (qq115 : (i : ShelfModel.Sample) → Assign (qq109 (qq114.run i))) (qq116 : Rep qq114.stage p qq115) => have qq141 := (fun (qq117 : Reidx qq114.stage)
        (qq118 : (i : ShelfModel.Sample) → Option (qq106 (qq108.run (qq114.run (qq117.run i)))).K.V) (qq119 : Rep qq117.stage v qq118) => have qq120 := (Rep.reidx (Rep.reidx (Rep.reidx qq107 qq108) qq114) qq117 :);
        have qq121 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq106 (qq108.run (qq114.run (qq117.run i)))) (@Transfer.Prog.models_empty qq117.stage) qq120 :); have qq122 := (Transfer.Prog.rep_read _ _ _ _ _
        (abc._proof_1 z) _ qq121 :); have qq123 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq106 (qq108.run (qq114.run (qq117.run i))))) (@Transfer.Prog.models_empty qq117.stage) qq122 :);
        have qq124 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ qq123 :); have qq125 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq46 _ (fun i => Alphabet.Claim (letters (qq106
        (qq108.run (qq114.run (qq117.run i)))))) (@Transfer.Prog.models_empty qq117.stage) qq124 :); have qq126 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq125 :); have qq140 := (fun (qq127 : Reidx qq117.stage)
        (qq128 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (qq106 (qq108.run (qq114.run (qq117.run (qq127.run i)))))))) (qq129 : Rep qq127.stage g qq128) => have qq130 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) qq4 _ z.f _ (fun i => qq106 (qq108.run (qq114.run (qq117.run (qq127.run i))))) (@Transfer.Prog.models_empty qq127.stage) (Rep.reidx qq120 qq127) :); have qq131 := (Rep.reidx (@Rep.reidx _ qq20 _ x _
        (@Rep.reidx _ qq20 _ x qq109 qq110 qq114) qq117) qq127 :); have qq132 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 _ x _ (fun i => qq109 (qq114.run (qq117.run
        (qq127.run i)))) qq130 qq131 :); have qq133 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) qq27 _ p _ (fun i => qq115 (qq117.run (qq127.run i))) qq132 (Rep.reidx (Rep.reidx qq116 qq117) qq127) :);
        have qq134 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) qq104 _ v _ (fun i => qq118 (qq127.run i)) qq133 (@Rep.reidx _ qq104 _ v qq118 qq119 qq127) :); have qq135 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Alphabet.Claim (letters ρ.1.1.1.2))) qq52 _ g _ qq128 qq134 qq129 :); have qq136 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq104 _ v _ (fun i => qq118 (qq127.run i)) qq130
        (@Rep.reidx _ qq104 _ v qq118 qq119 qq127) :); have qq137 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq20 _ x _ (fun i => qq109 (qq114.run (qq117.run (qq127.run i)))) qq136 qq131 :);
        have qq138 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq137 :); have qq139 := (@Transfer.Prog.fits qq127.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
        (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V) × Finset (Alphabet.Claim (letters ρ.1.1.1.2))) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.2) ρ.1.1.1.2.A) (fun ρ => Assign.panel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V) (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) qq52 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Option ρ.1.1.2.K.V) qq104 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C)))
        (fun ρ => Assign ρ.2) qq27 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) x) p) v) g) (songs x v)
        (fun i => ⟨⟨⟨⟨⟨PUnit.unit, qq106 (qq108.run (qq114.run (qq117.run (qq127.run i))))⟩, qq109 (qq114.run (qq117.run (qq127.run i)))⟩, qq115 (qq117.run (qq127.run i))⟩, qq118 (qq127.run i)⟩, qq128 i⟩) qq135 qq138 :);
        (Transfer.doneBase qq127.stage _ qq139 :) :); (Transfer.discharge _ _ qq52 _ _ qq126 qq140 :) :); (Transfer.discharge _ _ qq104 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq107 qq108) qq114))) qq141 :) :); (Transfer.discharge _ _ qq27 _ _ qq113 qq143 :) :); (Transfer.discharge _ _ qq20 _ _ (@Transfer.Prog.rep_readType qq105 _ _ _ _
        (@Transfer.Prog.models_push qq105 (PUnit.{1}) _ qq4 _ z.f _ qq106 (@Transfer.Prog.models_empty qq105) qq107)) qq144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq105 (Type 2) Frame) qq146 :)
      have qq201 := fun (qq158 : ShelfModel.Stage) => have qq199 := (fun (qq159 : ShelfModel.Sample → Frame) (qq160 : Rep qq158 z.f qq159) => have qq197 := (fun (qq161 : Reidx qq158) (qq162 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
        (Catalog.tokens (qq159 (qq161.run i)).C))) (qq163 : Rep qq161.stage x qq162) => have qq164 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq159 (qq161.run i)) (@Transfer.Prog.models_empty qq161.stage)
        (Rep.reidx qq160 qq161) :); have qq165 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 _ x _ qq162 qq164 qq163 :); have qq166 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Assign ρ.2) _ _ qq165 :); have qq196 := (fun (qq167 : Reidx qq161.stage) (qq168 : (i : ShelfModel.Sample) → Assign (qq162 (qq167.run i))) (qq169 : Rep qq167.stage q qq168) => have qq194 := (fun (qq170 : Reidx qq167.stage)
        (qq171 : (i : ShelfModel.Sample) → Option (qq159 (qq161.run (qq167.run (qq170.run i)))).K.V) (qq172 : Rep qq170.stage v qq171) => have qq173 := (Rep.reidx (Rep.reidx (Rep.reidx qq160 qq161) qq167) qq170 :);
        have qq174 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq159 (qq161.run (qq167.run (qq170.run i)))) (@Transfer.Prog.models_empty qq170.stage) qq173 :); have qq175 := (Transfer.Prog.rep_read _ _ _ _ _
        (abc._proof_1 z) _ qq174 :); have qq176 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq159 (qq161.run (qq167.run (qq170.run i))))) (@Transfer.Prog.models_empty qq170.stage) qq175 :);
        have qq177 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ qq176 :); have qq178 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq46 _ (fun i => Alphabet.Claim (letters (qq159
        (qq161.run (qq167.run (qq170.run i)))))) (@Transfer.Prog.models_empty qq170.stage) qq177 :); have qq179 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq178 :); have qq193 := (fun (qq180 : Reidx qq170.stage)
        (qq181 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (qq159 (qq161.run (qq167.run (qq170.run (qq180.run i)))))))) (qq182 : Rep qq180.stage g qq181) => have qq183 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) qq4 _ z.f _ (fun i => qq159 (qq161.run (qq167.run (qq170.run (qq180.run i))))) (@Transfer.Prog.models_empty qq180.stage) (Rep.reidx qq173 qq180) :); have qq184 := (Rep.reidx (@Rep.reidx _ qq20 _ x _
        (@Rep.reidx _ qq20 _ x qq162 qq163 qq167) qq170) qq180 :); have qq185 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 _ x _ (fun i => qq162 (qq167.run (qq170.run
        (qq180.run i)))) qq183 qq184 :); have qq186 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) qq27 _ q _ (fun i => qq168 (qq170.run (qq180.run i))) qq185 (Rep.reidx (Rep.reidx qq169 qq170) qq180) :);
        have qq187 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) qq104 _ v _ (fun i => qq171 (qq180.run i)) qq186 (@Rep.reidx _ qq104 _ v qq171 qq172 qq180) :); have qq188 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Alphabet.Claim (letters ρ.1.1.1.2))) qq52 _ g _ qq181 qq187 qq182 :); have qq189 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq104 _ v _ (fun i => qq171 (qq180.run i)) qq183
        (@Rep.reidx _ qq104 _ v qq171 qq172 qq180) :); have qq190 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq20 _ x _ (fun i => qq162 (qq167.run (qq170.run (qq180.run i)))) qq189 qq184 :);
        have qq191 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq190 :); have qq192 := (@Transfer.Prog.fits qq180.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
        (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V) × Finset (Alphabet.Claim (letters ρ.1.1.1.2))) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.2) ρ.1.1.1.2.A) (fun ρ => Assign.panel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Option ρ.1.1.2.K.V) (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) qq52 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Option ρ.1.1.2.K.V) qq104 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C)))
        (fun ρ => Assign ρ.2) qq27 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) x) q) v) g) (songs x v)
        (fun i => ⟨⟨⟨⟨⟨PUnit.unit, qq159 (qq161.run (qq167.run (qq170.run (qq180.run i))))⟩, qq162 (qq167.run (qq170.run (qq180.run i)))⟩, qq168 (qq170.run (qq180.run i))⟩, qq171 (qq180.run i)⟩, qq181 i⟩) qq188 qq191 :);
        (Transfer.doneBase qq180.stage _ qq192 :) :); (Transfer.discharge _ _ qq52 _ _ qq179 qq193 :) :); (Transfer.discharge _ _ qq104 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq160 qq161) qq167))) qq194 :) :); (Transfer.discharge _ _ qq27 _ _ qq166 qq196 :) :); (Transfer.discharge _ _ qq20 _ _ (@Transfer.Prog.rep_readType qq158 _ _ _ _
        (@Transfer.Prog.models_push qq158 (PUnit.{1}) _ qq4 _ z.f _ qq159 (@Transfer.Prog.models_empty qq158) qq160)) qq197 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq158 (Type 2) Frame) qq199 :)
      have qq223 := fun (qq1 : ShelfModel.Stage) => have qq221 := (fun (qq2 : ShelfModel.Sample → Frame) (qq3 : Rep qq1 z.f qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ qq2
        (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq5 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq2 i))
        (@Transfer.Prog.models_empty qq1) qq6 :); have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq8 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq10 _ (fun i =>
        Alphabet.Key (letters (qq2 i))) (@Transfer.Prog.models_empty qq1) qq9 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq11 :); have qq220 := (fun (qq13 : Reidx qq1) (qq14 : (i : ShelfModel.Sample) → Finset
        (Alphabet.Key (letters (qq2 (qq13.run i))))) (qq15 : Rep qq13.stage s qq14) => have qq218 := (fun (qq17 : Reidx qq13.stage) (qq18 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq2 (qq13.run (qq17.run i))).C)))
        (qq19 : Rep qq17.stage x qq18) => have qq21 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq17.run i))) (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx (Rep.reidx qq3 qq13) qq17) :);
        have qq22 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 _ x _ qq18 qq21 qq19 :); have qq23 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq22 :); have qq217 := (fun
        (qq24 : Reidx qq17.stage) (qq25 : (i : ShelfModel.Sample) → Assign (qq18 (qq24.run i))) (qq26 : Rep qq24.stage p qq25) => have qq28 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq13) qq17) qq24 :);
        have qq29 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq17.run (qq24.run i)))) (@Transfer.Prog.models_empty qq24.stage) qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Slab
        (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 _ x _ (fun i => qq18 (qq24.run i)) qq29 (@Rep.reidx _ qq20 _ x qq18 qq19 qq24) :); have qq31 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq30 :); have qq216 := (fun
        (qq32 : Reidx qq24.stage) (qq33 : (i : ShelfModel.Sample) → Assign (qq18 (qq24.run (qq32.run i)))) (qq34 : Rep qq32.stage q qq33) => have qq35 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run
        (qq17.run (qq24.run (qq32.run i))))) (@Transfer.Prog.models_empty qq32.stage) (Rep.reidx qq28 qq32) :); have qq36 := (Rep.reidx (@Rep.reidx _ qq16 _ s _ (@Rep.reidx _ qq16 _ s qq14 qq15 qq17) qq24) qq32 :);
        have qq37 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) qq16 _ s _ (fun i => qq14 (qq17.run (qq24.run (qq32.run i)))) qq35 qq36 :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Slab
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq20 _ x _ (fun i => qq18 (qq24.run (qq32.run i))) qq37 (@Rep.reidx _ qq20 _ x _ (@Rep.reidx _ qq20 _ x qq18 qq19 qq24) qq32) :); have qq39 := (Transfer.Prog.models_push _ (fun ρ =>
        Assign ρ.2) qq27 _ p _ (fun i => qq25 (qq32.run i)) qq38 (Rep.reidx qq26 qq32) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.1.2) qq27 _ q _ qq33 qq39 qq34 :); have qq41 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ j ∈ ρ.1.1.1.2, ρ.1.2 j = ρ.2 j) _ _ qq40 :); have qq215 := (fun (qq42 : Reidx qq32.stage) (qq43 : ∀ (i : ShelfModel.Sample), ∀ j ∈ qq14 (qq17.run (qq24.run (qq32.run (qq42.run i)))), qq25 (qq32.run (qq42.run i)) j = qq33
        (qq42.run i) j) => have qq44 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq2 (qq13.run (qq17.run (qq24.run (qq32.run (qq42.run i))))))) (@Transfer.Prog.models_empty qq42.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq42.stage) (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq28 qq32) qq42))) :);
        have qq45 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ qq44 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq46 _ (fun i => Alphabet.Claim (letters (qq2
        (qq13.run (qq17.run (qq24.run (qq32.run (qq42.run i)))))))) (@Transfer.Prog.models_empty qq42.stage) qq45 :); have qq48 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq47 :); have qq214 := (fun (qq49 : Reidx qq42.stage)
        (qq50 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (qq2 (qq13.run (qq17.run (qq24.run (qq32.run (qq42.run (qq49.run i)))))))))) (qq51 : Rep qq49.stage g qq50) => have qq53 := (Transfer.Prog.rep_read _ _ _ _ _
        (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq49.stage) (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq28 qq32) qq42) qq49)) :);
        have qq54 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq2 (qq13.run (qq17.run (qq24.run (qq32.run (qq42.run (qq49.run i)))))))) (@Transfer.Prog.models_empty qq49.stage) qq53 :);
        have qq55 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq54 :); have qq95 := (fun (qq56 : Obj.El qq10) (qq57 : Reidx qq49.stage) (qq58 : (i : ShelfModel.Sample) → Alphabet.Key (letters (qq2 (qq13.run (qq17.run
        (qq24.run (qq32.run (qq42.run (qq49.run (qq57.run i)))))))))) (qq59 : Rep qq57.stage qq56 qq58) => have qq60 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq17.run (qq24.run (qq32.run
        (qq42.run (qq49.run (qq57.run i)))))))) (@Transfer.Prog.models_empty qq57.stage) (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq28 qq32) qq42) qq49) qq57) :);
        have qq61 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq60 :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq2 (qq13.run (qq17.run (qq24.run (qq32.run (qq42.run
        (qq49.run (qq57.run i))))))))) (@Transfer.Prog.models_empty qq57.stage) qq61 :); have qq63 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq62 :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
        (GermKit.U.standard (Type 1)) _ qq10 _ (fun i => Alphabet.Key (letters (qq2 (qq13.run (qq17.run (qq24.run (qq32.run (qq42.run (qq49.run (qq57.run i)))))))))) (@Transfer.Prog.models_empty qq57.stage) qq63 :);
        have qq88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq87) _ (@Transfer.Prog.models_push _ _ _ qq52 _ g _ _ qq60 (@Rep.reidx _ qq52 _ g qq50 qq51 qq57)) :); have qq89 := (@Transfer.Prog.models_push qq57.stage
        ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) qq16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty qq10) (root g) (fun i => ⟨PUnit.unit, Alphabet.Key (letters (qq2 (qq13.run
        (qq17.run (qq24.run (qq32.run (qq42.run (qq49.run (qq57.run i)))))))))⟩) (fun i => roots (qq50 (qq57.run i))) qq64 qq88 :); have qq90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) qq10 _ qq56 _ qq58 qq89 qq59 :);
        have qq91 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq90 :); have qq92 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq16 _ s _ (fun i => qq14 (qq17.run (qq24.run (qq32.run (qq42.run (qq49.run
        (qq57.run i))))))) qq64 (@Rep.reidx _ qq16 _ s _ (@Rep.reidx _ qq16 _ s _ (@Rep.reidx _ qq16 _ s _ qq36 qq42) qq49) qq57) :); have qq93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) qq10 _ qq56 _ qq58 qq92 qq59 :);
        have qq94 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq93 :); (Transfer.tr_arrow _ _ _ _ qq91 qq94 :) :); have qq96 := (Transfer.tr_all qq10 _ (fun ⦃i⦄ => i ∈ root g → i ∈ s) (fun i ⦃i_1⦄ => i_1 ∈ roots
        (qq50 i) → i_1 ∈ qq14 (qq17.run (qq24.run (qq32.run (qq42.run (qq49.run i)))))) qq55 qq95 :); have qq151 := (Rep.reidx (@Rep.reidx _ qq20 _ x _ (@Rep.reidx _ qq20 _ x _ (@Rep.reidx _ qq20 _ x qq18 qq19 qq24) qq32) qq42) qq49 :);
        have qq213 := (fun (qq97 : Reidx qq49.stage) (qq98 : ∀ (i : ShelfModel.Sample) ⦃i_1 : Alphabet.Key (letters (qq2 (qq13.run (qq17.run (qq24.run (qq32.run (qq42.run (qq49.run (qq97.run i)))))))))⦄, i_1 ∈ roots (qq50
        (qq97.run i)) → i_1 ∈ qq14 (qq17.run (qq24.run (qq32.run (qq42.run (qq49.run (qq97.run i))))))) => have qq99 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq17.run (qq24.run (qq32.run
        (qq42.run (qq49.run (qq97.run i)))))))) (@Transfer.Prog.models_empty qq97.stage) (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq28 qq32) qq42) qq49) qq97) :);
        have qq100 := (Transfer.Prog.rep_readType _ (fun ρ => Option ρ.2.K.V) _ _ qq99 :); have qq212 := (fun (qq101 : Reidx qq97.stage) (qq102 : (i : ShelfModel.Sample) → Option (qq2 (qq13.run (qq17.run (qq24.run (qq32.run (qq42.run
        (qq49.run (qq97.run (qq101.run i))))))))).K.V) (qq103 : Rep qq101.stage v qq102) => have qq149 := (Rep.reidx (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _
        (Rep.reidx qq28 qq32) qq42) qq49) qq97) qq101 :); have qq150 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq17.run (qq24.run (qq32.run (qq42.run (qq49.run (qq97.run (qq101.run i)))))))))
        (@Transfer.Prog.models_empty qq101.stage) qq149 :); have qq152 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq20 _ x _ (fun i => qq18 (qq24.run (qq32.run (qq42.run (qq49.run (qq97.run
        (qq101.run i))))))) qq150 (Rep.reidx (Rep.reidx qq151 qq97) qq101) :); have qq153 := (Rep.reidx (@Rep.reidx _ qq27 _ p _ (@Rep.reidx _ qq27 _ p _ (@Rep.reidx _ qq27 _ p _ (Rep.reidx qq26 qq32) qq42) qq49) qq97) qq101 :);
        have qq154 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) qq27 _ p _ (fun i => qq25 (qq32.run (qq42.run (qq49.run (qq97.run (qq101.run i)))))) qq152 qq153 :); have qq155 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.1.1.2.K.V) qq104 _ v _ qq102 qq154 qq103 :); have qq156 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) qq52 _ g _ (fun i => qq50 (qq97.run (qq101.run i))) qq155
        (@Rep.reidx _ qq52 _ g _ (@Rep.reidx _ qq52 _ g qq50 qq51 qq97) qq101) :); have qq157 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq148) _ qq156 :); have qq202 := (Rep.reidx (@Rep.reidx _ qq27 _ q _
        (@Rep.reidx _ qq27 _ q _ (@Rep.reidx _ qq27 _ q qq33 qq34 qq42) qq49) qq97) qq101 :); have qq203 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) qq27 _ q _ (fun i => qq33 (qq42.run (qq49.run (qq97.run
        (qq101.run i))))) qq152 qq202 :); have qq204 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) qq104 _ v _ qq102 qq203 qq103 :); have qq205 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim
        (letters ρ.1.1.1.2))) qq52 _ g _ (fun i => qq50 (qq97.run (qq101.run i))) qq204 (@Rep.reidx _ qq52 _ g _ (@Rep.reidx _ qq52 _ g qq50 qq51 qq97) qq101) :); have qq206 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ qq201) _ qq205 :); have qq207 := (Transfer.tr_eq _ _ (panel p v g) (panel q v g) _ _ qq157 qq206 :); have qq210 := (fun (qq208 : ShelfModel.Sample) => qqq0 _ (qq43 (qq49.run (qq97.run (qq101.run qq208))))
        (qq98 (qq101.run qq208)) (qq102 qq208) :); (Transfer.doneBase qq101.stage _ (Transfer.finish _ _ qq207 qq210) :) :); (Transfer.discharge _ _ qq104 _ _ qq100 qq212 :) :); (Transfer.dischargeProof _ _ _ l _ qq96 qq213 :) :);
        (Transfer.discharge _ _ qq52 _ _ qq48 qq214 :) :); (Transfer.dischargeProof _ _ _ h _ qq41 qq215 :) :); (Transfer.discharge _ _ qq27 _ _ qq31 qq216 :) :); (Transfer.discharge _ _ qq27 _ _ qq23 qq217 :) :);
        (Transfer.discharge _ _ qq20 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 qq4 _ z.f qq2 qq3 qq13))) qq218 :) :);
        (Transfer.discharge _ _ qq16 _ _ qq12 qq220 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Frame) qq221 :)
      exact Transfer.doneClose _ _ qq223); clear x v panel_agree s p q h g l; intro capture s x p q h g l v); exact Assign.panel_agree _ _ _ _ fun j m => h j (l m)

/-- Admissible: sinks on open variables. -/
def Ok (ω : Oracle.Eye) (v : Mode z) (p : Firing x) :=
  x.Ready ∧ ∀ j, (stock z).OpenKey j → (p.send v j).Sink ω

/-- Free on `s`: admissible; source mirror; other admissible assignments
factor on `s` via sink. -/
structure Free (ω : Oracle.Eye) (v : Mode z) (s : HFinset (keys (abc z)))
    (p : Firing x) : Prop where
  mirror : x.Mirror ω
  ok : p.Ok ω v
  lifts {y : Bed z} (q : Firing y) : q.Ok ω v → ∃ f : Link y x, f.Sink ω ∧ Agree s (p.pre f) q
