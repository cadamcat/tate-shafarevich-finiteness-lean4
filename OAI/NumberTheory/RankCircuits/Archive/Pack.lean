-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Archive.Field
public import OAI.NumberTheory.RankCircuits.Archive.Actor
public import OAI.NumberTheory.RankCircuits.Leaf.Platform
public import OAI.NumberTheory.RankCircuits.Archive.Frequency

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open Igneous NSA Growth ScaleSeq Square


/-- Acting lanes with dummy EPR spectator. -/
abbrev Active (E : EC.Env) := Actor E ×ᵢ Leaf.EPR E

/-- Facade coordinate for the archimedean swap. -/
abbrev Facade (E : EC.Env) := (field E).arch

def radixCopies := hnfloor (Cloud 649999989)
def scratchCopies := hnfloor (Cloud 649999996)
abbrev addrBits := SlackN 649999997
def addrPow : ℕˢ := 2 ^ addrBits

def extraCopies (E : EC.Env) :=
  hnceil ((addrPow : ℝˢ) / (hcard (Active E) * (hcard (Facade E) : ℝˢ)))

abbrev Radix := HFin radixCopies
abbrev Scratch := HFin scratchCopies
abbrev Extra (E : EC.Env) := HFin (extraCopies E)

/-- Packed lanes for Lane. -/
abbrev Pack (E : EC.Env) := (Facade E ×ᵢ (Extra E ×ᵢ Scratch)) ×ᵢ Radix

/-- Paving address, padded to almost a power of two. -/
abbrev Addr (E : EC.Env) := Active E ×ᵢ (Facade E ×ᵢ Extra E)

variable (E : EC.Env)

theorem card_prod (A B : Obj) :
    (hcard (A ×ᵢ B) : ℝˢ) = hcard A * (hcard B : ℝˢ) := by
  (suffices q0 : ∀ (A : Type u_1) (B : Type u_2), Nat.cast (Nat.card (A × B)) = HMul.hMul (α := ℝ) (Nat.cast (Nat.card A)) (Nat.cast (Nat.card B)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (ProdObj A B))
      have q13 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard A)) (hnatCast (hcard B))
      have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q7 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 i))
        (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
        (hcard A)) _ (fun i => Nat.cast (Nat.card (q2 i))) (@Transfer.Prog.models_empty q1) q16 :); have q27 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 B q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
        (GermKit.U.standard (Type u_2)) _ B _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_2 u_1)) (GermKit.U.standard (Type
        (max u_2 u_1))) _ (ProdObj A B) _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ProdObj A B)) _ q10 :); have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (hcard (ProdObj A B)) _ (fun i => Nat.card (q2 i × q4 i)) (@Transfer.Prog.models_empty q1) q11 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ B _ q4
        (@Transfer.Prog.models_empty q1) q5 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 B) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard B) _ (fun i => Nat.card (q4 i))
        (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard B)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
        (hcard B)) _ (fun i => Nat.cast (Nat.card (q4 i))) q17 q21 :); have q23 := (Transfer.tr_eq _ _ (hnatCast (hcard (ProdObj A B))) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q12) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q22) :);
        have q25 := (fun (q24 : ShelfModel.Sample) => q0 (q2 q24) (q4 q24) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q23 q25) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q29 :)
      exact Transfer.doneClose _ _ q31); clear A B; intro A B); simp [Nat.card_prod]

theorem active_card :
    1 ≤ (hcard (Active E) : ℝˢ) ∧ (hcard (Active E) : ℝˢ) ≤ Cloud 680000000 := by
  rw [Active,card_prod,show (hcard (Leaf.EPR E) : ℝˢ) = 1 by (suffices q0 : @Eq ℝ (Nat.cast (Nat.card Unit)) 1 from (by
                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                 have q1 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Leaf.EPR E))
                                                                 have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                 have q3 := @Transfer.tr_std ShelfModel.Stage.first Type Unit
                                                                 have q4 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Leaf.EPR E) _ (fun i => Unit) q2 q3
                                                                 have q5 := Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Leaf.EPR E)) _ q4
                                                                 have q6 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Leaf.EPR E)) _ (fun i => Nat.card Unit) q2 q5
                                                                 have q7 := Transfer.tr_eq _ _ (hnatCast (hcard (Leaf.EPR E))) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q6) (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                                                                 exact Transfer.finish _ _ q7 (fun (q8 : ShelfModel.Sample) => q0))); simp, mul_one]
  exact actor_card E

instance arch_nonempty (k : NF) : Nonempty k.arch := by
  (suffices q0 : ∀ (k : StationField), Nonempty (Arch k.K) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q4 := (Transfer.tr_nonempty (NF.arch k) _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ k _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q6 := (Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0 (q2 q5)) :); (Transfer.doneBase q1 _ q6 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q7 :)
      exact Transfer.doneClose _ _ q9); clear k; intro k); unfold Arch; infer_instance

theorem arch_card :
    1 ≤ (hcard (field E).arch : ℝˢ) ∧ (hcard (field E).arch : ℝˢ) ≤ Cloud 680000000 := by
  apply Ramp.card_limits_step
  unfold Ramp.info
  rw [show (hcard (field E).arch : ℝˢ) = (field E).dg by
    (suffices q0 : ∀ (capture : EC.Job E), Eq (α := ℝ) (Nat.cast (Nat.card (Arch (Job.nf capture).K))) (Nat.cast (Module.finrank ℚ (Job.nf capture).K)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := NF.arch (field E)
        have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → EC.Job E) (q3 : Rep q1 (job E) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (field._proof_1 E) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (field E) _ (fun i => Job.nf
          (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Arch ρ.2.K) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Arch
          (Job.nf (q2 i)).K) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q4) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q4) _ (fun i =>
          Nat.card (Arch (Job.nf (q2 i)).K)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard q4)) _ q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
          (NF.dg._proof_1 (field E)) _ q7 :); have q14 := (Transfer.tr_eq _ _ (hnatCast (hcard q4)) (NF.dg (field E)) _ _ q12 q13 :); have q16 := (Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0 (q2 q15)) :);
          (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q17 :)
        exact Transfer.doneClose _ _ q19); intro capture); simp [Arch,NumberField.Embeddings.card,Nat.card_eq_fintype_card]]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := hlog (NF.dg (field E))
   let q3 := Slack 680000000
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Q 509999999
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q3 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   have q11 := fun (q9 : Tropic.Good q5 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
   let q13 := Q 200
   let q14 := Tropic.Step.zero q5
   have q16 := fun (q12 : Tropic.Good q5 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q5 true true q13) (Tropic.Op.ltNot q5 q14 q13) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q13 true q12)
   let q17 := Tropic.Op.sub q5 q2 q3
   let q18 : (Tropic.Basis q5) := { base := 41, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => q13) fun h => J ^ 8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2)
     fun h => Tropic.Step.cost q5 q13) (Tropic.fork q5 6 (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => q17))) }
   have q19 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q18 2 q13 41 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 (J ^ 8) 41 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) (J ^ 8)) q16
   let q20 := Tropic.Mag.join q5 q6 q13
   let q22 := Tropic.Step.two q5
   have q23 := Tropic.Lin.radd q5 q18 q17 (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.spot_intro q5 q18 8 q17 41 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.spot_intro q5 q18 1 q3 41 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 41 4))
     (Tropic.spot_intro q5 q18 4 q2 41 rfl rfl) (Tropic.Op.subRow q5 q2 q3)
   have q24 := Tropic.Lin.rzNeg q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))) q23
   have q36 := fun (q34 : Tropic.Good q5 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 q14 q3) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q3 true q34)
   have q41 := Tropic.Mag.rightMark q5 q20 q6 q13 (Tropic.Mag.rootMark q5 q20)
   have q42 := Tropic.spot_intro q5 q18 5 (Tropic.Step.cost q5 q13) 41 rfl rfl
   have q43 := Tropic.Mag.times q5 q18 q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Mag.marked _ _ _ _ _ q42 q41) 8
   have q47 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 2)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 4)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) 8) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 2)))) 8) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))))))) 41 rfl rfl
   have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 0 q7 41 rfl rfl)
   have q50 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q20)
   have q51 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 7 _ 41 rfl rfl) q50
   have q52 := @Nat.le_of_ble_eq_true (Nat.succ 200) 509999999 rfl
   have q53 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q6 q7) (@Iff.refl _) (Q_gap q52)
   have q54 := Tropic.spot_intro q5 q18 7 (Tropic.Step.cost q5 q6) 41 rfl rfl
   have q55 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q18 6 q6 41 rfl rfl) _ _ q54 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q5 q20)
   have q56 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q49) _ (Tropic.Mag.plus _ _ _ _ q51 _ q55)
   have q57 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))))) 41 rfl rfl
   have q58 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q7 41 rfl rfl) _ _ (Tropic.spot_intro q5 q18 6 q6 41 rfl rfl) q53 q11 _ q56 q57
   have q60 := fun (q1 : ¬q2 ≤ q3) => have q28 := (fun (q26 : ¬Tropic.Good q5 true false q17) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 q3) (@Tropic.Step.sign_cover q5 q17 q26)) :); have q29 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _
     (Tropic.spot_intro q5 q18 8 q17 41 rfl rfl) (Classical.byContradiction q28) :); have q33 := (fun (q21 : ¬Tropic.Cmp q5 q22 q3 q2) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 4 q2 41 rfl rfl) q21 :);
     have q30 := (Tropic.Lin.plus q5 q18 true q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))) q25 (Tropic.Pack.spot (Nat.pow 41 8)) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q24) _ q30 :);
     (Tropic.Lin.finish q5 q18 true q3 true (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.spot_intro q5 q18 1 q3 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8))
     (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.spot (Nat.pow 41 8)))) q31 0
     (@Tropic.checked q5 q18 _ 41 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q14 q3) (@And.left _ _ (@Slack_growth _))) :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q36 :);
     have q38 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q18 4 q2 41 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 (J ^ 8) 41 rfl rfl) (And.right (field_deg E)) q37 (Tropic.Mag.twoMark q5 q20) :);
     have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q19) _ q38 :); have q40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 41 rfl rfl))) _ q39 :);
     have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q3 41 rfl rfl) _ _ (Tropic.spot_intro q5 q18 4 q2 41 rfl rfl) (Classical.byContradiction q33) q36 (Tropic.Mag.twoMark q5 q20) :); have q45 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q5 q18 q20 _ (@Tropic.Mag.weak q5 q18 q20 q22 q13 _ (Tropic.spot_intro q5 q18 2 q13 41 rfl rfl) _ _ q42 (@Tropic.Step.cost_lb q5 q13) q16 (Tropic.Mag.twoMark q5 q20)) 8) _ q44 :);
     have q46 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q43 _ q45) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q7 41 rfl rfl) _ _
     (Tropic.spot_intro q5 q18 1 q3 41 rfl rfl) q8 q11 _ q46 q47 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q58) :)
   exact Classical.byContradiction q60)

instance : Testable (field E).arch := by
  rw [testable_iff_card]; (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Hy ℝ) := hnatCast (hcard (NF.arch (field E)))
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := Tropic.Step.one q5
                           have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                           let q9 := Cloud 680000000
                           let q10 := Cloud 1
                           let q11 := Tropic.Op.sub q5 q2 q9
                           let q12 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h => q9))
                                                              (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q10) fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => q11))) }
                           have q13 := Tropic.spot_intro q5 q12 2 (Tropic.Step.cost q5 q9) 9 rfl rfl
                           let q14 := Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q9) q10
                           have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q14)
                           have q16 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q15)
                           have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ q16
                           have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (expJ 1000000) q9 q6) (@Iff.refl _) (spire_cloud 680000000)
                           let q19 := Tropic.Step.two q5
                           have q20 := Tropic.Mag.weak q5 q12 q14 q19 q9 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) (Tropic.Step.cost q5 q9) (Tropic.Pack.spot (Nat.pow 9 2)) q13 (Tropic.Step.cost_lb q5 q9)
                             (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q5 q14)
                           have q23 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 q2 q9) (@And.right _ _ (@arch_card E))
                           have q24 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q12 8 q11 9 rfl rfl) q23
                           have q34 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                           have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl)
                           have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q12 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 q14 _ q10 (Tropic.Mag.rootMark q5 q14))
                           have q38 := @Nat.le_of_ble_eq_true (Nat.succ 1) 680000000 rfl
                           have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q10 q6) (@Iff.refl _) (Cloud_gap q38)
                           have q40 := Tropic.spot_intro q5 q12 5 (Tropic.Step.cost q5 q10) 9 rfl rfl
                           have q41 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q5 q12 4 q10 9 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q5 q14)
                           have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q36) _ (Tropic.Mag.plus _ _ _ _ q37 _ q41)
                           have q43 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                           have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q10 9 rfl rfl) q39 q8 _ q42 q43
                           have q45 := @Iff.mp _ (¬Tropic.Cmp q5 q10 horizonH q6) (Iff.refl (¬Grow q10 horizonH 1)) (And.right (And.right (Cloud_growth 1)))
                           have q46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q36) _ (@Tropic.Mag.plus q5 q12 q14 _ (@Tropic.Mag.marked q5 q12 q14 _ _ (@Tropic.spot_intro q5 q12 7 _ 9 rfl rfl)
                             (@Tropic.Mag.leftMark q5 q14 _ q9 q15)) _ (@Tropic.Mag.weak q5 q12 q14 q19 _ _ (Tropic.spot_intro q5 q12 6 horizonH 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 7 _ 9 rfl rfl) (@Tropic.Step.cost_lb q5 _)
                             (@Tropic.Step.cmp_z q5 q10 _ q6 q45) (Tropic.Mag.twoMark q5 q14)))
                           have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 horizonH 9 rfl rfl) q45 q8 _ q46 (@Tropic.checked q5 q12 _ 9 rfl rfl)
                           have q49 := fun (q1 : ¬Grow horizonH q2 1) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (NF.arch (field E)))) q27 :);
                             (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q28 :) :); have q31 := (fun (q21 : ¬Tropic.Cmp q5 q19 q2 q9) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) q21 :);
                             have q25 := (Tropic.Lin.plus q5 q12 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ _
                             (@Tropic.Lin.ofZero q5 q12 _ q2 _ (@Tropic.Lin.radd q5 q12 q11 _ (@Tropic.spot_intro q5 q12 8 q11 9 rfl rfl) q9 _ (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl)
                             (@Tropic.Op.subRow q5 q2 q9))) _ q25 :); (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 9 8))))) q26 0 (@Tropic.checked q5 q12 _ 9 rfl rfl) q29 :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) _ _
                             (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 q14) :); have q33 := (Tropic.Mag.plus _ _ _ _ q17 _
                             (Tropic.Mag.plus _ _ _ _ q20 _ q32) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) q1 q8 _ q33 q34 :);
                             have q48 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q44) q47 :); (Tropic.Mag.finish _ _ q48 :)
                           exact Classical.byContradiction q49)

private theorem natFloor (x : ℝˢ) (p : 0 ≤ x) :
    x-1 < hnfloor x ∧ (hnfloor x : ℝˢ) ≤ x := by
  (suffices q0 : ∀ (x : ℝ), 0 ≤ x → x - 1 < Nat.cast ⌊x⌋₊ ∧ Nat.cast ⌊x⌋₊ ≤ x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q13 := @hnatCast._proof_1 ℝ Real.instNatCast (hnfloor x)
      have q26 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q24 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q23 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q7.stage ℝ 1) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub x 1) _ q10 :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x - 1) _ (fun i => q2 (q7.run i) - 1) (@Transfer.Prog.models_empty q7.stage) q11 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hnfloor._proof_1 x) _ q9 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hnfloor x) _ (fun i => ⌊q2 (q7.run i)⌋₊) (@Transfer.Prog.models_empty q7.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
        (hnfloor x)) _ (fun i => Nat.cast ⌊q2 (q7.run i)⌋₊) q12 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q15) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ (hnatCast (hnfloor x)) _ (fun i => Nat.cast ⌊q2 (q7.run i)⌋₊) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ x _ (fun i => q2 (q7.run i)) q18 (Rep.reidx q3 q7) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q17 q20) (fun
        (q21 : ShelfModel.Sample) => q0 _ (q8 q21)) :); (Transfer.doneBase q7.stage _ q22 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q24 :)
      exact Transfer.doneClose _ _ q26); clear x p; intro x p)
  exact ⟨Nat.sub_one_lt_floor _, Nat.floor_le p⟩

theorem radixCopies_bounds :
    Cloud 649999989 - 1 < radixCopies ∧ (radixCopies : ℝˢ) ≤ Cloud 649999989 :=
  natFloor _ (by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := Cloud 649999989
                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                  have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.sign_cover _ _ q3)
                  have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
                  exact Classical.byContradiction q8))

theorem scratchCopies_bounds :
    Cloud 649999996 - 1 < scratchCopies ∧ (scratchCopies : ℝˢ) ≤ Cloud 649999996 :=
  natFloor _ (by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := Cloud 649999996
                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                  have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.sign_cover _ _ q3)
                  have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
                  exact Classical.byContradiction q8))

theorem addrPow_bounds :
    Cloud 649999998 ≤ (addrPow : ℝˢ) ∧ (addrPow : ℝˢ) ≤ Cloud 649999997 := by
  have h : (addrPow : ℝˢ) = hexp ((addrBits : ℝˢ)*hlog 2) := by
    unfold addrPow
    (suffices q0 : ∀ (capture : ℕ), Nat.cast (Nat.cast (nat_lit 2) ^ capture) = Real.exp (Nat.cast capture * Real.log (Nat.cast (nat_lit 2))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q5 : (Obj.El (fixed ℕ)) := 2 ^ addrBits
        let q9 := hnatCast addrBits * hlog 2
        have q10 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast addrBits) (hlog 2)
        have q24 := fun (q1 : ShelfModel.Stage) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q14 :); have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (SlackN 649999997) q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 addrBits) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
          have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 ^ q2 i) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q5) _ q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ addrBits _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast addrBits) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast addrBits) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q12 :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q13 q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => Nat.cast (q2 i) * Real.log
          (Nat.cast 2)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q16) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q9) _ q17 :); have q19 := (Transfer.tr_eq _ _ (hnatCast q5)
          (hexp q9) _ _ q8 q18 :); have q21 := (Transfer.finish _ _ q19 (fun (q20 : ShelfModel.Sample) => q0 (q2 q20)) :); (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
        exact Transfer.doneClose _ _ q24); intro capture); push_cast; rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have m {x y : ℝˢ} (p : x ≤ y) : hexp x ≤ hexp y := by (suffices q0 : ∀ {x y : ℝ}, x ≤ y → Real.exp x ≤ Real.exp y from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                              (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q21 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              ℝ) (fixed ℝ) _ y _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q20 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2
                                                              (q9.run i) ≤ q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                                              (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 x) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp x) _
                                                              (fun i => Real.exp (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q4 (q9.run i))
                                                              (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 y) _ q14 :); have q16 := (Transfer.Prog.models_push _
                                                              (fun ρ => ℝ) (fixed ℝ) _ (hexp y) _ (fun i => Real.exp (q4 (q9.run i))) q13 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :);
                                                              have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q10 q18)) :); (Transfer.doneBase q9.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ p _ q8 q20 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q23 :)
                                                            exact Transfer.doneClose _ _ q25); clear x y p; intro x y p); gcongr
  rw [h]; constructor <;> apply m
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := Slack 649999998
     let q3 : (Hy ℝ) := hnatCast addrBits
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 := hlog 2
     let q6 := q3 * q5
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     let q10 : (Obj.El (fixed ℝ)) := 1 / 2
     have q11 := Tropic.Op.scaleMul _ _ _ q10 _ _ (Tropic.Op.divRow q8 q9 2) (Tropic.Op.oneRow q8)
     let q12 := Tropic.Op.sub q8 q10 q5
     let q13 := Slack 649999997
     let q14 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.inv q8 2) (Tropic.fork q8 1 (fun h => q9) fun h => q10)) (Tropic.fork q8 3 (fun h => q12) (Tropic.fork q8 4
                                        (fun h => q5) fun h => Tropic.Op.sub q8 q2 q6))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q6) (Tropic.fork q8 7 (fun h => q2) fun h => q13)) (Tropic.fork q8 9 (fun h => q3) (Tropic.fork q8 10
       (fun h => Tropic.Step.cost q8 q2) fun h => Tropic.Op.sub q8 q3 q13))) }
     have q15 := Tropic.spot_intro q8 q14 0 (Tropic.Op.inv q8 2) 19 rfl rfl
     have q16 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q14 2 q10 19 rfl rfl) _ _ q15 _ _ q11
     have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q16 2) _ (@Tropic.Lin.rzTimes q8 q14 _ (@Tropic.Lin.radd q8 q14 q12 _ (@Tropic.spot_intro q8 q14 3 q12 19 rfl rfl) q5 _ (@Tropic.spot_intro q8 q14 4 q5 19 rfl rfl) q10 _
       (Tropic.spot_intro q8 q14 2 q10 19 rfl rfl) (@Tropic.Op.subRow q8 q10 q5)) 2)
     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) 2 1 (@Tropic.Op.scaleInv _ _ 0 1 (@Tropic.Op.castRow _ 2))) _ q17
     let q21 := Tropic.Step.two q8
     have q22 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 11 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q8 q14 8 q13 19 rfl rfl) q3 _
       (@Tropic.spot_intro q8 q14 9 q3 19 rfl rfl) (@Tropic.Op.subRow q8 q3 q13)))
     have q24 := Tropic.spot_intro q8 q14 11 (Tropic.Op.sub q8 q3 q13) 19 rfl rfl
     have q25 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q3 q13) (@SlackN_cast _))
     have q28 := fun (q20 : ¬Tropic.Cmp q8 q21 q13 q3) => have q23 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q14 9 q3 19 rfl rfl) q20 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 9))) q23 (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q24 q25) :);
       (Tropic.Lin.finish q8 q14 true q13 true (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q8 q14 8 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11))
          (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 11))))
          (Tropic.Lin.plus _ _ _ _ _ q22 _ q26) 0 (@Tropic.checked q8 q14 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q13) (@And.left _ _ (@Slack_growth _))) :)
     have q29 := @Nat.le_of_ble_eq_true (Nat.succ 649999997) 649999998 rfl
     have q30 := @Iff.mp _ (¬Tropic.Cmp q8 q2 q13 q9) (@Iff.refl _) (Slack_gap q29)
     have q31 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q30)
     have q35 := @Iff.mp _ (Tropic.Good q8 true true q12) (Tropic.Op.leSub q8 q10 q5) (@And.left _ _ hlog_two)
     have q36 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q14 3 q12 19 rfl rfl) q35
     have q37 := Tropic.Lin.times q8 q14 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q36 2
     have q40 := fun (q32 : ¬Tropic.Cmp q8 q21 q9 q5) => have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q14 4 q5 19 rfl rfl) q32 :); have q34 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 4))) q33 2 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q18) _ (Tropic.Lin.plus _ _ _ _ _ q34 _ q37) :);
       (Tropic.Lin.finish q8 q14 true q9 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q8 q14 1 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 19 0)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2)))
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) 2))) q38 0 (@Tropic.checked q8 q14 _ 19 rfl rfl)
          (Tropic.Step.pos_one q8) :)
     have q43 := fun (q41 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q41)
     have q44 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q43
     have q47 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 5 _ 19 rfl rfl) q6 _ (Tropic.spot_intro q8 q14 6 q6 19 rfl rfl) q2 _
       (@Tropic.spot_intro q8 q14 7 q2 19 rfl rfl) (@Tropic.Op.subRow q8 q2 q6)))
     have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q14 1 q9 19 rfl rfl)
     have q50 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q49) 2
     have q51 := Tropic.Mag.ofUnit _ _ q2 _ (@Tropic.Mag.negUnit q8 q14 _ (@Tropic.Mag.ofMul q8 q14 q3 _ (Tropic.spot_intro q8 q14 9 q3 19 rfl rfl) q5 _ (Tropic.spot_intro q8 q14 4 q5 19 rfl rfl) q6 _
       (Tropic.spot_intro q8 q14 6 q6 19 rfl rfl) rfl (@Tropic.Step.prod_nz q8 q3 q5 q6 rfl q31 q44)))
     have q52 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q14 10 _ 19 rfl rfl) (Tropic.Mag.rootMark q8 q2)
     have q53 := Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q51 _ q52)
     have q56 := fun (q54 : Tropic.Good q8 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q8 true true q2) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q2) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q8 q2 true q54)
     have q57 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q8 q14 7 q2 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q14 10 _ 19 rfl rfl) (Tropic.Step.cost_lb q8 q2) q56 (Tropic.Mag.twoMark q8 q2)
     have q58 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q14 8 q13 19 rfl rfl) _ _ (Tropic.spot_intro q8 q14 9 q3 19 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q8 q2)
     have q61 := fun (q48 : Tropic.Cmp q8 q21 q6 q2) => have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q58) _ (@Tropic.Mag.plus q8 q14 q2 _ (@Tropic.Mag.weak q8 q14 q2 q21 q9 _
       (Tropic.spot_intro q8 q14 1 q9 19 rfl rfl) q5 _ (Tropic.spot_intro q8 q14 4 q5 19 rfl rfl) (Classical.byContradiction q40) q43 (Tropic.Mag.twoMark q8 q2)) _ (@Tropic.Mag.weak q8 q14 q2 q21 q6 _
       (Tropic.spot_intro q8 q14 6 q6 19 rfl rfl) q2 _ (Tropic.spot_intro q8 q14 7 q2 19 rfl rfl) q48 (@Tropic.Step.prod_nz q8 q3 q5 q6 rfl q31 q44) (Tropic.Mag.twoMark q8 q2))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q14 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q8 q14 8 q13 19 rfl rfl) q30 q43 _ (Tropic.Mag.plus _ _ _ _ q53 _ q59) (@Tropic.checked q8 q14 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :)
     have q62 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q14 7 q2 19 rfl rfl) q61
     have q76 := fun (q1 : ¬q2 ≤ q6) => have q65 := (fun (q63 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q2 q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q2 q6) (@Tropic.Step.sign_cover q8 _ q63)) :);
       have q66 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q8 q14 5 _ 19 rfl rfl) (Classical.byContradiction q65) :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q62
       (Tropic.Pack.spot (Nat.pow 19 5)) q66 :); have q69 := (fun (q46 : ¬Tropic.Good q8 true true q6) => Tropic.Lin.finish q8 q14 true q6 true (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q8 q14 6 q6 19 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 7))) (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q67) 0 (@Tropic.checked q8 q14 _ 19 rfl rfl) q46 :); have q71 := (fun (q19 : Tropic.Good q8 true false q5) =>
       have q45 := (Tropic.Step.prod_sign q8 q3 q5 q6 rfl false false (trop_hnatCast (SlackN 649999997)) q19 :); have q70 := (Tropic.Step.sign_zero _ _ q45 (Classical.byContradiction q69) :);
       (Tropic.Step.prod_nz q8 q3 q5 q6 rfl q31 q44 q70 :) :); have q72 := (Tropic.Lin.ofGood _ _ true q9 true _ _ (Tropic.spot_intro q8 q14 4 q5 19 rfl rfl) (Tropic.Step.sign_cover _ _ q71) :); have q73 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q72 2 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q18) _ (Tropic.Lin.plus _ _ _ _ _ q73 _ q37) :);
       (Tropic.Lin.finish q8 q14 true q9 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 19 0)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2)))
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) 2))) q74 0 (@Tropic.checked q8 q14 _ 19 rfl rfl)
          (Tropic.Step.pos_one q8) :)
     exact Classical.byContradiction q76)
  · rw [SlackN_cast]
    exact mul_le_of_le_one_right (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := Slack 649999997
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Slack_growth _))
                                        (Tropic.Step.sign_cover _ _ q3)
                                      have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
                                      exact Classical.byContradiction q8)) hlog_two.2

theorem addrExact :
    (addrPow : ℝˢ) ≤ (hcard (Addr E) : ℝˢ) ∧
    (hcard (Addr E) : ℝˢ) ≤ addrPow + hcard (Active E)*(hcard (Facade E) : ℝˢ) := by
  rw [Addr,card_prod,card_prod (Facade E),←mul_assoc,hcard_hFin]
  have p := active_card E; have q := arch_card E; have f := addrPow_bounds
  suffices ∀ x y : ℝˢ, 0 ≤ x → 0 < y →
      x ≤ y * hnceil (x/y) ∧ y * hnceil (x/y) ≤ x+y
    from this (addrPow : ℝˢ) _ (by (set_option backward.isDefEq.respectTransparency false in
                                    have qq2 := fun (qq1 : @Not (@LE.le (Obj.El (fixed ℝ)) _ 0 (hnatCast addrPow))) => qq1 (trop_hnatCast addrPow)
                                    exact Classical.byContradiction qq2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                               let qq2 : (Hy ℝ) := hnatCast (hcard (Active E))
                                                                               let qq3 : (Hy ℝ) := hnatCast (hcard (Facade E))
                                                                               let qq4 := qq2 * qq3
                                                                               have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                               let qq7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                                                               let qq9 := Tropic.Step.one qq7
                                                                               let qq10 := Tropic.Op.sub qq7 qq9 qq2
                                                                               let qq11 := Tropic.Op.sub qq7 qq9 qq3
                                                                               let qq12 : (Tropic.Basis qq7) := { base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq10) fun h => qq2) (Tropic.fork qq7 2 (fun h => qq9)
                                                                                 (Tropic.fork qq7 3 (fun h => qq11) fun h => qq3)) }
                                                                               have qq14 := @Iff.mp (@LE.le (Hy ℝ) _ 1 (hnatCast (hcard (NF.arch (field E))))) (Tropic.Good qq7 true true qq11) (Tropic.Op.leSub qq7 qq9 qq3) (@And.left _ _ q)
                                                                               have qq15 := Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq7 qq12 3 qq11 7 rfl rfl) qq14
                                                                               have qq19 := fun (qq8 : Tropic.Good qq7 false false qq3) => have qq13 := (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq7 qq12 4 qq3 7 rfl rfl)
                                                                                 (Tropic.Step.of_zero qq7 qq3 true qq8) :); have qq16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) qq13 (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 7 3))) qq15 :); have qq17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 _ _ _ _ (@Tropic.Lin.radd qq7 _ _ _
                                                                                 (@Tropic.spot_intro qq7 _ 3 _ 7 rfl rfl) qq3 _ (@Tropic.spot_intro qq7 _ 4 qq3 7 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 2 _ 7 rfl rfl)
                                                                                 (@Tropic.Op.subRow qq7 _ qq3))) _ qq16 :); (Tropic.Lin.finish qq7 qq12 true qq9 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro qq7 _ 2 _ 7 rfl rfl)
                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
                                                                                                                               (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                               (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) qq17 0
                                                                                                                               (@Tropic.checked qq7 qq12 _ 7 rfl rfl) (Tropic.Step.pos_one qq7) :)
                                                                               have qq20 := Tropic.Step.prod_sign qq7 qq2 qq3 qq4 rfl false false (trop_hnatCast (hcard (Active E))) (trop_hnatCast (hcard (NF.arch (field E))))
                                                                               have qq29 := @Iff.mp (1 ≤ qq2) (Tropic.Good qq7 true true qq10) (Tropic.Op.leSub qq7 qq9 qq2) (@And.left _ _ p)
                                                                               have qq30 := Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq7 qq12 0 qq10 7 rfl rfl) qq29
                                                                               have qq32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq12 0 qq10 7 rfl rfl) _ _ (Tropic.spot_intro qq7 qq12 1 qq2 7 rfl rfl) _ _
                                                                                 (Tropic.spot_intro qq7 qq12 2 qq9 7 rfl rfl) (Tropic.Op.subRow qq7 qq9 qq2)
                                                                               have qq35 := fun (qq1 : ¬0 < qq4) => have qq23 := (fun (qq21 : ¬Tropic.Good qq7 true true qq4) => qq1 (@Iff.mpr _ _ (@Tropic.Op.ltNot qq7 _ qq4) qq21) :);
                                                                                 have qq24 := (Tropic.Step.sign_zero _ _ qq20 (Classical.byContradiction qq23) :); have qq26 := (fun (qq5 : ¬Tropic.Good qq7 false false qq2) =>
                                                                                 Tropic.Step.prod_nz qq7 qq2 qq3 qq4 rfl qq5 qq19 qq24 :); have qq27 := (Tropic.Step.of_zero qq7 qq2 true (Classical.byContradiction qq26) :);
                                                                                 have qq28 := (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq7 qq12 1 qq2 7 rfl rfl) qq27 :); have qq31 := (Tropic.Lin.plus qq7 qq12 true qq9
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) qq30 :); have qq33 := (Tropic.Lin.plus _ _ _ _ _
                                                                                 (Tropic.Lin.ofZero _ _ true qq9 _ qq32) _ qq31 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ qq33 0
                                                                                                                                       (@Tropic.checked qq7 qq12 _ 7 rfl rfl) (Tropic.Step.pos_one qq7) :)
                                                                               exact Classical.byContradiction qq35))
  (suffices qqq0 : ∀ (x y : ℝ), 0 ≤ x → 0 < y → x ≤ y * Nat.cast (R := ℝ) ⌈x / y⌉₊ ∧ y * Nat.cast (R := ℝ) ⌈x / y⌉₊ ≤ x + y from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq2 := fixed ℝ
      have qq35 := fun (qq1 : Obj.El qq2) (qq3 : Reidx ShelfModel.Stage.first) (qq4 : ShelfModel.Sample → ℝ) (qq5 : Rep qq3.stage qq1 qq4) =>
        have qq33 : (∀ (qq6 : Obj.El qq2), ∀ (qq7 : Reidx qq3.stage), ∀ (qq8 : ShelfModel.Sample → ℝ), (Rep qq7.stage qq6 qq8) → @Transfer.Tr qq7.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd)
          (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) qq2 (Transfer.Prog.push Unit (fun ρ => ℝ) qq2 Transfer.Prog.empty 0) qq1) → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd < ρ.snd) (Transfer.Prog.push
          ((_ : Unit) × ℝ) (fun ρ => ℝ) qq2 (Transfer.Prog.push Unit (fun ρ => ℝ) qq2 Transfer.Prog.empty 0) qq6) → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ)
          (fun ρ => ℝ) qq2 (Transfer.Prog.push Unit (fun ρ => ℝ) qq2 Transfer.Prog.empty qq1) (qq6 * hnatCast (α := ℝ) (hnceil (qq1 / qq6)))) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd)
          (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) qq2 (Transfer.Prog.push Unit (fun ρ => ℝ) qq2 Transfer.Prog.empty (qq6 * hnatCast (α := ℝ) (hnceil (qq1 / qq6)))) (qq1 + qq6))) (fun (i : ShelfModel.Sample) => (@LE.le ℝ _
          (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), 0⟩, qq4 (qq7.run i)⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), 0⟩, qq4 (qq7.run i)⟩))) → (@LT.lt ℝ _ (@Sigma.snd Unit (fun ρ => ℝ)
          (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), 0⟩, qq8 i⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), 0⟩, qq8 i⟩))) → @And (@LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), qq4
          (qq7.run i)⟩, qq8 i * Nat.cast (R := ℝ) ⌈qq4 (qq7.run i) / qq8 i⌉₊⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), qq4 (qq7.run i)⟩, qq8 i * Nat.cast (R := ℝ) ⌈qq4 (qq7.run i) / qq8 i⌉₊⟩))) (@LE.le ℝ _ (@Sigma.snd Unit
          (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), qq8 i * Nat.cast (R := ℝ) ⌈qq4 (qq7.run i) / qq8 i⌉₊⟩, qq4 (qq7.run i) + qq8 i⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), qq8 i * Nat.cast (R := ℝ) ⌈qq4
          (qq7.run i) / qq8 i⌉₊⟩, qq4 (qq7.run i) + qq8 i⟩))))) := (fun (qq6 : Obj.El qq2) (qq7 : Reidx qq3.stage) (qq8 : ShelfModel.Sample → ℝ) (qq9 : Rep qq7.stage qq6 qq8) => have qq10 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) qq2 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq7.stage) (@Transfer.tr_std qq7.stage ℝ 0) :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ qq1 _ (fun i => qq4 (qq7.run i)) qq10 (Rep.reidx qq5 qq7) :);
        have qq12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ qq1 _ (fun i => qq4 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage)
        (Rep.reidx qq5 qq7) :); let qq14 := (hnatCast (α := ℝ) (hnceil (qq1 / qq6)) :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ qq6 _ qq8 (@Transfer.Prog.models_empty qq7.stage) qq9 :);
        have qq16 := (@hnatCast._proof_1 ℝ Real.instNatCast (hnceil (qq1 / qq6)) :); have qq17 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv qq1 qq6 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) qq2 _ qq6 _ qq8 qq13 qq9 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ (qq1 / qq6) _ (fun i => qq4 (qq7.run i) / qq8 i) (@Transfer.Prog.models_empty qq7.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq17 _ qq18) :);
        have qq20 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 (qq1 / qq6)) _ qq19 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hnceil (qq1 / qq6)) _ (fun i => ⌈qq4 (qq7.run i) / qq8 i⌉₊)
        (@Transfer.Prog.models_empty qq7.stage) qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ qq14 _ (fun i => Nat.cast (R := ℝ) ⌈qq4 (qq7.run i) / qq8 i⌉₊) qq15 (Transfer.Prog.rep_read _ _ _ _ _ qq16 _ qq21) :);
        have qq23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul qq6 qq14) _ qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ (qq6 * qq14) _ (fun i => qq8 i * Nat.cast (R := ℝ) ⌈qq4
        (qq7.run i) / qq8 i⌉₊) qq13 qq23 :); have qq25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq24 :); have qq26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd qq1 qq6) _ qq18 :);
        have qq27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ (qq6 * qq14) _ (fun i => qq8 i * Nat.cast (R := ℝ) ⌈qq4 (qq7.run i) / qq8 i⌉₊) (@Transfer.Prog.models_empty qq7.stage) qq23 :); have qq28 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) qq2 _ (qq1 + qq6) _ (fun i => qq4 (qq7.run i) + qq8 i) qq27 qq26 :); have qq29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) qq2 _ qq6 _ qq8 qq10 qq9 :); have qq31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq30 :); have qq32 := (Transfer.tr_arrow _ _ _ _ qq31 (Transfer.tr_and _ _ _ _ qq25 qq29) :);
        (Transfer.tr_arrow _ _ _ _ qq12 qq32 :) :); (Transfer.tr_all _ _ (fun y => 0 ≤ qq1 → 0 < y → qq1 ≤ y * hnatCast (α := ℝ) (hnceil (qq1 / y)) ∧ y * hnatCast (α := ℝ) (hnceil (qq1 / y)) ≤ qq1 + y) (fun i y =>
                                                       0 ≤ qq4 i → 0 < y → qq4 i ≤ y * Nat.cast (R := ℝ) ⌈qq4 i / y⌉₊ ∧ y * Nat.cast (R := ℝ) ⌈qq4 i / y⌉₊ ≤ qq4 i + y) (@Transfer.tr_std qq3.stage Type ℝ) qq33 :)
      have qq36 := Transfer.tr_all _ _ (fun x => ∀ (y : Obj.El qq2), 0 ≤ x → 0 < y → x ≤ y * hnatCast (α := ℝ) (hnceil (x / y)) ∧ y * hnatCast (α := ℝ) (hnceil (x / y)) ≤ x + y) (fun i x => ∀ (y : ℝ), 0 ≤ x → 0 < y → x ≤ y * Nat.cast
        (R := ℝ) ⌈x / y⌉₊ ∧ y * Nat.cast (R := ℝ) ⌈x / y⌉₊ ≤ x + y) (@Transfer.tr_std ShelfModel.Stage.first Type ℝ) qq35
      exact Transfer.finish _ _ qq36 (fun (qq37 : ShelfModel.Sample) => qqq0)))
  intro x y p q
  exact ⟨(div_le_iff₀' q).mp (Nat.le_ceil _), (le_div_iff₀' q).mp (by
    rw [add_div, div_self q.ne']
    exact (Nat.ceil_lt_add_one (by positivity)).le)⟩

theorem extraCopies_bounds :
    0 < (extraCopies E : ℝˢ) ∧ (extraCopies E : ℝˢ) ≤ Cloud 649999996 := by
  have e := addrExact E
  rw [Addr,card_prod,card_prod (Facade E),hcard_hFin] at e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (extraCopies E)
   let q3 := Cloud 649999996
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 : (Hy ℝ) := hnatCast addrPow
   let q7 : (Hy ℝ) := hnatCast (hcard (Active E))
   let q8 := hnatCast (hcard (Facade E)) * q2
   let q9 := q7 * q8
   let q10 := Tropic.Op.sub q5 q6 q9
   let q11 := Cloud 649999998
   let q12 := Tropic.Op.sub q5 q11 q6
   let q13 := Tropic.Op.sub q5 q2 q3
   let q14 := Tropic.Step.one q5
   let q15 : (Hy ℝ) := hnatCast (hcard (NF.arch (field E)))
   let q16 := Tropic.Op.sub q5 q14 q15
   let q17 := Tropic.Op.sub q5 q14 q7
   let q18 := q7 * hnatCast (hcard (Facade E))
   let q19 := Cloud 649999997
   let q20 := Tropic.Op.sub q5 q9 (q6 + q18)
   let q21 := Tropic.Op.sub q5 q6 q19
   let q22 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q9) (Tropic.fork q5 2 (fun h => q6) (Tropic.fork q5 3 (fun h => q12) fun h => q11)))
                                      (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q13) fun h => q3) (Tropic.fork q5 7 (fun h => q2) (Tropic.fork q5 8 (fun h => q16) fun h => q15)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10
     (fun h => q14) fun h => q17) (Tropic.fork q5 12 (fun h => q7) (Tropic.fork q5 13 (fun h => q8) fun h => q18))) (Tropic.fork q5 17 (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q11) (Tropic.fork q5 16 (fun h => q19) fun h =>
     Tropic.Step.cost q5 q19)) (Tropic.fork q5 18 (fun h => q6 + q18) (Tropic.fork q5 19 (fun h => q20) fun h => q21)))) }
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q22 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q9 25 rfl rfl) _ _ (Tropic.spot_intro q5 q22 2 q6 25 rfl rfl) (Tropic.Op.subRow q5 q6 q9)
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q22 3 q12 25 rfl rfl) _ _ (Tropic.spot_intro q5 q22 2 q6 25 rfl rfl) _ _ (Tropic.spot_intro q5 q22 4 q11 25 rfl rfl) (Tropic.Op.subRow q5 q11 q6)
   have q25 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   have q28 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q13 _ (@Tropic.spot_intro q5 q22 5 q13 25 rfl rfl) q3 _ (Tropic.spot_intro q5 q22 6 q3 25 rfl rfl) q2 _
     (@Tropic.spot_intro q5 q22 7 q2 25 rfl rfl) (@Tropic.Op.subRow q5 q2 q3)))
   let q30 := Tropic.Step.two q5
   have q33 := fun (q31 : Tropic.Good q5 false false q14) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q31)
   have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q22 10 q14 25 rfl rfl)
   have q35 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q34) 3
   have q38 := @Iff.mp (1 ≤ q15) (Tropic.Good q5 true true q16) (Tropic.Op.leSub q5 q14 q15) (@And.left _ _ (@arch_card E))
   have q39 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q22 8 q16 25 rfl rfl) q38
   have q43 := fun (q36 : ¬Tropic.Cmp q5 q30 q14 q15) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 9 q15 25 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 9))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ q14 _ (@Tropic.Lin.radd q5 q22 q16 _
     (@Tropic.spot_intro q5 q22 8 q16 25 rfl rfl) q15 _ (Tropic.spot_intro q5 q22 9 q15 25 rfl rfl) q14 _ (Tropic.spot_intro q5 q22 10 q14 25 rfl rfl) (@Tropic.Op.subRow q5 q14 q15))) _ q40 :);
     (Tropic.Lin.finish q5 q22 true q14 true (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q5 q22 10 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
        (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) q41 0
        (@Tropic.checked q5 q22 _ 25 rfl rfl) (Tropic.Step.pos_one q5) :)
   have q44 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q33
   have q45 := @Nat.le_of_ble_eq_true (Nat.succ 649999996) 649999997 rfl
   have q46 := @Iff.mp _ (¬Tropic.Cmp q5 q19 q3 q14) (@Iff.refl _) (Cloud_gap q45)
   have q52 := @Iff.mp (1 ≤ q7) (Tropic.Good q5 true true q17) (Tropic.Op.leSub q5 q14 q7) (@And.left _ _ (@active_card E))
   have q53 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q22 11 q17 25 rfl rfl) q52
   have q57 := fun (q50 : ¬Tropic.Cmp q5 q30 q14 q7) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 12 q7 25 rfl rfl) q50 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 12))) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ q14 _ (@Tropic.Lin.radd q5 q22 q17 _
     (@Tropic.spot_intro q5 q22 11 q17 25 rfl rfl) q7 _ (Tropic.spot_intro q5 q22 12 q7 25 rfl rfl) q14 _ (Tropic.spot_intro q5 q22 10 q14 25 rfl rfl) (@Tropic.Op.subRow q5 q14 q7))) _ q54 :);
     (Tropic.Lin.finish q5 q22 true q14 true (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q5 q22 10 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot
        (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) q55 0
        (@Tropic.checked q5 q22 _ 25 rfl rfl) (Tropic.Step.pos_one q5) :)
   have q58 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q33
   have q62 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q22 17 _ 25 rfl rfl) (Tropic.Mag.rootMark q5 q19)
   have q63 := @Nat.le_of_ble_eq_true (Nat.succ 649999997) 649999998 rfl
   have q64 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q19 q14) (@Iff.refl _) (Cloud_gap q63)
   have q65 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q22 16 q19 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 17 _ 25 rfl rfl) (Tropic.Step.cost_lb q5 q19) (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.twoMark q5 q19)
   have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q22 q6 _ (Tropic.spot_intro q5 q22 2 q6 25 rfl rfl) q18 _ (@Tropic.spot_intro q5 q22 14 q18 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 18 _ 25 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus q5 q22 _ (@Tropic.Lin.radd q5 q22 q20 _ (@Tropic.spot_intro q5 q22 19 q20 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 18 _ 25 rfl rfl) q9 _ (Tropic.spot_intro q5 q22 1 q9 25 rfl rfl) (@Tropic.Op.subRow q5 q9 _)) _
     (@Tropic.Lin.rzNeg q5 q22 _ q24))
   have q73 := Tropic.Mag.ofUnit _ _ q19 _ q34
   have q80 := @Iff.mp _ (Tropic.Good q5 true true q20) (@Tropic.Op.leSub q5 q9 _) (@And.right _ _ e)
   have q81 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q22 19 q20 25 rfl rfl) q80
   have q85 := @Nat.le_of_ble_eq_true (Nat.succ 649999998) 680000000 rfl
   have q86 := @Iff.mp _ (¬Tropic.Cmp q5 (Cloud 680000000) q11 q14) (@Iff.refl _) (Cloud_gap q85)
   have q87 := Tropic.spot_intro q5 q22 15 (Tropic.Step.cost q5 q11) 25 rfl rfl
   have q88 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q19 q11)
   have q89 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q22 4 q11 25 rfl rfl) _ _ q87 (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q86) q88
   have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q22 _ q19 _ (@Tropic.spot_intro q5 q22 17 _ 25 rfl rfl) (@Tropic.Mag.leftMark q5 _ q19 q11 (@Tropic.Mag.rootMark q5 _))) _ (@Tropic.Mag.weak q5 q22 _ q30 q19 _
     (Tropic.spot_intro q5 q22 16 q19 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 17 _ 25 rfl rfl) (Tropic.Step.cost_lb q5 q19) (Tropic.Step.cmp_z _ _ _ _ q64) q88)
   have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ q34) _ q93
   have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 10 q14 25 rfl rfl) _ _ (Tropic.spot_intro q5 q22 16 q19 25 rfl rfl) q64 q33 _ q94 (@Tropic.checked q5 q22 _ 25 rfl rfl)
   have q103 := Tropic.Step.prod_sign q5 q15 q2 q8 rfl false false (trop_hnatCast (hcard (Facade E))) (trop_hnatCast (extraCopies E))
   have q104 := Tropic.Step.prod_sign q5 q7 q8 q9 rfl false false (trop_hnatCast (hcard (Active E))) q103
   have q111 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q5 q22 _ q24 _ (@Tropic.Lin.radd q5 q22 q21 _ (@Tropic.spot_intro q5 q22 20 q21 25 rfl rfl) q19 _ (Tropic.spot_intro q5 q22 16 q19 25 rfl rfl) q6 _
     (Tropic.spot_intro q5 q22 2 q6 25 rfl rfl) (@Tropic.Op.subRow q5 q6 q19)))
   have q114 := fun (q112 : ¬Tropic.Good q5 true false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q11) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.sign_cover _ _ q112)
   have q115 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q22 4 q11 25 rfl rfl) (Classical.byContradiction q114)
   have q116 := Tropic.Lin.plus _ _ _ _ _ q111 (Tropic.Pack.spot (Nat.pow 25 4)) q115
   have q118 := @Iff.mp _ (Tropic.Good q5 true true q21) (Tropic.Op.leSub q5 q6 q19) (@And.right _ _ addrPow_bounds)
   have q119 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q22 20 q21 25 rfl rfl) q118
   have q131 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 25 10)) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 16)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 10))))))))) 25 rfl rfl
   have q133 := fun (q29 : Tropic.Cmp q5 q30 q3 q2) => have q47 := (Tropic.Step.cmp_link _ _ _ _ q29 (Tropic.Step.cmp_z _ _ _ _ q46) :); have q48 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q22 9 q15 25 rfl rfl) _ _
     (Tropic.spot_intro q5 q22 7 q2 25 rfl rfl) _ _ (Tropic.spot_intro q5 q22 13 q8 25 rfl rfl) rfl (Tropic.Step.prod_nz q5 q15 q2 q8 rfl q44 q47) :); have q49 := (Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q48) :);
     have q59 := (Tropic.Step.prod_nz q5 q7 q8 q9 rfl q58 (Tropic.Step.prod_nz q5 q15 q2 q8 rfl q44 q47) :); have q60 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q22 12 q7 25 rfl rfl) _ _
     (Tropic.spot_intro q5 q22 13 q8 25 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q9 25 rfl rfl) rfl q59 :); have q61 := (Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q60) :); have q66 := (Tropic.Mag.plus _ _ _ _ q61 _
     (Tropic.Mag.plus _ _ _ _ q62 _ q65) :); have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q49) _ q66 :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 6 q3 25 rfl rfl) _ _
     (Tropic.spot_intro q5 q22 7 q2 25 rfl rfl) q29 (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q5 q19) :); have q74 := (Tropic.Mag.plus _ _ _ _ q49 _ q61 :); have q77 := (fun (q71 : Tropic.Cmp q5 q30 q9 q18) =>
     have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 q19 _ (@Tropic.Mag.ofMul q5 q22 q7 _ (Tropic.spot_intro q5 q22 12 q7 25 rfl rfl) q15 _ (Tropic.spot_intro q5 q22 9 q15 25 rfl rfl) q18 _
     (Tropic.spot_intro q5 q22 14 q18 25 rfl rfl) rfl (@Tropic.Step.prod_nz q5 q7 q15 q18 rfl q58 q44))) _ (@Tropic.Mag.plus q5 q22 q19 _ q68 _ (@Tropic.Mag.weak q5 q22 q19 q30 q9 _ (Tropic.spot_intro q5 q22 1 q9 25 rfl rfl) q18 _
     (Tropic.spot_intro q5 q22 14 q18 25 rfl rfl) q71 q59 (Tropic.Mag.twoMark q5 q19))) :); have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q73 _ q74) _ q72 :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q22 10 q14 25 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q3 25 rfl rfl) q46 q33 _ q75 (@Tropic.checked q5 q22 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q5 q22 14 q18 25 rfl rfl) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q70) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) q78 :); have q83 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 q22 _ _ (Tropic.Mag.negUnit _ _ _ q60)) _ (@Tropic.Mag.marked q5 q22 _ q11 _ (@Tropic.spot_intro q5 q22 15 _ 25 rfl rfl) (@Tropic.Mag.rightMark q5 _ q19 q11 (@Tropic.Mag.rootMark q5 _))) :);
     have q84 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.times q5 q22 _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ q34) 3) _ (@Tropic.Mag.ofUnit q5 q22 _ _ (Tropic.Mag.negUnit _ _ _ q48))) _ q83 :);
     have q90 := (Tropic.Mag.plus _ _ _ _ q89 _ (@Tropic.Mag.weak q5 q22 _ q30 q3 _ (Tropic.spot_intro q5 q22 6 q3 25 rfl rfl) q2 _ (Tropic.spot_intro q5 q22 7 q2 25 rfl rfl) q29 (Tropic.Step.cmp_z _ _ _ _ q46) q88) :); have q97 := (fun
     (q82 : Tropic.Cmp q5 q30 q9 q11) => have q91 := (Tropic.Mag.plus _ _ _ _ q90 _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ q30 q9 _ (Tropic.spot_intro q5 q22 1 q9 25 rfl rfl) q11 _
     (Tropic.spot_intro q5 q22 4 q11 25 rfl rfl) q82 q59 q88) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ q30 q14 _ (Tropic.spot_intro q5 q22 10 q14 25 rfl rfl) q15 _ (Tropic.spot_intro q5 q22 9 q15 25 rfl rfl)
     (Classical.byContradiction q43) q33 q88) _ (@Tropic.Mag.weak q5 q22 _ q30 q14 _ (Tropic.spot_intro q5 q22 10 q14 25 rfl rfl) q7 _ (Tropic.spot_intro q5 q22 12 q7 25 rfl rfl) (Classical.byContradiction q57) q33 q88))) :);
     have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 10 q14 25 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q3 25 rfl rfl) q46 q33 _ (Tropic.Mag.plus _ _ _ _ q84 _ q91) (@Tropic.checked q5 q22 _ 25 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q92 q95) :) :); have q98 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 4 q11 25 rfl rfl) q97 :); have q106 := (fun (q102 : Tropic.Good q5 true true q9) =>
     Tropic.Step.prod_nz q5 q7 q8 q9 rfl q58 (Tropic.Step.prod_nz q5 q15 q2 q8 rfl q44 q47) (Tropic.Step.sign_zero _ _ q104 q102) :); have q108 := (fun (q69 : ¬Tropic.Cmp q5 q30 q9 q12) =>
     have q99 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q22 3 q12 25 rfl rfl) q69 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q98 (Tropic.Pack.spot
     (Nat.pow 25 3)) q99 :); have q101 := (Tropic.Lin.plus q5 q22 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))) q81 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.spot
     (Nat.pow 25 3))) q100 :); (Tropic.Lin.finish q5 q22 true q9 true (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q5 q22 1 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot
     (Nat.pow 25 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))
     (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q101) 0 (@Tropic.checked q5 q22 _ 25 rfl rfl) q106 :) :); have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q9 25 rfl rfl) _ _
     (Tropic.spot_intro q5 q22 3 q12 25 rfl rfl) (Classical.byContradiction q108) q59 (Tropic.Mag.twoMark q5 q19) :); have q124 := (fun (q121 : Tropic.Good q5 true false q12) => have q122 := (Tropic.Step.sign_zero _ _ q121 (@Iff.mp _ _
     (@Tropic.Op.leSub q5 q11 q6) (@And.left _ _ addrPow_bounds)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q59 q122 :) :); have q126 := (fun (q110 : ¬Tropic.Cmp q5 q30 q12 q19) =>
     have q117 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 16 q19 25 rfl rfl) q110 :); have q120 := (Tropic.Lin.plus q5 q22 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) q117 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 20))) q119 :); (Tropic.Lin.finish q5 q22 true q12 false (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q5 q22 3 q12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 20)) (Tropic.Pack.spot
     (Nat.pow 25 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20)))))
     (Tropic.Lin.plus _ _ _ _ _ q116 _ q120) 0 (@Tropic.checked q5 q22 _ 25 rfl rfl) q124 :) :); have q127 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q59 :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q22 3 q12 25 rfl rfl) _ _ (Tropic.spot_intro q5 q22 16 q19 25 rfl rfl) (Classical.byContradiction q126) q127 (Tropic.Mag.twoMark q5 q19) :); have q129 := (Tropic.Mag.plus _ _ _ _ q128 _
     (@Tropic.Mag.plus q5 q22 q19 _ (@Tropic.Mag.weak q5 q22 q19 q30 q14 _ (Tropic.spot_intro q5 q22 10 q14 25 rfl rfl) q15 _ (Tropic.spot_intro q5 q22 9 q15 25 rfl rfl) (Classical.byContradiction q43) q33 (Tropic.Mag.twoMark q5 q19)) _
     (@Tropic.Mag.weak q5 q22 q19 q30 q14 _ (Tropic.spot_intro q5 q22 10 q14 25 rfl rfl) q7 _ (Tropic.spot_intro q5 q22 12 q7 25 rfl rfl) (Classical.byContradiction q57) q33 (Tropic.Mag.twoMark q5 q19))) :);
     have q130 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q68 _ q109) _ q129 :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 10 q14 25 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q3 25 rfl rfl) q46 q33 _
     (Tropic.Mag.plus _ _ _ _ q67 _ q130) q131 :); (Tropic.Mag.finish _ _ q132 :)
   have q134 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 7 q2 25 rfl rfl) q133
   have q138 := fun (q27 : ¬Tropic.Promo q5 false q3 q13) => have q135 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 5 q13 25 rfl rfl) q27 :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 7))) q134 (Tropic.Pack.spot (Nat.pow 25 5)) q135 :); (Tropic.Lin.finish q5 q22 true q3 true (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q5 q22 6 q3 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q136) 0 (@Tropic.checked q5 q22 _ 25 rfl rfl)
                                                                         (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q3) (@And.left _ _ (@Cloud_growth _))) :)
   have q139 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q138)
   have q140 := @Iff.mpr _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 q2 q3) (Tropic.Step.sign_cover _ _ q139)
   have q147 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q6 q9) (@And.left _ _ e)
   have q148 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q22 0 q10 25 rfl rfl) q147
   have q149 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q11 q6) (@And.left _ _ addrPow_bounds)
   have q150 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q22 3 q12 25 rfl rfl) q149
   have q151 := Tropic.Lin.plus q5 q22 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q148 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q150
   have q153 := fun (q1 : ¬(0 < q2 ∧ q2 ≤ q3)) => have q142 := (fun (q26 : ¬Tropic.Good q5 true true q2) => have q141 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ q2) q26) q140 :); (q1 q141 :) :);
     have q143 := (Tropic.Step.prod_sign q5 q15 q2 q8 rfl false true (trop_hnatCast (hcard (Facade E))) (Classical.byContradiction q142) :); have q144 := (Tropic.Step.prod_sign q5 q7 q8 q9 rfl false true (trop_hnatCast (hcard
     (Active E))) q143 :); have q145 := (Tropic.Lin.ofGood _ _ _ q11 true _ _ (Tropic.spot_intro q5 q22 1 q9 25 rfl rfl) q144 :); have q146 := (Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) q145 :);
     (Tropic.Lin.finish q5 q22 true q11 true (Tropic.Pack.spot (Nat.pow 25 4)) (@Tropic.spot_intro _ _ 4 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))))
        (Tropic.Lin.plus _ _ _ _ _ q146 _ q151) 0 (@Tropic.checked q5 q22 _ 25 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q11) (@And.left _ _ (@Cloud_growth _))) :)
   exact Classical.byContradiction q153)

private theorem fin_ne {n : ℕˢ} (h : 0 < (n : ℝˢ)) : Nonempty (HFin n) := by
  (suffices q0 : ∀ {x3 : ℕ}, (@LT.lt ℝ _ 0 (Nat.cast x3)) → Nonempty (Fin x3) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q18 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q16 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q5 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q15 := (fun (q9 : Reidx q1)
        (q10 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q9.run i)))) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
        (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q14 := (Transfer.finish _ _ (Transfer.tr_nonempty (HFin n) _ q12) (fun (q13 : ShelfModel.Sample) => q0 (q10 q13)) :);
        (Transfer.doneBase q9.stage _ q14 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
      exact Transfer.doneClose _ _ q18); clear n h; intro n h)
  exact Fin.pos_iff_nonempty.mp (by exact_mod_cast h)

private theorem fin_test {n : ℕˢ} (h : (n : ℝˢ) ≼ₐ[horizonH] 1) :
    Testable (HFin n) := by rwa [testable_iff_card,hcard_hFin]

instance : Nonempty Radix := fin_ne (by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 : (Hy ℝ) := hnatCast radixCopies
                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                         let q6 := Tropic.Step.one q5
                                         have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                         let q10 := Cloud 649999989
                                         let q11 := q10 - 1
                                         let q12 := Tropic.Op.sub q5 q2 q11
                                         let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q10) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h => q12) fun h => q2)) }
                                         have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 2 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q10 11 rfl rfl)
                                           (Tropic.Op.subRow q5 q10 q6)
                                         have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl)
                                           (Tropic.Op.subRow q5 q2 q11)
                                         have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                         have q24 := fun (q22 : ¬Tropic.Good q5 true false q12) => Iff.mp (Tropic.Op.ltNot q5 q11 q2) (@And.left _ _ radixCopies_bounds) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 q11)
                                           (@Tropic.Step.sign_cover q5 q12 q22))
                                         have q25 := Tropic.Lin.ofGood q5 q13 true q10 false q12 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q13 3 q12 11 rfl rfl) (Classical.byContradiction q24)
                                         have q29 := @Iff.mp _ (¬Tropic.Cmp q5 (expJ 1000000) q10 q6) (@Iff.refl _) (spire_cloud 649999989)
                                         have q31 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                         have q33 := fun (q1 : ¬0 < q2) => have q20 := (fun (q19 : ¬Tropic.Good q5 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ q2) q19) :); have q21 := (Tropic.Lin.ofGood q5 q13 true q10 true q2
                                           (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl) (Classical.byContradiction q20) :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 11 4))) q21 (Tropic.Pack.spot (Nat.pow 11 3)) q25 :); have q28 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q10 q6) => have q17 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                           (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) q9 :); have q18 := (Tropic.Lin.plus q5 q13 true q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                           (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                           (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Lin.ofZero _ _ true q10 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q17 :);
                                           (Tropic.Lin.finish q5 q13 true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q26) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) (@Iff.mp _ _
                                           (@Tropic.Op.ltNot q5 _ q10) (@And.left _ _ (@Cloud_growth _))) :) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q10 11 rfl rfl) _ _
                                           (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q5 (expJ 1000000)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q10 11 rfl rfl) q29 q8 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
                                         exact Classical.byContradiction q33))
instance : Nonempty Scratch := fin_ne (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Hy ℝ) := hnatCast scratchCopies
                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                           let q6 := Tropic.Step.one q5
                                           have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                           let q10 := Cloud 649999996
                                           let q11 := q10 - 1
                                           let q12 := Tropic.Op.sub q5 q2 q11
                                           let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q10) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h => q12) fun h => q2)) }
                                           have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 2 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q10 11 rfl rfl)
                                             (Tropic.Op.subRow q5 q10 q6)
                                           have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl)
                                             (Tropic.Op.subRow q5 q2 q11)
                                           have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                           have q24 := fun (q22 : ¬Tropic.Good q5 true false q12) => Iff.mp (Tropic.Op.ltNot q5 q11 q2) (@And.left _ _ scratchCopies_bounds) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 q11)
                                             (@Tropic.Step.sign_cover q5 q12 q22))
                                           have q25 := Tropic.Lin.ofGood q5 q13 true q10 false q12 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q13 3 q12 11 rfl rfl) (Classical.byContradiction q24)
                                           have q29 := @Iff.mp _ (¬Tropic.Cmp q5 (expJ 1000000) q10 q6) (@Iff.refl _) (spire_cloud 649999996)
                                           have q31 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                           have q33 := fun (q1 : ¬0 < q2) => have q20 := (fun (q19 : ¬Tropic.Good q5 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ q2) q19) :);
                                             have q21 := (Tropic.Lin.ofGood q5 q13 true q10 true q2 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl) (Classical.byContradiction q20) :);
                                             have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q21 (Tropic.Pack.spot (Nat.pow 11 3)) q25 :); have q28 := (fun (q9 : ¬Tropic.Cmp q5
                                             (Tropic.Step.two q5) q10 q6) => have q17 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) q9 :); have q18 := (Tropic.Lin.plus q5 q13 true q10
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))
                                             (Tropic.Lin.ofZero _ _ true q10 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q17 :); (Tropic.Lin.finish q5 q13 true q10 true (Tropic.Pack.spot (Nat.pow 11 1))
                                             (@Tropic.spot_intro q5 _ 1 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                             (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                             (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q26) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q10) (@And.left _ _
                                             (@Cloud_growth _))) :) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) (Classical.byContradiction q28)
                                             (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q5 (expJ 1000000)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _
                                             (Tropic.spot_intro q5 q13 1 q10 11 rfl rfl) q29 q8 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
                                           exact Classical.byContradiction q33))
instance : Nonempty (Extra E) := fin_ne (by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := fun (q1 : @Not (@LT.lt (Hy ℝ) _ 0 (hnatCast (extraCopies E)))) => q1 (@And.left _ _ (@extraCopies_bounds E))
                                             exact Classical.byContradiction q2))
instance : Testable Radix := fin_test (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Hy ℝ) := hnatCast radixCopies
                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                           let q6 := Tropic.Step.one q5
                                           have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                           let q9 := Cloud 649999989
                                           let q10 := Cloud 1
                                           let q11 := Tropic.Op.sub q5 q2 q9
                                           let q12 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h => q9))
                                                                              (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q10) fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                                             Tropic.Step.cost q5 horizonH) fun h => q11))) }
                                           have q13 := Tropic.spot_intro q5 q12 2 (Tropic.Step.cost q5 q9) 9 rfl rfl
                                           let q14 := Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q9) q10
                                           have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q14)
                                           have q16 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q15)
                                           have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ q16
                                           have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (expJ 1000000) q9 q6) (@Iff.refl _) (spire_cloud 649999989)
                                           let q19 := Tropic.Step.two q5
                                           have q20 := Tropic.Mag.weak q5 q12 q14 q19 q9 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) (Tropic.Step.cost q5 q9) (Tropic.Pack.spot (Nat.pow 9 2)) q13
                                             (Tropic.Step.cost_lb q5 q9) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q5 q14)
                                           have q23 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 q2 q9) (@And.right _ _ radixCopies_bounds)
                                           have q24 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q12 8 q11 9 rfl rfl) q23
                                           have q34 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                           have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl)
                                           have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q12 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 q14 _ q10 (Tropic.Mag.rootMark q5 q14))
                                           have q38 := @Nat.le_of_ble_eq_true (Nat.succ 1) 649999989 rfl
                                           have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q10 q6) (@Iff.refl _) (Cloud_gap q38)
                                           have q40 := Tropic.spot_intro q5 q12 5 (Tropic.Step.cost q5 q10) 9 rfl rfl
                                           have q41 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q5 q12 4 q10 9 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q5 q14)
                                           have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q36) _ (Tropic.Mag.plus _ _ _ _ q37 _ q41)
                                           have q43 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9 4))))))) 9 rfl rfl
                                           have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q10 9 rfl rfl) q39 q8 _ q42 q43
                                           have q45 := @Iff.mp _ (¬Tropic.Cmp q5 q10 horizonH q6) (Iff.refl (¬Grow q10 horizonH 1)) (And.right (And.right (Cloud_growth 1)))
                                           have q46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q36) _ (@Tropic.Mag.plus q5 q12 q14 _ (@Tropic.Mag.marked q5 q12 q14 _ _ (@Tropic.spot_intro q5 q12 7 _ 9 rfl rfl)
                                             (@Tropic.Mag.leftMark q5 q14 _ q9 q15)) _ (@Tropic.Mag.weak q5 q12 q14 q19 _ _ (Tropic.spot_intro q5 q12 6 horizonH 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 7 _ 9 rfl rfl)
                                             (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 q10 _ q6 q45) (Tropic.Mag.twoMark q5 q14)))
                                           have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 horizonH 9 rfl rfl) q45 q8 _ q46 (@Tropic.checked q5 q12 _ 9 rfl rfl)
                                           have q49 := fun (q1 : ¬Grow horizonH q2 1) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast radixCopies) q27 :);
                                             (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q28 :) :); have q31 := (fun (q21 : ¬Tropic.Cmp q5 q19 q2 q9) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                             (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) q21 :); have q25 := (Tropic.Lin.plus q5 q12 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q22 (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9 8))) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q2 _ (@Tropic.Lin.radd q5 q12 q11 _ (@Tropic.spot_intro q5 q12 8 q11 9 rfl rfl) q9 _
                                             (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q9))) _ q25 :); (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot
                                             (Nat.pow 9 1)) (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) q26 0
                                             (@Tropic.checked q5 q12 _ 9 rfl rfl) q29 :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl)
                                             (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 q14) :); have q33 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q20 _ q32) :);
                                             have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) q1 q8 _ q33 q34 :); have q48 := (Tropic.Mag.joinOut _ _ _ _
                                             (Tropic.Mag.joinOut _ _ _ _ q35 q44) q47 :); (Tropic.Mag.finish _ _ q48 :)
                                           exact Classical.byContradiction q49))
instance : Testable Scratch := fin_test (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 : (Hy ℝ) := hnatCast scratchCopies
                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                             let q6 := Tropic.Step.one q5
                                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                             let q9 := Cloud 649999996
                                             let q10 := Cloud 1
                                             let q11 := Tropic.Op.sub q5 q2 q9
                                             let q12 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h =>
                                                                                q9)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q10) fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                                               Tropic.Step.cost q5 horizonH) fun h => q11))) }
                                             have q13 := Tropic.spot_intro q5 q12 2 (Tropic.Step.cost q5 q9) 9 rfl rfl
                                             let q14 := Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q9) q10
                                             have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q14)
                                             have q16 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q15)
                                             have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ q16
                                             have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (expJ 1000000) q9 q6) (@Iff.refl _) (spire_cloud 649999996)
                                             let q19 := Tropic.Step.two q5
                                             have q20 := Tropic.Mag.weak q5 q12 q14 q19 q9 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) (Tropic.Step.cost q5 q9) (Tropic.Pack.spot (Nat.pow 9 2)) q13
                                               (Tropic.Step.cost_lb q5 q9) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q5 q14)
                                             have q23 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 q2 q9) (@And.right _ _ scratchCopies_bounds)
                                             have q24 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q12 8 q11 9 rfl rfl) q23
                                             have q34 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                             have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl)
                                             have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q12 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 q14 _ q10 (Tropic.Mag.rootMark q5 q14))
                                             have q38 := @Nat.le_of_ble_eq_true (Nat.succ 1) 649999996 rfl
                                             have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q10 q6) (@Iff.refl _) (Cloud_gap q38)
                                             have q40 := Tropic.spot_intro q5 q12 5 (Tropic.Step.cost q5 q10) 9 rfl rfl
                                             have q41 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q5 q12 4 q10 9 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q5 q14)
                                             have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q36) _ (Tropic.Mag.plus _ _ _ _ q37 _ q41)
                                             have q43 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 9 4))))))) 9 rfl rfl
                                             have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q10 9 rfl rfl) q39 q8 _ q42 q43
                                             have q45 := @Iff.mp _ (¬Tropic.Cmp q5 q10 horizonH q6) (Iff.refl (¬Grow q10 horizonH 1)) (And.right (And.right (Cloud_growth 1)))
                                             have q46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q36) _ (@Tropic.Mag.plus q5 q12 q14 _ (@Tropic.Mag.marked q5 q12 q14 _ _ (@Tropic.spot_intro q5 q12 7 _ 9 rfl rfl)
                                               (@Tropic.Mag.leftMark q5 q14 _ q9 q15)) _ (@Tropic.Mag.weak q5 q12 q14 q19 _ _ (Tropic.spot_intro q5 q12 6 horizonH 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 7 _ 9 rfl rfl)
                                               (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 q10 _ q6 q45) (Tropic.Mag.twoMark q5 q14)))
                                             have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 horizonH 9 rfl rfl) q45 q8 _ q46 (@Tropic.checked q5 q12 _ 9 rfl rfl)
                                             have q49 := fun (q1 : ¬Grow horizonH q2 1) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast scratchCopies) q27 :);
                                               (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q28 :) :); have q31 := (fun (q21 : ¬Tropic.Cmp q5 q19 q2 q9) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) q21 :); have q25 := (Tropic.Lin.plus q5 q12 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q22 (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 9 8))) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q2 _ (@Tropic.Lin.radd q5 q12 q11 _ (@Tropic.spot_intro q5 q12 8 q11 9 rfl rfl) q9 _
                                               (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q9))) _ q25 :); (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot
                                               (Nat.pow 9 1)) (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 3)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) q26 0
                                               (@Tropic.checked q5 q12 _ 9 rfl rfl) q29 :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl)
                                               (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 q14) :); have q33 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q20 _ q32) :);
                                               have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) q1 q8 _ q33 q34 :); have q48 := (Tropic.Mag.joinOut _ _ _ _
                                               (Tropic.Mag.joinOut _ _ _ _ q35 q44) q47 :); (Tropic.Mag.finish _ _ q48 :)
                                             exact Classical.byContradiction q49))
instance : Testable (Extra E) := fin_test (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 : (Hy ℝ) := hnatCast (extraCopies E)
                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                               let q6 := Tropic.Step.one q5
                                               have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                               let q9 := Cloud 649999996
                                               let q10 := Cloud 1
                                               let q11 := Tropic.Op.sub q5 q2 q9
                                               let q12 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h =>
                                                                                  q9)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q10) fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                                                 Tropic.Step.cost q5 horizonH) fun h => q11))) }
                                               have q13 := Tropic.spot_intro q5 q12 2 (Tropic.Step.cost q5 q9) 9 rfl rfl
                                               let q14 := Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q9) q10
                                               have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q14)
                                               have q16 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q15)
                                               have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ q16
                                               have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (expJ 1000000) q9 q6) (@Iff.refl _) (spire_cloud 649999996)
                                               let q19 := Tropic.Step.two q5
                                               have q20 := Tropic.Mag.weak q5 q12 q14 q19 q9 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) (Tropic.Step.cost q5 q9) (Tropic.Pack.spot (Nat.pow 9 2)) q13
                                                 (Tropic.Step.cost_lb q5 q9) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q5 q14)
                                               have q23 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 q2 q9) (@And.right _ _ (@extraCopies_bounds E))
                                               have q24 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q12 8 q11 9 rfl rfl) q23
                                               have q28 := fun (q21 : ¬Tropic.Cmp q5 q19 q2 q9) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) q21 :);
                                                 have q25 := (Tropic.Lin.plus q5 q12 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) q24 :);
                                                 have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q2 _ (@Tropic.Lin.radd q5 q12 q11 _ (@Tropic.spot_intro q5 q12 8 q11 9 rfl rfl) q9 _
                                                 (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q9))) _ q25 :);
                                                 (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) q26 0 (@Tropic.checked q5 q12 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q2) (@And.left _ _ (@extraCopies_bounds E))) :)
                                               have q31 := fun (q29 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@extraCopies_bounds E))
                                                 (Tropic.Step.of_zero q5 q2 true q29)
                                               have q32 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q9 9 rfl rfl) (Classical.byContradiction q28) q31 (Tropic.Mag.twoMark q5 q14)
                                               have q33 := Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q20 _ q32)
                                               have q34 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                               have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl)
                                               have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q12 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 q14 _ q10 (Tropic.Mag.rootMark q5 q14))
                                               have q38 := @Nat.le_of_ble_eq_true (Nat.succ 1) 649999996 rfl
                                               have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q10 q6) (@Iff.refl _) (Cloud_gap q38)
                                               have q40 := Tropic.spot_intro q5 q12 5 (Tropic.Step.cost q5 q10) 9 rfl rfl
                                               have q41 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q5 q12 4 q10 9 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q5 q14)
                                               have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q36) _ (Tropic.Mag.plus _ _ _ _ q37 _ q41)
                                               have q43 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 9 4))))))) 9 rfl rfl
                                               have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q10 9 rfl rfl) q39 q8 _ q42 q43
                                               have q45 := @Iff.mp _ (¬Tropic.Cmp q5 q10 horizonH q6) (Iff.refl (¬Grow q10 horizonH 1)) (And.right (And.right (Cloud_growth 1)))
                                               have q46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q36) _ (@Tropic.Mag.plus q5 q12 q14 _ (@Tropic.Mag.marked q5 q12 q14 _ _ (@Tropic.spot_intro q5 q12 7 _ 9 rfl rfl)
                                                 (@Tropic.Mag.leftMark q5 q14 _ q9 q15)) _ (@Tropic.Mag.weak q5 q12 q14 q19 _ _ (Tropic.spot_intro q5 q12 6 horizonH 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 7 _ 9 rfl rfl)
                                                 (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 q10 _ q6 q45) (Tropic.Mag.twoMark q5 q14)))
                                               have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 horizonH 9 rfl rfl) q45 q8 _ q46 (@Tropic.checked q5 q12 _ 9 rfl rfl)
                                               have q49 := fun (q1 : ¬Grow horizonH q2 1) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _
                                                 (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) q1 q8 _ q33 q34 :); have q48 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q44) q47 :); (Tropic.Mag.finish _ _ q48 :)
                                               exact Classical.byContradiction q49))

set_option synthInstance.maxSize 4096 in
example : Testable (Active E ×ᵢ Pack E) := inferInstance

theorem pack_card :
    0 < (hcard (Pack E) : ℝˢ) ∧ (hcard (Pack E) : ℝˢ) ≤ Cloud 649999988 := by
  rw [Pack,card_prod,card_prod,card_prod,hcard_hFin,hcard_hFin,hcard_hFin]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hcard (Facade E))
   let q3 : (Hy ℝ) := hnatCast (extraCopies E)
   let q4 : (Hy ℝ) := hnatCast scratchCopies
   let q5 := q3 * q4
   let q6 := q2 * q5
   let q7 : (Hy ℝ) := hnatCast radixCopies
   let q8 := q6 * q7
   let q9 := Cloud 649999988
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.one q12
   have q15 := fun (q10 : Tropic.Good q12 false false q13) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
   let q17 := Tropic.Step.two q12
   let q18 := Cloud 649999989
   let q19 := q18 - 1
   let q20 := Tropic.Op.sub q12 q13 q2
   let q21 := Cloud 649999996
   let q22 := Tropic.Op.sub q12 q4 (q21 - 1)
   let q23 := Tropic.Op.sub q12 q4 q21
   let q24 := Tropic.Op.sub q12 q8 q9
   let q25 := Cloud 680000000
   let q26 := Tropic.Op.sub q12 q2 q25
   let q27 := Tropic.Op.sub q12 q3 q21
   let q28 := Tropic.Op.sub q12 q7 q18
   let q29 : (Tropic.Basis q12) := { base := 35, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q13) (Tropic.fork q12 1 (fun h => q18) fun h => q19)) (Tropic.fork q12 3 (fun h =>
                                       Tropic.Op.sub q12 q7 q19) (Tropic.fork q12 4 (fun h => q7) fun h => q20))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q2) (Tropic.fork q12 7 (fun h => q21 - 1) fun h => q21)) (Tropic.fork q12 9
                                       (fun h => q22) (Tropic.fork q12 10 (fun h => q4) fun h => q23)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12 (fun h => q24) (Tropic.fork q12 13 (fun h => q9) fun h => q8))
     (Tropic.fork q12 15 (fun h => q26) (Tropic.fork q12 16 (fun h => q25) fun h => q27))) (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q3) (Tropic.fork q12 19 (fun h => q28) fun h => q5)) (Tropic.fork q12 22 (Tropic.fork q12 21
     (fun h => q6) fun h => Tropic.Step.cost q12 q18) (Tropic.fork q12 23 (fun h => Tropic.Step.cost q12 q21) fun h => Tropic.Step.cost q12 q25)))) }
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q29 2 q19 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 1 q18 35 rfl rfl) (Tropic.Op.subRow q12 q18 q13)
   have q31 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q12 q29 _ _ (@Tropic.spot_intro q12 q29 3 _ 35 rfl rfl) q19 _ (Tropic.spot_intro q12 q29 2 q19 35 rfl rfl) q7 _ (@Tropic.spot_intro q12 q29 4 q7 35 rfl rfl)
     (@Tropic.Op.subRow q12 q7 q19))
   have q32 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q31)
   have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q29 11 q23 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 10 q4 35 rfl rfl) (Tropic.Op.subRow q12 q4 q21)
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q29 _ (@Tropic.Lin.radd q12 q29 q22 _ (Tropic.spot_intro q12 q29 9 q22 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 7 _ 35 rfl rfl) q4 _
     (@Tropic.spot_intro q12 q29 10 q4 35 rfl rfl) (@Tropic.Op.subRow q12 q4 _))) _ q37
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q29 _ (@Tropic.Lin.radd q12 q29 q20 _ (@Tropic.spot_intro q12 q29 5 q20 35 rfl rfl) q2 _ (@Tropic.spot_intro q12 q29 6 q2 35 rfl rfl) q13 _
     (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl) (@Tropic.Op.subRow q12 q13 q2)) _ (@Tropic.Lin.radd q12 q29 _ _ (@Tropic.spot_intro q12 q29 7 _ 35 rfl rfl) q13 _ (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl) q21 _
     (@Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) (@Tropic.Op.subRow q12 q21 q13))) _ q38
   have q42 := @Iff.mp (@LE.le (Hy ℝ) _ 1 (hnatCast (hcard (NF.arch (field E))))) (Tropic.Good q12 true true q20) (Tropic.Op.leSub q12 q13 q2) (@And.left _ _ (@arch_card E))
   have q43 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q12 q29 5 q20 35 rfl rfl) q42
   have q44 := @Iff.mp _ (Tropic.Good q12 true true q23) (Tropic.Op.leSub q12 q4 q21) (@And.right _ _ scratchCopies_bounds)
   have q45 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q12 q29 11 q23 35 rfl rfl) q44
   have q46 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q45
   have q49 := fun (q47 : Tropic.Good q12 true true q22) => Iff.mp (Tropic.Op.ltNot q12 (q21 - 1) q4) (@And.left _ _ scratchCopies_bounds) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q4 _) q47)
   have q51 := fun (q36 : Tropic.Good q12 false false q2) => have q40 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q12 q29 6 q2 35 rfl rfl) (Tropic.Step.of_zero q12 q2 true q36) :); have q41 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q22 _ q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q40 :);
     (Tropic.Lin.finish q12 q29 true q22 true (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.spot_intro q12 q29 9 q22 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 0)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 35 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q46) 0 (@Tropic.checked q12 q29 _ 35 rfl rfl) q49 :)
   have q54 := fun (q52 : Tropic.Good q12 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q12 true true q3) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q3) (@And.left _ _ (@extraCopies_bounds E)) (Tropic.Step.of_zero q12 q3 true q52)
   have q58 := @Nat.le_of_ble_eq_true (Nat.succ 649999996) 680000000 rfl
   have q59 := @Iff.mp _ (¬Tropic.Cmp q12 q25 q21 q13) (@Iff.refl _) (Cloud_gap q58)
   have q62 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzPlus q12 q29 _ (@Tropic.Lin.radd q12 q29 _ _ (@Tropic.spot_intro q12 q29 7 _ 35 rfl rfl) q13 _ (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl) q21 _
     (Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) (@Tropic.Op.subRow q12 q21 q13)) _ q38)
   have q66 := fun (q64 : ¬Tropic.Good q12 true false q22) => Iff.mp (Tropic.Op.ltNot q12 (q21 - 1) q4) (@And.left _ _ scratchCopies_bounds) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q4 _) (@Tropic.Step.sign_cover q12 q22 q64))
   have q67 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q12 q29 9 q22 35 rfl rfl) (Classical.byContradiction q66)
   have q76 := Tropic.checked q12 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))))) 35 rfl rfl
   have q78 := fun (q57 : Tropic.Cmp q12 q17 q21 q23) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 11 q23 35 rfl rfl) q57 (Tropic.Step.cmp_z _ _ _ _ q59)
     (Tropic.Mag.twoMark q12 q25) :); have q71 := (fun (q69 : Tropic.Good q12 true false q23) => Tropic.Step.cmp_link _ _ _ _ q57 (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Step.sign_zero _ _ q69 q44) :); have q73 := (fun
     (q61 : ¬Tropic.Cmp q12 q17 q23 q13) => have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl) q61 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 0))) q63 (Tropic.Pack.spot (Nat.pow 35 9)) q67 :); (Tropic.Lin.finish q12 q29 true q23 false (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.spot_intro q12 q29 11 q23 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q68) 0
     (@Tropic.checked q12 q29 _ 35 rfl rfl) q71 :) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ q57 (Tropic.Step.cmp_z _ _ _ _ q59) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q29 11 q23 35 rfl rfl) _ _
     (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl) (Classical.byContradiction q73) q74 (Tropic.Mag.twoMark q12 q25) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl) _ _
     (Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) q59 q15 _ (Tropic.Mag.plus _ _ _ _ q60 _ q75) q76 :); (Tropic.Mag.finish _ _ q77 :)
   have q79 := Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q29 11 q23 35 rfl rfl) q78
   have q83 := fun (q55 : ¬Tropic.Cmp q12 q17 q21 q4) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q29 10 q4 35 rfl rfl) q55 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 10))) q56 (Tropic.Pack.spot (Nat.pow 35 11)) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q29 _ q21 _ (@Tropic.Lin.rzNeg q12 q29 _ q37)) _ q80 :);
     (Tropic.Lin.finish q12 q29 true q21 true (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11))
        (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.spot (Nat.pow 35 11)))) q81 0
        (@Tropic.checked q12 q29 _ 35 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q12 _ q21) (@And.left _ _ (@Cloud_growth _))) :)
   have q84 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83) (Tropic.Step.cmp_z _ _ _ _ q59)
   have q85 := Tropic.Step.prod_nz q12 q2 q5 q6 rfl q51 (Tropic.Step.prod_nz q12 q3 q4 q5 rfl q54 q84)
   have q88 := fun (q86 : ¬Tropic.Good q12 true false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q12 true true q3) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q3) (@And.left _ _ (@extraCopies_bounds E)) (Tropic.Step.sign_cover _ _ q86)
   have q89 := Tropic.Step.prod_sign q12 q3 q4 q5 rfl false false (Classical.byContradiction q88) (trop_hnatCast scratchCopies)
   have q90 := Tropic.Step.prod_sign q12 q2 q5 q6 rfl false false (trop_hnatCast (hcard (NF.arch (field E)))) q89
   have q91 := Tropic.Step.prod_sign q12 q6 q7 q8 rfl false false q90 (trop_hnatCast radixCopies)
   have q94 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q12 q29 _ (@Tropic.Lin.radd q12 q29 q24 _ (@Tropic.spot_intro q12 q29 12 q24 35 rfl rfl) q9 _ (Tropic.spot_intro q12 q29 13 q9 35 rfl rfl) q8 _
     (@Tropic.spot_intro q12 q29 14 q8 35 rfl rfl) (@Tropic.Op.subRow q12 q8 q9)))
   have q97 := @Nat.le_of_ble_eq_true (Nat.succ 649999988) 649999989 rfl
   have q98 := @Iff.mp _ (¬Tropic.Cmp q12 q18 q9 q13) (@Iff.refl _) (Cloud_gap q97)
   let q103 := Tropic.Mag.join q12 (Tropic.Mag.join q12 q18 q21) q25
   have q110 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q103 _ q25 (@Tropic.Mag.rootMark q12 q103))
   have q111 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q29 22 _ 35 rfl rfl) q110
   have q113 := @Nat.le_of_ble_eq_true (Nat.succ 649999989) 649999996 rfl
   have q114 := @Iff.mp _ (¬Tropic.Cmp q12 q21 q18 q13) (@Iff.refl _) (Cloud_gap q113)
   have q115 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q12 q29 1 q18 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 22 _ 35 rfl rfl) (Tropic.Step.cost_lb q12 q18) (Tropic.Step.cmp_z _ _ _ _ q114) (Tropic.Mag.twoMark q12 q103)
   have q116 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q103 _ q25 (@Tropic.Mag.rootMark q12 q103))
   have q117 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q29 23 _ 35 rfl rfl) q116
   have q118 := Tropic.Mag.plus _ _ _ _ q115 _ (Tropic.Mag.times _ _ _ _ q117 2)
   have q120 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q29 24 _ 35 rfl rfl) (@Tropic.Mag.rightMark q12 q103 _ q25 (@Tropic.Mag.rootMark q12 q103))
   have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q29 q103 _ (@Tropic.Mag.weak q12 q29 q103 q17 q21 _ (Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 23 _ 35 rfl rfl) (@Tropic.Step.cost_lb q12 q21)
     (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.twoMark q12 q103)) 2) _ q120
   have q122 := @Iff.mp _ (¬Tropic.Cmp q12 (expJ 1000000) q25 q13) (@Iff.refl _) (spire_cloud 680000000)
   have q123 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q12 q29 16 q25 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 24 _ 35 rfl rfl) (Tropic.Step.cost_lb q12 q25) (Tropic.Step.cmp_z _ _ _ _ q122) (Tropic.Mag.twoMark q12 q103)
   have q128 := @Iff.mp _ (Tropic.Good q12 true true q26) (Tropic.Op.leSub q12 q2 q25) (@And.right _ _ (@arch_card E))
   have q129 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q12 q29 15 q26 35 rfl rfl) q128
   have q146 := @Iff.mp _ (Tropic.Good q12 true true q27) (Tropic.Op.leSub q12 q3 q21) (@And.right _ _ (@extraCopies_bounds E))
   have q147 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q12 q29 17 q27 35 rfl rfl) q146
   have q151 := fun (q144 : ¬Tropic.Cmp q12 q17 q3 q21) => have q145 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) q144 :); have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 8))) q145 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) q147 :); have q149 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q29 _ q3 _ (@Tropic.Lin.radd q12 q29 q27 _
     (@Tropic.spot_intro q12 q29 17 q27 35 rfl rfl) q21 _ (Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) q3 _ (Tropic.spot_intro q12 q29 18 q3 35 rfl rfl) (@Tropic.Op.subRow q12 q3 q21))) _ q148 :);
     (Tropic.Lin.finish q12 q29 true q3 true (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.spot_intro q12 q29 18 q3 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot
        (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))) q149 0
        (@Tropic.checked q12 q29 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q3) (@And.left _ _ (@extraCopies_bounds E))) :)
   have q152 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q29 18 q3 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) (Classical.byContradiction q151) q54 (Tropic.Mag.twoMark q12 q103)
   have q160 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q12 q29 11 q23 35 rfl rfl) q44
   have q163 := Tropic.checked q12 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) 1))) 35 rfl rfl
   have q173 := @Iff.mp _ (Tropic.Good q12 true true q28) (Tropic.Op.leSub q12 q7 q18) (@And.right _ _ radixCopies_bounds)
   have q174 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q12 q29 19 q28 35 rfl rfl) q173
   have q189 := Tropic.checked q12 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 21))
     (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 24)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))))))) 35 rfl rfl
   have q191 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 1 q18 35 rfl rfl) q114 q15 _ (@Tropic.Mag.plus q12 q29 q103 _ (@Tropic.Mag.ofUnit q12 q29 q103 _
     (@Tropic.Mag.ofOne q12 q29 _ (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl))) _ (@Tropic.Mag.plus q12 q29 q103 _ q111 _ q115)) (@Tropic.checked q12 q29 _ 35 rfl rfl)
   have q192 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl)
   have q193 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q103 _ q192) _ (@Tropic.Mag.plus q12 q29 q103 _ q117 _ (@Tropic.Mag.weak q12 q29 q103 q17 q21 _ (Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) _ _
     (@Tropic.spot_intro q12 q29 23 _ 35 rfl rfl) (@Tropic.Step.cost_lb q12 q21) (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.twoMark q12 q103)))
   have q194 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) q59 q15 _ q193 (@Tropic.checked q12 q29 _ 35 rfl rfl)
   have q196 := fun (q95 : Tropic.Cmp q12 q17 q9 q8) => have q101 := (fun (q96 : Tropic.Good q12 false false q5) => have q99 := (Tropic.Step.prod_left q12 q6 q7 q8 rfl (Tropic.Step.prod_right q12 q2 q5 q6 rfl q96) :);
     (Tropic.Step.cmp_link _ _ _ _ q95 (Tropic.Step.cmp_z _ _ _ _ q98) q99 :) :); have q102 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q29 18 q3 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 10 q4 35 rfl rfl) _ _
     (Tropic.spot_intro q12 q29 20 q5 35 rfl rfl) rfl q101 :); have q106 := (fun (q104 : Tropic.Good q12 false false q6) => Tropic.Step.cmp_link _ _ _ _ q95 (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Step.prod_left q12 q6 q7 q8 rfl q104) :);
     have q107 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q29 6 q2 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 20 q5 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 21 q6 35 rfl rfl) rfl q106 :); have q108 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q103 _ q102) _ (Tropic.Mag.ofUnit _ _ q103 _ q107) :); have q109 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q29 _ _ (@Tropic.Mag.ofOne q12 q29 _ (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl))) _ q108 :);
     have q112 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q29 q103 _ (@Tropic.Mag.ofMul q12 q29 q6 _ (Tropic.spot_intro q12 q29 21 q6 35 rfl rfl) q7 _ (Tropic.spot_intro q12 q29 4 q7 35 rfl rfl) q8 _
     (Tropic.spot_intro q12 q29 14 q8 35 rfl rfl) rfl (@Tropic.Step.cmp_link q12 q17 q9 q8 q95 (Tropic.Step.cmp_z _ _ _ _ q98)))) _ q111 :); have q119 := (Tropic.Mag.plus _ _ _ _ q109 _ (Tropic.Mag.plus _ _ _ _ q112 _ q118) :);
     have q124 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q29 13 q9 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 14 q8 35 rfl rfl) q95 (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q12 q103) :);
     have q125 := (Tropic.Mag.plus _ _ _ _ q121 _ (Tropic.Mag.plus _ _ _ _ q123 _ q124) :); have q136 := (fun (q132 : Tropic.Good q12 true true q2) => have q133 := (Tropic.Step.sign_zero q12 q2 (trop_hnatCast (hcard (NF.arch
     (field E)))) q132 :); have q134 := (Tropic.Step.prod_left q12 q6 q7 q8 rfl (Tropic.Step.prod_left q12 q2 q5 q6 rfl q133) :); (Tropic.Step.cmp_link _ _ _ _ q95 (Tropic.Step.cmp_z _ _ _ _ q98) q134 :) :); have q138 := (fun
     (q126 : ¬Tropic.Cmp q12 q17 q2 q25) => have q127 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q29 16 q25 35 rfl rfl) q126 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 16))) q127 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q129 :); have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q29 _ q2 _ (@Tropic.Lin.radd q12 q29 q26 _
     (@Tropic.spot_intro q12 q29 15 q26 35 rfl rfl) q25 _ (Tropic.spot_intro q12 q29 16 q25 35 rfl rfl) q2 _ (Tropic.spot_intro q12 q29 6 q2 35 rfl rfl) (@Tropic.Op.subRow q12 q2 q25))) _ q130 :); (Tropic.Lin.finish q12 q29 true q2 true
     (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q12 q29 6 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) q131 0 (@Tropic.checked q12 q29 _ 35 rfl rfl) q136 :) :);
     have q142 := (fun (q139 : Tropic.Good q12 false false q2) => have q140 := (Tropic.Step.prod_left q12 q6 q7 q8 rfl (Tropic.Step.prod_left q12 q2 q5 q6 rfl q139) :); (Tropic.Step.cmp_link _ _ _ _ q95
     (Tropic.Step.cmp_z _ _ _ _ q98) q140 :) :); have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q29 6 q2 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 16 q25 35 rfl rfl) (Classical.byContradiction q138) q142
     (Tropic.Mag.twoMark q12 q103) :); have q158 := (fun (q154 : Tropic.Good q12 true true q4) => have q155 := (Tropic.Step.sign_zero q12 q4 (trop_hnatCast scratchCopies) q154 :); have q156 := (Tropic.Step.prod_right q12 q2 q5 q6 rfl
     (Tropic.Step.prod_right q12 q3 q4 q5 rfl q155) :); (Tropic.Step.cmp_link _ _ _ _ q95 (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Step.prod_left q12 q6 q7 q8 rfl q156) :) :); have q165 := (fun (q153 : ¬Tropic.Cmp q12 q17 q4 q21) =>
     have q159 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) q153 :); have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q159 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 11))) q160 :); have q162 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q29 _ q4 _ q37) _ q161 :); (Tropic.Lin.finish q12 q29 true q4 true (Tropic.Pack.spot (Nat.pow 35 10))
     (Tropic.spot_intro q12 q29 10 q4 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) q162 0 q163 q158 :) :); have q169 := (fun (q166 : Tropic.Good q12 false false q4) =>
     have q167 := (Tropic.Step.prod_right q12 q2 q5 q6 rfl (Tropic.Step.prod_right q12 q3 q4 q5 rfl q166) :); (Tropic.Step.cmp_link _ _ _ _ q95 (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Step.prod_left q12 q6 q7 q8 rfl q167) :) :);
     have q170 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q29 10 q4 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 8 q21 35 rfl rfl) (Classical.byContradiction q165) q169 (Tropic.Mag.twoMark q12 q103) :); have q180 := (fun
     (q177 : Tropic.Good q12 true true q7) => have q178 := (Tropic.Step.sign_zero q12 q7 (trop_hnatCast radixCopies) q177 :); (Tropic.Step.cmp_link _ _ _ _ q95 (Tropic.Step.cmp_z _ _ _ _ q98)
     (Tropic.Step.prod_right q12 q6 q7 q8 rfl q178) :) :); have q182 := (fun (q171 : ¬Tropic.Cmp q12 q17 q7 q18) => have q172 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q29 1 q18 35 rfl rfl) q171 :);
     have q175 := (Tropic.Lin.plus q12 q29 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) q172 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q174 :); have q176 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q12 q29 _ q7 _ (@Tropic.Lin.radd q12 q29 q28 _ (@Tropic.spot_intro q12 q29 19 q28 35 rfl rfl) q18 _ (Tropic.spot_intro q12 q29 1 q18 35 rfl rfl) q7 _ (Tropic.spot_intro q12 q29 4 q7 35 rfl rfl)
     (@Tropic.Op.subRow q12 q7 q18))) _ q175 :); (Tropic.Lin.finish q12 q29 true q7 true (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q12 q29 4 q7 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 19))))) q176 0 (@Tropic.checked q12 q29 _ 35 rfl rfl) q180 :) :); have q185 := (fun (q183 : Tropic.Good q12 false false q7) => Tropic.Step.cmp_link _ _ _ _ q95 (Tropic.Step.cmp_z _ _ _ _ q98)
     (Tropic.Step.prod_right q12 q6 q7 q8 rfl q183) :); have q186 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q29 4 q7 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 1 q18 35 rfl rfl) (Classical.byContradiction q182) q185
     (Tropic.Mag.twoMark q12 q103) :); have q187 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q143 _ q152) _ (Tropic.Mag.plus _ _ _ _ q170 _ q186) :); have q188 := (Tropic.Mag.plus _ _ _ _ q119 _
     (Tropic.Mag.plus _ _ _ _ q125 _ q187) :); have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 13 q9 35 rfl rfl) q98 q15 _ q188 q189 :);
     have q195 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q190 q191) q194 :); (Tropic.Mag.finish _ _ q195 :)
   have q197 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q29 14 q8 35 rfl rfl) q196
   have q201 := fun (q93 : ¬Tropic.Promo q12 false q9 q24) => have q198 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q29 12 q24 35 rfl rfl) q93 :); have q199 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 14))) q197 (Tropic.Pack.spot (Nat.pow 35 12)) q198 :); (Tropic.Lin.finish q12 q29 true q9 true (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro q12 q29 13 q9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Lin.plus _ _ _ _ _ q94 _ q199) 0
                                                                           (@Tropic.checked q12 q29 _ 35 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q12 _ q9) (@And.left _ _ (@Cloud_growth _))) :)
   have q202 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q201)
   have q203 := @Iff.mpr _ (Tropic.Good q12 true true q24) (Tropic.Op.leSub q12 q8 q9) (Tropic.Step.sign_cover _ _ q202)
   have q213 := fun (q211 : ¬Tropic.Good q12 true false (Tropic.Op.sub q12 q7 q19)) => Iff.mp (Tropic.Op.ltNot q12 q19 q7) (@And.left _ _ radixCopies_bounds) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q7 q19) (@Tropic.Step.sign_cover q12 _ q211))
   have q214 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q12 q29 3 _ 35 rfl rfl) (Classical.byContradiction q213)
   have q219 := Tropic.checked q12 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 1))))) 35 rfl rfl
   have q221 := fun (q1 : ¬(0 < q8 ∧ q8 ≤ q9)) => have q205 := (fun (q92 : ¬Tropic.Good q12 true true q8) => have q204 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.ltNot q12 _ q8) q92) q203 :); (q1 q204 :) :);
     have q206 := (Tropic.Step.sign_zero _ _ q91 (Classical.byContradiction q205) :); have q208 := (fun (q35 : ¬Tropic.Good q12 false false q7) => Tropic.Step.prod_nz q12 q6 q7 q8 rfl q85 q35 q206 :);
     have q209 := (Tropic.Step.of_zero q12 q7 true (Classical.byContradiction q208) :); have q210 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q12 q29 4 q7 35 rfl rfl) q209 :); have q215 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) q210 (Tropic.Pack.spot (Nat.pow 35 3)) q214 :); have q217 := (fun (q16 : ¬Tropic.Cmp q12 q17 q18 q13) => have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl) q16 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q33 :); (Tropic.Lin.finish q12 q29 true q18 true (Tropic.Pack.spot (Nat.pow 35 1))
     (@Tropic.spot_intro q12 _ 1 q18 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q215) 0 (@Tropic.checked q12 q29 _ 35 rfl rfl) (@Iff.mp _ _
     (@Tropic.Op.ltNot q12 _ q18) (@And.left _ _ (@Cloud_growth _))) :) :); have q218 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q29 1 q18 35 rfl rfl) _ _ (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl)
     (Classical.byContradiction q217) (Tropic.Step.cmp_z _ _ _ _ q114) (Tropic.Mag.twoMark q12 q21) :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q13 35 rfl rfl) _ _
     (Tropic.spot_intro q12 q29 1 q18 35 rfl rfl) q114 q15 _ q218 q219 :); (Tropic.Mag.finish _ _ q220 :)
   exact Classical.byContradiction q221)

end OAI.NumberTheory.RankCircuits.Igneous
