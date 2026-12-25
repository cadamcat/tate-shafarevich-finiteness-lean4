-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Igneous.Numbers

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq
open Igneous (pencilWidth pencilWidthN shearBase)

def volLong : ℕˢ := pencilWidthN * QN 10000000 ^ (20:ℕ)
def volExtra : ℕˢ := pencilWidthN * QN 10000000 ^ (21:ℕ)

theorem volLong_real : (volLong : ℝˢ) = pencilWidth * Q 10000000 ^ (20:ℕ) := by
  unfold volLong
  push_cast
  rfl

theorem volExtra_real : (volExtra : ℝˢ) = pencilWidth * Q 10000000 ^ (21:ℕ) := by
  unfold volExtra
  push_cast
  rfl


def drive : ℤˢ := hfloor (shearBase / (pencilWidth * Q 10000000 ^ (22:ℕ)))
def tick : ℝˢ := drive / shearBase

def ticks (z : ℝˢ) : ℤˢ := hfloor (z / tick)

def tickMany {S : Obj.{0}} (z : S ⟶ᵢ fixed ℝ) : S ⟶ᵢ fixed ℤ :=
  Transfer.Prog.read ((_ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) × ℝ) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℤ) (fun ρ s => ⌊(delta% (delta% ρ.1).2) s / (delta% ρ.2)⌋) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ℝ) (Arr S (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty S) z) tick) (Arr S (fixed ℤ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 tick q2) => have q20 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 S q4) => have q6 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ S _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q6
         (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q18 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → ℝ) (q11 : Rep q9.stage z q10) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.2 → ℝ) (Arr S (fixed ℝ)) _ z _ q10 q12 q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ tick _ (fun i => q2 (q9.run i)) q13 (Rep.reidx q3 q9) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q12 (@Transfer.tr_std q9.stage Type ℤ) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q9.stage
         ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × ℝ) (fun ρ => ρ.1.1.2 → ℤ) (fun ρ s => ⌊ρ.1.2 s / ρ.2⌋) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (Arr S (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) z) tick) (Arr S (fixed ℤ)) (fun i => ⟨⟨⟨PUnit.unit, q4
         (q9.run i)⟩, q10 i⟩, q2 (q9.run i)⟩) q14 q16 :); (Transfer.doneBase q9.stage _ q17 :) :); (Transfer.discharge _ _ (Arr S (fixed ℝ)) _ _ q8 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q22 :)
       exact Transfer.doneClose _ _ q24))

lemma tickMany_apply {S : Obj.{0}} (z : S ⟶ᵢ fixed ℝ) (s : S) :
    tickMany z s = ticks (z s) := by (suffices q0 : ∀ {S : Type} (z : S → ℝ) (capture : ℝ) (s : S), (fun s => ⌊z s / capture⌋) s = ⌊z s / capture⌋ from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q5 := fixed ℝ
                                         have q38 := fun (q16 : ShelfModel.Stage) => have q36 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q16 tick q17) => have q34 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q16 S q19) =>
                                           have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q19 (@Transfer.Prog.models_empty q16) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                           (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q21 (@Transfer.tr_std q16 Type ℝ) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q33 := (fun (q24 : Reidx q16)
                                           (q25 : (i : ShelfModel.Sample) → q19 (q24.run i) → ℝ) (q26 : Rep q24.stage z q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q19
                                           (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q20 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) (Arr S q5) _ z _ q25 q27 q26 :);
                                           have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ tick _ (fun i => q17 (q24.run i)) q28 (Rep.reidx q18 q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                           (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q27 (@Transfer.tr_std q24.stage Type ℤ) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :);
                                           have q32 := (@Transfer.Prog.fits q24.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × ℝ) (fun ρ => ρ.1.1.2 → ℤ) (fun ρ s => ⌊ρ.1.2 s / ρ.2⌋) (Transfer.Prog.push
                                           ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ℝ) q5 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (Arr S q5) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                           (GermKit.U.standard Type) Transfer.Prog.empty S) z) tick) (Arr S (fixed ℤ)) (fun i => ⟨⟨⟨PUnit.unit, q19 (q24.run i)⟩, q25 i⟩, q17 (q24.run i)⟩) q29 q31 :);
                                           (Transfer.doneBase q24.stage _ q32 :) :); (Transfer.discharge _ _ (Arr S q5) _ _ q23 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q34 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℝ) q36 :)
                                         have q47 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (ieval z s) tick
                                         have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                           (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q4
                                           (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q65 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ℝ)
                                           (q10 : Rep q8.stage z q9) => have q63 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q8.stage tick q11) => have q61 := (fun (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → q2 (q8.run
                                           (q13.run i))) (q15 : Rep q13.stage s q14) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q8.run (q13.run i)))
                                           (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q8) q13) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) (Arr S q5) _ z _ (fun i => q9 (q13.run i)) q39
                                           (Rep.reidx q10 q13) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ tick _ (fun i => q11 (q13.run i)) q40 (Rep.reidx q12 q13) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (Transfer.doneClose _ _ q38) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q39 (@Transfer.tr_std q13.stage Type ℤ) :);
                                           have q44 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                           (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (fixed ℤ)) (tickMany z) (fun i => ⟨⟨PUnit.unit, q2 (q8.run
                                           (q13.run i))⟩, ℤ⟩) (fun i s => ⌊q9 (q13.run i) s / q11 (q13.run i)⌋) q43 q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ s _ q14 q44 q15 :);
                                           have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed ℤ) (tickMany z) s) _ q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
                                           (fun i => ℝ) q39 (@Transfer.tr_std q13.stage Type ℝ) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S q5) _ z _ (fun i => q9 (q13.run i)) q48 (Rep.reidx q10 q13) :);
                                           have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ s _ q14 q49 q15 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S q5 z s) _ q50 :);
                                           have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval z s) _ (fun i => q9 (q13.run i) (q14 i)) (@Transfer.Prog.models_empty q13.stage) q51 :); have q53 := (Transfer.Prog.models_push _
                                           (fun ρ => ℝ) q5 _ tick _ (fun i => q11 (q13.run i)) q52 (Rep.reidx q12 q13) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval z s / tick) _ (fun i => q9 (q13.run i)
                                           (q14 i) / q11 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q53) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1
                                           (ieval z s / tick)) _ q54 :); have q56 := (Transfer.tr_eq _ _ (ieval (tickMany z) s) (ticks (ieval z s)) _ _ q46 q55 :); have q59 := (fun (q57 : ShelfModel.Sample) => @q0 (q2 (q8.run
                                           (q13.run q57))) (q9 (q13.run q57)) (q11 (q13.run q57)) (q14 q57) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q56 q59) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q61 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q63 :) :); (Transfer.discharge _ _ (Arr S q5) _ _ q7 q65 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q66 :)
                                         exact Transfer.doneClose _ _ q68); clear S z s; intro S z capture s); rfl

private lemma hfloor_cmp (x : ℝˢ) :
    x - 1 ≤ hfloor x ∧ (hfloor x : ℝˢ) ≤ x := by
  (suffices q0 : ∀ (x : ℝ), x - 1 ≤ Int.cast ⌊x⌋ ∧ Int.cast ⌊x⌋ ≤ x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℝ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub x 1) _ q5 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x - 1) _ (fun i => q2 i - 1) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 x) _ q4 :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor x) _ (fun i => ⌊q2 i⌋) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast
        (hfloor x)) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor x)) _ (fun i => Int.cast ⌊q2 i⌋) q7 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor x)) _ (fun i => Int.cast ⌊q2 i⌋) (@Transfer.Prog.models_empty q1) q10 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ x _ q2 q13 q3 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q12 q15) (fun (q16 : ShelfModel.Sample) => q0 (q2 q16)) :);
        (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q18 :)
      exact Transfer.doneClose _ _ q20); clear x; intro x)
  exact ⟨(Int.sub_one_lt_floor x).le, Int.floor_le x⟩

theorem drive_round :
    let x := shearBase / (pencilWidth * Q 10000000 ^ (22:ℕ))
    x - 1 ≤ (drive : ℝˢ) ∧ (drive : ℝˢ) ≤ x := hfloor_cmp _

theorem tick_def : tick = drive / shearBase := rfl

lemma drive_pos : 0 < drive := by
  exact_mod_cast (show (0:ℝˢ) < drive by (set_option backward.isDefEq.respectTransparency false in
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          let q5 := Tropic.Step.one q4
                                          have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                          let q9 := Q 10000000
                                          let q10 := Tropic.Step.zero q4
                                          have q12 := fun (q8 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q10 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q9 true q8)
                                          let q13 := Igneous.expU 5119
                                          let q14 := q9 ^ 22
                                          let q15 := Q 1000000000
                                          let q16 := pencilWidth * q14
                                          let q17 := Tropic.Op.inv q4 q16
                                          let q18 := shearBase / q16
                                          have q19 := Tropic.spot_intro q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                                (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) 2 q9 105 rfl rfl
                                          have q20 := Tropic.spot_intro q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                                (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) 3 q14 105 rfl rfl
                                          have q21 := Tropic.Mag.ofPow _ _ _ _ q19 _ _ q20 _ (@Eq.refl (Obj.El (fixed ℝ)) q14) q12
                                          let q22 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 1000000000000) q9) q15
                                          have q23 := @Nat.le_of_ble_eq_true (Nat.succ 10000000) 1000000000 rfl
                                          have q24 := @Iff.mp _ (¬Tropic.Cmp q4 q9 q15 q5) (@Iff.refl _) (Q_gap q23)
                                          have q28 := fun (q25 : Tropic.Good q4 false false q14) => have q26 := (Tropic.Step.of_zero q4 q9 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q9 q14 21 (@Eq.refl (Obj.El
                                            (fixed ℝ)) q14)) q25) :); (@Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q10 q9) (@And.left _ _ (@Q_large _)) q26 :)
                                          have q29 := Tropic.Step.prod_nz q4 q15 q14 q16 rfl (Tropic.Step.cmp_z _ _ _ _ q24) q28
                                          have q30 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q4 _ 4 q15 105 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q4 _ 5 q16 105 rfl rfl) rfl q29
                                          have q31 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q21) _ (Tropic.Mag.ofUnit _ _ q22 _ q30)
                                          have q34 := fun (q32 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q10 q13) (@And.left _ _ (@Igneous.expU_large _))
                                            (Tropic.Step.of_zero q4 q13 true q32)
                                          have q37 := fun (q35 : Tropic.Good q4 false false q17) => Tropic.Step.prod_nz q4 q15 q14 q16 rfl (Tropic.Step.cmp_z _ _ _ _ q24) q28 (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q16 q17 rfl _ _) q35)
                                          have q38 := Tropic.Step.prod_nz q4 q13 q17 q18 (Tropic.Op.divRow q4 q13 q16) q34 q37
                                          have q39 := Tropic.spot_intro q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                                (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) 1 q13 105 rfl rfl
                                          have q40 := Tropic.spot_intro q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                                (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) 6 q17 105 rfl rfl
                                          have q41 := Tropic.spot_intro q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                                (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) 7 q18 105 rfl rfl
                                          have q42 := Tropic.Mag.ofMul _ _ _ _ q39 _ _ q40 _ _ q41 (Tropic.Op.divRow q4 q13 q16) q38
                                          have q43 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q42)
                                          have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q22 _ (@Tropic.Mag.ofInv q4 _ q16 _ (@Tropic.spot_intro q4 _ 5 q16 105 rfl rfl) q17 _
                                            (@Tropic.spot_intro q4 _ 6 q17 105 rfl rfl) rfl q29)) _ q43
                                          have q45 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q4 q22 _ q15 (@Tropic.Mag.rootMark q4 q22))
                                          have q46 := Tropic.spot_intro q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                                (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) 8 (Tropic.Step.cost q4 q9) 105 rfl rfl
                                          have q47 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q46 q45) 22
                                          have q48 := Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.times q4 _ q22 _ (@Tropic.Mag.weak q4 _ q22 _ q9 _ q19 _ _ q46 (@Tropic.Step.cost_lb q4 q9) q12 (@Tropic.Mag.twoMark q4 q22)) 22)
                                          let q50 := Tropic.Step.two q4
                                          have q51 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 12 _ 105 rfl rfl) q5 _
                                            (@Tropic.spot_intro q4 _ 0 q5 105 rfl rfl) q18 _ q41 (@Tropic.Op.subRow q4 q18 q5)) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 13 _ 105 rfl rfl) _ _
                                            (@Tropic.spot_intro q4 _ 14 _ 105 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 12 _ 105 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                          have q52 := Tropic.spot_intro q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                                (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) 0 q5 105 rfl rfl
                                          have q57 := Tropic.spot_intro q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                                (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) 14 (hintCast drive) 105 rfl rfl
                                          have q59 := Tropic.spot_intro q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                                (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) 13 (Tropic.Op.sub q4 (q18 - 1)
                                            (hintCast drive)) 105 rfl rfl
                                          have q60 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (q18 - 1) (hintCast drive))) (@Tropic.Op.leSub q4 _ _) (@And.left _ _ drive_round)
                                          have q65 := fun (q63 : ¬Tropic.Good q4 true false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q10 q13) (@And.left _ _ (@Igneous.expU_large _))
                                            (Tropic.Step.sign_cover _ _ q63)
                                          have q68 := fun (q66 : ¬Tropic.Good q4 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q4 true true q15) (Tropic.Op.ltNot q4 q10 q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q66)
                                          have q69 := Tropic.Step.prod_sign q4 q15 q14 q16 rfl false false (Classical.byContradiction q68) (Tropic.Step.pow_even q4 q9 q14 11 rfl)
                                          have q70 := Iff.mpr (Tropic.Step.inv_good q4 q16 q17 rfl true false) q69
                                          have q71 := Tropic.Step.prod_sign q4 q13 q17 q18 (Tropic.Op.divRow q4 q13 q16) false false (Classical.byContradiction q65) q70
                                          have q73 := fun (q62 : Tropic.Good q4 true true q18) => Tropic.Step.prod_nz q4 q13 q17 q18 (Tropic.Op.divRow q4 q13 q16) q34 q37 (Tropic.Step.sign_zero _ _ q71 q62)
                                          have q77 := Tropic.spot_intro q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                                (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) 4 q15 105 rfl rfl
                                          have q78 := Tropic.spot_intro q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                                (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) 9 (Tropic.Step.cost q4 q15) 105 rfl rfl
                                          have q79 := Tropic.Mag.weak _ _ _ q50 _ _ q77 _ _ q78 (Tropic.Step.cost_lb q4 q15) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.twoMark q4 q22)
                                          have q82 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 1000000000000) q13 q5) (@Iff.refl _) (@And.right _ _ (@Igneous.expU_large _))
                                          have q83 := Tropic.checked q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                             (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 105 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                            (Nat.pow 105 2)) 22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 4)) (Tropic.Pack.spot (Nat.pow 105 3)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 5)) (Tropic.Pack.spot (Nat.pow 105 6))) (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 1)) (Tropic.Pack.spot (Nat.pow 105 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 7))))))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 8))) 22) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 8)) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 105 2)))) 22)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 9))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 9))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 7))))))))) 105 rfl rfl
                                          have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q22 q15 _ q78 (@Tropic.Mag.rightMark q4 q22 _ q15 (@Tropic.Mag.rootMark q4 q22))) _ q79
                                          have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q22 _ (@Tropic.Mag.ofOne q4 _ _ q52)) _ q85
                                          have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q77 q24 q7 _ q86 (@Tropic.checked q4 _ _ 105 rfl rfl)
                                          have q88 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q4 q22 _ q15 (@Tropic.Mag.rootMark q4 q22))
                                          have q89 := Tropic.spot_intro q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                                (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) 11 (Tropic.Step.cost q4 (Q 1000000000000)) 105 rfl rfl
                                          have q90 := @Nat.le_of_ble_eq_true (Nat.succ 1000000000) 1000000000000 rfl
                                          have q91 := @Iff.mp _ (¬Tropic.Cmp q4 q15 (Q 1000000000000) q5) (@Iff.refl _) (Q_gap q90)
                                          have q92 := Tropic.Mag.weak _ _ _ q50 _ _ (@Tropic.spot_intro q4 _ 10 _ 105 rfl rfl) _ _ q89 (Tropic.Step.cost_lb q4 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q91) (Tropic.Mag.twoMark q4 q22)
                                          have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q89 q88) _ q92
                                          have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q22 _ (@Tropic.Mag.ofOne q4 _ _ q52)) _ q93
                                          have q95 := Tropic.spot_intro q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                                (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) 10 (Q 1000000000000) 105 rfl rfl
                                          have q96 := Tropic.checked q4 ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4
                                                                             (Tropic.fork q4 3 (fun h => q14) fun h => q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h =>
                                            q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4
                                            (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 105 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 105 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 10))))))) 105 rfl rfl
                                          have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q95 q91 q7 _ q94 q96
                                          have q99 := fun (q1 : @Not (@LT.lt (Obj.El (fixed ℝ)) _ 0 (hintCast drive))) => have q56 := (fun (q54 : ¬Tropic.Good q4 true true (hintCast drive)) => q1 (@Iff.mpr _ _
                                            (@Tropic.Op.ltNot q4 q10 _) q54) :); have q58 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q57 (Classical.byContradiction q56) :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 105 14))) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 13))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q59 q60) :); have q75 := (fun (q49 : ¬Tropic.Cmp q4 q50 q18 q5) =>
                                            have q53 := (Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q52 q49) :); (Tropic.Lin.finish q4
                                            ({ base := 105, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q13) fun h => q9)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q14) fun h =>
                                                 q15) (Tropic.fork q4 5 (fun h => q16) fun h => q17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => q18) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 9 (fun h =>
                                            Tropic.Step.cost q4 q15) fun h => Q 1000000000000)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) fun h => q18 - 1) (Tropic.fork q4 13 (fun h =>
                                            Tropic.Op.sub q4 (q18 - 1) (hintCast drive)) fun h => hintCast drive))) }) true q18 true (Tropic.Pack.spot (Nat.pow 105 7)) q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 12)) (Tropic.Pack.spot (Nat.pow 105 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 7)))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 13)) (Tropic.Pack.spot (Nat.pow 105 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 12))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 105 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 13))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q61) 0
                                            (@Tropic.checked q4 _ _ 105 rfl rfl) q73 :) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (@Tropic.spot_intro q4 _ 0 q5 105 rfl rfl) (Classical.byContradiction q75) q38
                                            (Tropic.Mag.twoMark q4 q22) :); have q80 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q22 q15 _ (@Tropic.spot_intro q4 _ 9 _ 105 rfl rfl) (@Tropic.Mag.rightMark q4 q22 _ q15
                                            (@Tropic.Mag.rootMark q4 q22))) _ (Tropic.Mag.plus _ _ _ _ q79 _ q76) :); have q81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q31 _ q44) _ (Tropic.Mag.plus _ _ _ _ q48 _ q80) :);
                                            have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q39 q82 q7 _ q81 q83 :); have q98 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q87) q97 :); (Tropic.Mag.finish _ _ q98 :)
                                          exact Classical.byContradiction q99))

lemma tick_pos : 0 < tick := by (set_option backward.isDefEq.respectTransparency false in
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := Tropic.Step.one q4
                                 have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                 let q9 := Q 10000000
                                 let q10 := Tropic.Step.zero q4
                                 have q12 := fun (q8 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q10 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q9 true q8)
                                 let q13 := Igneous.expU 5119
                                 let q14 := q9 ^ 22
                                 let q15 := Q 1000000000
                                 let q16 := pencilWidth * q14
                                 let q17 := Tropic.Op.inv q4 q16
                                 let q18 := shearBase / q16
                                 let q19 : (Hy ℝ) := hintCast drive
                                 let q20 := Tropic.Op.sub q4 q19 q18
                                 let q21 := q19 / shearBase
                                 let q22 : (Tropic.Basis q4) := { base := 107, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q13) (Tropic.fork q4 2 (fun h => q9) fun h => q14))
                                                                    (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q15) fun h => q16) (Tropic.fork q4 6 (fun h => q17) (Tropic.fork q4 7 (fun h => q18) fun h => Tropic.Step.cost q4 q9))))
                                                                    (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q15) fun h => q20) (Tropic.fork q4 11 (fun h => Q 1000000000000) (Tropic.fork q4 12
                                   (fun h => Tropic.Step.cost q4 (Q 1000000000000)) fun h => q19))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => Tropic.Op.sub q4 tick q21) fun h => q21) (Tropic.fork q4 16 (fun h => tick)
                                   (Tropic.fork q4 17 (fun h => q18 - 1) fun h => Tropic.Op.sub q4 (q18 - 1) q19)))) }
                                 have q23 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q22 2 q9 107 rfl rfl) _ _ (Tropic.spot_intro q4 q22 3 q14 107 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q14) q12
                                 let q24 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 1000000000000) q9) q15
                                 have q25 := @Nat.le_of_ble_eq_true (Nat.succ 10000000) 1000000000 rfl
                                 have q26 := @Iff.mp _ (¬Tropic.Cmp q4 q9 q15 q5) (@Iff.refl _) (Q_gap q25)
                                 have q30 := fun (q27 : Tropic.Good q4 false false q14) => have q28 := (Tropic.Step.of_zero q4 q9 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q9 q14 21 (@Eq.refl (Obj.El (fixed ℝ)) q14)) q27) :);
                                   (@Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q10 q9) (@And.left _ _ (@Q_large _)) q28 :)
                                 have q31 := Tropic.Step.prod_nz q4 q15 q14 q16 rfl (Tropic.Step.cmp_z _ _ _ _ q26) q30
                                 have q32 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q22 4 q15 107 rfl rfl) _ _ (Tropic.spot_intro q4 q22 3 q14 107 rfl rfl) _ _ (Tropic.spot_intro q4 q22 5 q16 107 rfl rfl) rfl q31
                                 have q33 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q23) _ (Tropic.Mag.ofUnit _ _ q24 _ q32)
                                 have q34 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q22 5 q16 107 rfl rfl) _ _ (Tropic.spot_intro q4 q22 6 q17 107 rfl rfl) rfl q31
                                 let q36 := Tropic.Op.inv q4 q13
                                 have q40 := fun (q35 : Tropic.Good q4 false false q13) => have q37 := (Iff.mpr (Tropic.Step.inv_good q4 q13 q36 rfl false false) q35 :); have q38 := (Iff.mp (Tropic.Step.inv_good q4 q13 q36 rfl true true)
                                   (Tropic.Step.of_zero _ _ true q37) :); (@Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q10 q13) (@And.left _ _ (@Igneous.expU_large _)) q38 :)
                                 have q43 := fun (q41 : Tropic.Good q4 false false q17) => Tropic.Step.prod_nz q4 q15 q14 q16 rfl (Tropic.Step.cmp_z _ _ _ _ q26) q30 (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q16 q17 rfl _ _) q41)
                                 have q44 := Tropic.Step.prod_nz q4 q13 q17 q18 (Tropic.Op.divRow q4 q13 q16) q40 q43
                                 have q45 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q22 1 q13 107 rfl rfl) _ _ (Tropic.spot_intro q4 q22 6 q17 107 rfl rfl) _ _ (Tropic.spot_intro q4 q22 7 q18 107 rfl rfl)
                                   (Tropic.Op.divRow q4 q13 q16) q44
                                 have q46 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q45)
                                 have q47 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q4 q24 _ q15 (@Tropic.Mag.rootMark q4 q24))
                                 have q48 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q22 8 _ 107 rfl rfl) q47
                                 have q49 := Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.times _ _ _ _ q48 22)
                                 have q50 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q34) _ q49
                                 have q51 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q22 9 _ 107 rfl rfl) (@Tropic.Mag.rightMark q4 q24 _ q15 (@Tropic.Mag.rootMark q4 q24))
                                 have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q22 q24 _ (@Tropic.Mag.weak q4 q22 q24 _ q9 _ (Tropic.spot_intro q4 q22 2 q9 107 rfl rfl) _ _ (@Tropic.spot_intro q4 q22 8 _ 107 rfl rfl)
                                   (@Tropic.Step.cost_lb q4 q9) q12 (@Tropic.Mag.twoMark q4 q24)) 22) _ q51
                                 let q54 := Tropic.Step.two q4
                                 have q55 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 q20 _ (Tropic.spot_intro q4 q22 10 q20 107 rfl rfl) q18 _ (Tropic.spot_intro q4 q22 7 q18 107 rfl rfl) q19 _
                                   (@Tropic.spot_intro q4 q22 13 q19 107 rfl rfl) (@Tropic.Op.subRow q4 q19 q18)))
                                 have q61 := fun (q59 : Tropic.Good q4 false false q36) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q10 q13) (@And.left _ _ (@Igneous.expU_large _)) (@Iff.mp _ _
                                   (Tropic.Step.inv_good q4 q13 q36 rfl true true) (@Tropic.Step.of_zero q4 q36 _ q59))
                                 have q64 := fun (q62 : ¬Tropic.Good q4 true false q36) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q10 q13) (@And.left _ _ (@Igneous.expU_large _)) (@Iff.mp _ _
                                   (Tropic.Step.inv_good q4 q13 q36 rfl true true) (@Tropic.Step.sign_cover q4 q36 q62))
                                 have q67 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 14 _ 107 rfl rfl) q21 _ (Tropic.spot_intro q4 q22 15 q21 107 rfl rfl) _ _
                                   (@Tropic.spot_intro q4 q22 16 _ 107 rfl rfl) (@Tropic.Op.subRow q4 _ q21)))
                                 have q72 := Tropic.spot_intro q4 q22 14 (Tropic.Op.sub q4 tick q21) 107 rfl rfl
                                 have q73 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q21) tick_def)
                                 have q88 := fun (q86 : ¬Tropic.Good q4 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q4 true true q15) (Tropic.Op.ltNot q4 q10 q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q86)
                                 have q89 := Tropic.Step.prod_sign q4 q15 q14 q16 rfl false false (Classical.byContradiction q88) (Tropic.Step.pow_even q4 q9 q14 11 rfl)
                                 have q90 := Iff.mpr (Tropic.Step.inv_good q4 q16 q17 rfl true false) q89
                                 have q91 := Tropic.Step.prod_sign q4 q13 q17 q18 (Tropic.Op.divRow q4 q13 q16) false false (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q13 q36 rfl _ _) (Classical.byContradiction q64)) q90
                                 have q93 := fun (q85 : Tropic.Good q4 true true q18) => Tropic.Step.prod_nz q4 q13 q17 q18 (Tropic.Op.divRow q4 q13 q16) q40 q43 (Tropic.Step.sign_zero _ _ q91 q85)
                                 have q98 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 17 _ 107 rfl rfl) q5 _ (Tropic.spot_intro q4 q22 0 q5 107 rfl rfl) q18 _
                                   (Tropic.spot_intro q4 q22 7 q18 107 rfl rfl) (@Tropic.Op.subRow q4 q18 q5)) _ (@Tropic.Lin.rzPlus q4 q22 _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 18 _ 107 rfl rfl) q19 _
                                   (Tropic.spot_intro q4 q22 13 q19 107 rfl rfl) _ _ (@Tropic.spot_intro q4 q22 17 _ 107 rfl rfl) (@Tropic.Op.subRow q4 _ q19)) _ (@Tropic.Lin.radd q4 q22 q20 _
                                   (Tropic.spot_intro q4 q22 10 q20 107 rfl rfl) q18 _ (Tropic.spot_intro q4 q22 7 q18 107 rfl rfl) q19 _ (Tropic.spot_intro q4 q22 13 q19 107 rfl rfl) (@Tropic.Op.subRow q4 q19 q18)))
                                 have q100 := Tropic.spot_intro q4 q22 18 (Tropic.Op.sub q4 (q18 - 1) q19) 107 rfl rfl
                                 have q101 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (q18 - 1) q19)) (@Tropic.Op.leSub q4 _ q19) (@And.left _ _ drive_round)
                                 have q114 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 1000000000000) q13 q5) (@Iff.refl _) (@And.right _ _ (@Igneous.expU_large _))
                                 have q115 := Tropic.checked q4 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 107 2)) 22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 107 4)) (Tropic.Pack.spot (Nat.pow 107 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 5)) (Tropic.Pack.spot
                                   (Nat.pow 107 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 1)) (Tropic.Pack.spot (Nat.pow 107 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 107 7))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 8))) 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 107 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 2)))) 22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 9))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 7)))) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 107 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 10))))))))) 107 rfl rfl
                                 have q117 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q22 0 q5 107 rfl rfl)
                                 have q118 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q117) _ (@Tropic.Mag.plus q4 q22 q24 _ q51 _ (@Tropic.Mag.weak q4 q22 q24 q54 q15 _ (Tropic.spot_intro q4 q22 4 q15 107 rfl rfl) _ _
                                   (@Tropic.spot_intro q4 q22 9 _ 107 rfl rfl) (@Tropic.Step.cost_lb q4 q15) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q4 q24)))
                                 have q119 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 0 q5 107 rfl rfl) _ _ (Tropic.spot_intro q4 q22 4 q15 107 rfl rfl) q26 q7 _ q118 (@Tropic.checked q4 q22 _ 107 rfl rfl)
                                 have q120 := Tropic.spot_intro q4 q22 11 (Q 1000000000000) 107 rfl rfl
                                 have q121 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q4 q24 _ q15 (@Tropic.Mag.rootMark q4 q24))
                                 have q122 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q22 12 _ 107 rfl rfl) q121
                                 have q123 := @Nat.le_of_ble_eq_true (Nat.succ 1000000000) 1000000000000 rfl
                                 have q124 := @Iff.mp _ (¬Tropic.Cmp q4 q15 (Q 1000000000000) q5) (@Iff.refl _) (Q_gap q123)
                                 have q125 := Tropic.Mag.weak _ _ _ q54 _ _ q120 _ _ (@Tropic.spot_intro q4 q22 12 _ 107 rfl rfl) (Tropic.Step.cost_lb q4 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q124) (Tropic.Mag.twoMark q4 q24)
                                 have q126 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q117) _ (Tropic.Mag.plus _ _ _ _ q122 _ q125)
                                 have q127 := Tropic.checked q4 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 107 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 12)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 107 11))))))) 107 rfl rfl
                                 have q128 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 0 q5 107 rfl rfl) _ _ q120 q124 q7 _ q126 q127
                                 have q130 := fun (q1 : ¬0 < tick) => have q70 := (fun (q68 : ¬Tropic.Good q4 true true tick) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 q10 _) q68) :); have q71 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _
                                   (Tropic.spot_intro q4 q22 16 tick 107 rfl rfl) (Classical.byContradiction q70) :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 16))) q71 (Tropic.Pack.spot
                                   (Nat.pow 107 14)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q72 q73) :); have q76 := (fun (q66 : ¬Tropic.Good q4 true true q21) => Tropic.Lin.finish q4 q22 true q21 true (Tropic.Pack.spot (Nat.pow 107 15))
                                   (Tropic.spot_intro q4 q22 15 q21 107 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 14)) (Tropic.Pack.spot (Nat.pow 107 15)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 16))) (Tropic.Pack.spot (Nat.pow 107 14))))
                                   (Tropic.Lin.plus _ _ _ _ _ q67 _ q74) 0 (@Tropic.checked q4 q22 _ 107 rfl rfl) q66 :); have q81 := (fun (q56 : Tropic.Promo q4 true q18 q19) => have q58 := (Tropic.Step.cmp_link _ q54 _ _
                                   (Tropic.Step.promo_cmp _ _ _ _ q56) q44 :); have q79 := (fun (q57 : Tropic.Good q4 true false q19) => have q65 := (Tropic.Step.prod_sign q4 q19 q36 q21 (Tropic.Op.divRow q4 q19 q13) false false q57
                                   (Classical.byContradiction q64) :); have q77 := (Tropic.Step.sign_zero _ _ q65 (Classical.byContradiction q76) :); (Tropic.Step.prod_nz _ q19 _ _ (Tropic.Op.divRow q4 q19 q13) q58 q61 q77 :) :);
                                   (Tropic.Step.promo_sign _ _ _ _ q56 (Tropic.Step.sign_cover _ _ q79) :) :); have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q22 13 q19 107 rfl rfl) q81 :); have q95 := (fun
                                   (q53 : ¬Tropic.Cmp q4 q54 q18 q20) => have q83 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q22 10 q20 107 rfl rfl) q53 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 107 13))) q82 (Tropic.Pack.spot (Nat.pow 107 10)) q83 :); (Tropic.Lin.finish q4 q22 true q18 true (Tropic.Pack.spot (Nat.pow 107 7)) (Tropic.spot_intro q4 q22 7 q18 107 rfl rfl)
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 10)) (Tropic.Pack.spot (Nat.pow 107 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 13)))))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 13))) (Tropic.Pack.spot (Nat.pow 107 10)))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q84) 0 (@Tropic.checked q4 q22 _ 107 rfl rfl) q93 :) :);
                                   have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 7 q18 107 rfl rfl) _ _ (Tropic.spot_intro q4 q22 10 q20 107 rfl rfl) (Classical.byContradiction q95) q44 (Tropic.Mag.twoMark q4 q24) :);
                                   have q107 := (fun (q104 : Tropic.Good q4 true false q20) => have q105 := (Tropic.Step.sign_zero _ _ q104 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q19 q18) (@And.right _ _ drive_round)) :);
                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q95) q44 q105 :) :); have q109 := (fun (q97 : ¬Tropic.Cmp q4 q54 q20 q5) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                   (Tropic.spot_intro q4 q22 0 q5 107 rfl rfl) q97 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0))) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 18)))
                                   (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q100 q101) :); have q103 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q98) _ q102 :); (Tropic.Lin.finish q4 q22 true q20 false (Tropic.Pack.spot
                                   (Nat.pow 107 10)) (Tropic.spot_intro q4 q22 10 q20 107 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 17)) (Tropic.Pack.spot
                                   (Nat.pow 107 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 18)) (Tropic.Pack.spot (Nat.pow 107 13)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 10)) (Tropic.Pack.spot (Nat.pow 107 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 107 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 18))))) q103 0
                                   (@Tropic.checked q4 q22 _ 107 rfl rfl) q107 :) :); have q110 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q95) q44 :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q4 q22 10 q20 107 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q5 107 rfl rfl) (Classical.byContradiction q109) q110 (Tropic.Mag.twoMark q4 q24) :); have q112 := (Tropic.Mag.plus _ _ _ _
                                   (@Tropic.Mag.weak q4 q22 q24 _ q15 _ (Tropic.spot_intro q4 q22 4 q15 107 rfl rfl) _ _ (@Tropic.spot_intro q4 q22 9 _ 107 rfl rfl) (@Tropic.Step.cost_lb q4 q15) (Tropic.Step.cmp_z _ _ _ _ q26)
                                   (@Tropic.Mag.twoMark q4 q24)) _ (Tropic.Mag.plus _ _ _ _ q96 _ q111) :); have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q33 _ q50) _ (Tropic.Mag.plus _ _ _ _ q52 _ q112) :);
                                   have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 0 q5 107 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q13 107 rfl rfl) q114 q7 _ q113 q115 :); have q129 := (Tropic.Mag.joinOut _ _ _ _
                                   (Tropic.Mag.joinOut _ _ _ _ q116 q119) q128 :); (Tropic.Mag.finish _ _ q129 :)
                                 exact Classical.byContradiction q130)

lemma ticks_zero : ticks 0 = 0 := by (suffices q0 : ∀ (capture : ℝ), @Eq ℤ (⌊0 / capture⌋) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q4 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 0 tick
                                         have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 tick q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _
                                           (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _)) q3) :);
                                           have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (0 / tick) _ (fun i => 0 / q2 i) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (hfloor._proof_1 (0 / tick)) _ q6 :); have q8 := (Transfer.tr_eq _ _ (ticks 0) _ _ _ q7 (@Transfer.tr_std q1 ℤ 0) :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0
                                           (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                         exact Transfer.doneClose _ _ q13); intro capture); simp

theorem ticks_round (z : ℝˢ) :
    z/tick - 1 ≤ ticks z ∧ (ticks z : ℝˢ) ≤ z/tick := hfloor_cmp _


theorem ticks_phase (z : ℝˢ) :
    |ticks z * tick - z| ≤ tick := by
  have h := ticks_round z
  rw [le_div_iff₀ tick_pos, sub_le_iff_le_add, div_le_iff₀ tick_pos, add_mul, one_mul] at h
  rw [abs_le]; exact ⟨neg_le_sub_iff_le_add.mpr h.1, (sub_nonpos.mpr h.2).trans tick_pos.le⟩

def TwoSize (m : ℕˢ) : Prop := ∃ b : ℕˢ, m = 2^b

namespace TwoSize
variable {m m' : ℕˢ}

lemma pos : TwoSize m → 0 < m := by
  (suffices q0 : ∀ {x2 : ℕ}, (∃ (b : ℕ), x2 = Nat.cast (nat_lit 2) ^ b) → @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q19 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q17 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 m q2) => have q10 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _
        (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q5) q9 :) :);
        have q11 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) ((fun b => m = 2 ^ b : (Obj.El (fixed ℕ) → Prop)) :) (fun i b => q2 i = Nat.cast 2 ^ b :) (@Transfer.tr_std q1 Type ℕ) q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ m _ q2 q12 q3 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (Transfer.finish _ _ (Transfer.tr_arrow (TwoSize m) _ _ _ q11 q14) (fun (q15 : ShelfModel.Sample) => @q0
        (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
      exact Transfer.doneClose _ _ q19); clear m pos; intro m)
  rintro ⟨_,rfl⟩
  positivity

lemma mul : TwoSize m → TwoSize m' → TwoSize (m*m') := by
  (suffices q0 : ∀ {m m' : ℕ}, (∃ (b : ℕ), m = Nat.cast (nat_lit 2) ^ b) → (∃ (b : ℕ), m' = Nat.cast (nat_lit 2) ^ b) → ∃ (b : ℕ), m * m' = Nat.cast (nat_lit 2) ^ b from (by
      set_option backward.isDefEq.respectTransparency false in
      have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q12 := (fun (q6 : Obj.El (fixed ℕ)) (q7 : Reidx q1) (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q7.stage q6 q8) =>
        have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q6) _ (@Transfer.Prog.models_push _ _ _ _ _ q6 _ q8 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Transfer.tr_std _ ℕ _)) q9) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q7) q11 :) :); have q13 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) ((fun b => m = 2 ^ b : (Obj.El (fixed ℕ) → Prop)) :) (fun i b =>
        q2 i = Nat.cast 2 ^ b :) (@Transfer.tr_std q1 Type ℕ) q12 :); have q36 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m' q4) => have q20 := (fun (q14 : Obj.El (fixed ℕ)) (q15 : Reidx q1) (q16 : ShelfModel.Sample → ℕ)
        (q17 : Rep q15.stage q14 q16) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q14) _ (@Transfer.Prog.models_push _ _ _ _ _ q14 _ q16 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _)) q17) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q5 q15) q18 :) :); have q21 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) ((fun b => m' = 2 ^ b : (Obj.El
        (fixed ℕ) → Prop)) :) (fun i b => q4 i = Nat.cast 2 ^ b :) (@Transfer.tr_std q1 Type ℕ) q20 :); have q30 := (fun (q22 : Obj.El (fixed ℕ)) (q23 : Reidx q1) (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q23.stage q22 q24) =>
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q3 q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m' _
        (fun i => q4 (q23.run i)) q26 (Rep.reidx q5 q23) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat m m') _ q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q22) _ (@Transfer.Prog.models_push _ _ _ _ _ q22 _ q24 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std _ ℕ _)) q25) :);
        (Transfer.tr_eq _ _ _ _ _ _ q28 q29 :) :); have q31 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) ((fun b => m * m' = 2 ^ b : (Obj.El (fixed ℕ) → Prop)) :) (fun i b => q2 i * q4 i = Nat.cast 2 ^ b :)
        (@Transfer.tr_std q1 Type ℕ) q30 :); have q32 := (Transfer.tr_arrow (TwoSize m') (TwoSize (m * m')) _ _ q21 q31 :); have q34 := (fun (q33 : ShelfModel.Sample) => @q0 (q2 q33) (q4 q33) :); have q35 := (Transfer.finish _ _
        (Transfer.tr_arrow (TwoSize m) _ _ _ q13 q32) q34 :); (Transfer.doneBase q1 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :)
      exact Transfer.doneClose _ _ q40); clear m m' mul; intro m m')
  rintro ⟨i,rfl⟩ ⟨j,rfl⟩
  exact ⟨i+j,(pow_add ..).symm⟩

lemma pow (k : ℕ) : TwoSize m → TwoSize (m^k) := by
  (suffices q0 : ∀ {m : ℕ}, (∃ (b : ℕ), m = Nat.cast (nat_lit 2) ^ b) → ∃ (b : ℕ), m ^ k = Nat.cast (nat_lit 2) ^ b from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q10 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q5) q9 :) :); have q11 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) ((fun b => m = 2 ^ b : (Obj.El (fixed ℕ) → Prop)) :) (fun i b =>
        q2 i = Nat.cast 2 ^ b :) (@Transfer.tr_std q1 Type ℕ) q10 :); have q19 := (fun (q12 : Obj.El (fixed ℕ)) (q13 : Reidx q1) (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q13.stage q12 q14) => have q16 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow k m) _ q16 :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q12) _ (@Transfer.Prog.models_push _ _ _ _ _ q12 _ q14 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage)
        (@Transfer.tr_std _ ℕ _)) q15) :); (Transfer.tr_eq _ _ _ _ _ _ q17 q18 :) :); have q20 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) ((fun b => m ^ k = 2 ^ b : (Obj.El (fixed ℕ) → Prop)) :) (fun i b => q2 i ^ k = Nat.cast 2 ^ b :)
        (@Transfer.tr_std q1 Type ℕ) q19 :); have q21 := (Transfer.tr_arrow (TwoSize m) (TwoSize (m ^ k) :) _ _ q11 q20 :); have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => @q0 (q2 q22)) :);
        (Transfer.doneBase q1 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
      exact Transfer.doneClose _ _ q26); clear m pow; intro m)
  rintro ⟨i,rfl⟩
  exact ⟨i*k,(pow_mul ..).symm⟩

lemma dvd : TwoSize m → TwoSize m' → (m : ℝˢ) ≤ m' → m ∣ m' := by
  (suffices q0 : ∀ {x3 : ℕ}, ∀ {x4 : ℕ}, (∃ (b : ℕ), x3 = Nat.cast (nat_lit 2) ^ b) → (∃ (b : ℕ), x4 = Nat.cast (nat_lit 2) ^ b) → (@LE.le ℝ _ (Nat.cast x3) (Nat.cast x4)) → @Dvd.dvd ℕ (@semigroupDvd ℕ Nat.instMonoid.toSemigroup) x3 x4 from
     (by
      set_option backward.isDefEq.respectTransparency false in
      have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q12 := (fun (q6 : Obj.El (fixed ℕ)) (q7 : Reidx q1) (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q7.stage q6 q8) =>
        have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q6) _ (@Transfer.Prog.models_push _ _ _ _ _ q6 _ q8 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Transfer.tr_std _ ℕ _)) q9) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q7) q11 :) :); have q13 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) ((fun b => m = 2 ^ b : (Obj.El (fixed ℕ) → Prop)) :) (fun i b =>
        q2 i = Nat.cast 2 ^ b :) (@Transfer.tr_std q1 Type ℕ) q12 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast m) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q23 :); have q34 := (fun
        (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m' q4) => have q20 := (fun (q14 : Obj.El (fixed ℕ)) (q15 : Reidx q1) (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q15.stage q14 q16) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q14) _ (@Transfer.Prog.models_push _ _ _ _ _ q14 _ q16 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _)) q17) :);
        (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q5 q15) q18 :) :); have q21 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) ((fun b => m' = 2 ^ b : (Obj.El (fixed ℕ) → Prop)) :) (fun i b => q4 i = Nat.cast 2 ^ b :)
        (@Transfer.tr_std q1 Type ℕ) q20 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m' _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast m') _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast m') _ (fun i => Nat.cast (q4 i)) q24 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q27 :); have q29 := (Transfer.tr_arrow _ _ _ _ q28 (@Transfer.tr_rewrite q1 _ _ (@internal_dvd ℕ _ m m') _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ m' _ q4 q22 q5))) :);
        have q30 := (Transfer.tr_arrow (TwoSize m) _ _ _ q13 (Transfer.tr_arrow (TwoSize m') _ _ _ q21 q29) :); have q32 := (fun (q31 : ShelfModel.Sample) => @q0 (q2 q31) (q4 q31) :); (Transfer.doneBase q1 _
        (Transfer.finish _ _ q30 q32) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
      exact Transfer.doneClose _ _ q38); clear m m' dvd; intro m m')
  rintro ⟨i,rfl⟩ ⟨j,rfl⟩ le
  rw [Nat.cast_le, Nat.pow_le_pow_iff_right (by decide)] at le
  exact pow_dvd_pow _ le

lemma qn (i : ℕ) : TwoSize (QN i) := ⟨Qbits i,rfl⟩

end TwoSize


/-- Working capacity bound multiplier base. -/
abbrev pasFuel : ℝˢ := Q 25000000

def Vol (m : ℕˢ) : Prop := (m : ℝˢ) ≼ₐ[pasFuel] pencilWidth

lemma TwoSize.dvd_cabin {m : ℕˢ} (h : TwoSize m) (hm : Vol m) :
    m ∣ pencilWidthN * pencilWidthN :=
  h.dvd ((qn _).mul (qn _)) (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (Hy ℝ) := hnatCast pencilWidthN
                                            let q3 := q2 * q2
                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                            have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                            let q10 := Tropic.Step.two q6
                                            let q11 := Q 1000000000
                                            let q12 := Tropic.Op.sub q6 (hnatCast m) q3
                                            let q13 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q11) fun h => q2)) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q3) fun h => hnatCast m) (Tropic.fork q6 5 (fun h => Tropic.Op.sub q6 q2 q11) fun h => q12)) }
                                            have q14 := Tropic.spot_intro q6 q13 5 (Tropic.Op.sub q6 q2 q11) 15 rfl rfl
                                            have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q6 q13 1 q11 15 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q2 15 rfl rfl) (Tropic.Op.subRow q6 q2 q11)
                                            have q16 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                            have q18 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q11) (@QN_cast _))
                                            have q21 := fun (q9 : ¬Tropic.Cmp q6 q10 q11 q2) => have q17 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 2 q2 15 rfl rfl) q9 :); have q19 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q17 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q14 q18) :);
                                              (Tropic.Lin.finish q6 q13 true q11 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q6 _ 1 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 15 2))) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q19) 0 (@Tropic.checked q6 q13 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q11) (@And.left _ _
                                              (@Q_large _))) :)
                                            have q22 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000 rfl
                                            have q23 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 25000000) q11 (Tropic.Step.one q6)) (@Iff.refl _) (Q_gap q22)
                                            have q24 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q23)
                                            have q25 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q13 2 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 q3 15 rfl rfl) (@Eq.refl (Hy ℝ) q3)
                                              (Tropic.Step.prod_nz q6 q2 q2 q3 rfl q24 q24)
                                            have q26 := Tropic.Mag.ofUnit _ _ (Q 25000000) _ (Tropic.Mag.negUnit _ _ _ q25)
                                            have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 _ 15 rfl rfl))) _ q26
                                            have q28 := Tropic.spot_intro q6 q13 4 (hnatCast m) 15 rfl rfl
                                            have q30 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q12 _ (Tropic.spot_intro q6 q13 6 q12 15 rfl rfl) q3 _
                                              (Tropic.spot_intro q6 q13 3 q3 15 rfl rfl) _ _ q28 (@Tropic.Op.subRow q6 _ q3)))
                                            have q31 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q6 q13 3 q3 15 rfl rfl) (Tropic.Step.square q6 q2 q3 rfl)
                                            have q43 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q12 _ (Tropic.spot_intro q6 q13 6 q12 15 rfl rfl) q3 _
                                              (Tropic.spot_intro q6 q13 3 q3 15 rfl rfl) _ _ q28 (@Tropic.Op.subRow q6 _ q3)))
                                            have q51 := fun (q49 : Tropic.Good q6 true true q3) => have q50 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q6 q2 q3 rfl) q49 :); (Tropic.Step.prod_nz q6 q2 q2 q3 rfl q24 q24 q50 :)
                                            have q57 := Tropic.spot_intro q6 q13 0 (Tropic.Step.one q6) 15 rfl rfl
                                            have q58 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 15 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.times
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 15 3)))))))) 15 rfl rfl
                                            have q60 := fun (q1 : ¬hnatCast m ≤ q3) => have q34 := (fun (q33 : Tropic.Good q6 true true q12) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3) q33) :); have q36 := (fun
                                              (q29 : ¬Tropic.Cmp q6 q10 q12 (hnatCast m)) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q28 q29)
                                              (Tropic.Pack.spot (Nat.pow 15 3)) q31 :); (Tropic.Lin.finish q6 q13 true q12 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q6 q13 6 q12 15 rfl rfl) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))
                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q32) 0
                                              (@Tropic.checked q6 q13 _ 15 rfl rfl) q34 :) :); have q39 := (fun (q37 : Tropic.Good q6 false false q12) => have q38 := (@Iff.mpr _ (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6
                                              (hnatCast m) q3) (Tropic.Step.of_zero _ _ true q37) :); (q1 q38 :) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q39 :);
                                              have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ (Tropic.spot_intro q6 q13 1 q11 15 rfl rfl) hm q40 (Tropic.Mag.rootMark q6 (Q 25000000)) :); have q46 := (fun
                                              (q44 : ¬Tropic.Good q6 true false q12) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q6 (hnatCast m) q3) (@Tropic.Step.sign_cover q6 q12 q44)) :); have q47 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _
                                              (Tropic.spot_intro q6 q13 6 q12 15 rfl rfl) (Classical.byContradiction q46) :); have q53 := (fun (q42 : ¬Tropic.Cmp q6 q10 q3 (hnatCast m)) => have q48 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q28 q42) (Tropic.Pack.spot (Nat.pow 15 6)) q47 :); (Tropic.Lin.finish q6 q13 true q3 true
                                              (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q6 q13 3 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                              (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.spot
                                              (Nat.pow 15 6)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q48) 0 (@Tropic.checked q6 q13 _ 15 rfl rfl) q51 :) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro q6 q13 3 q3 15 rfl rfl) _ _ q28 (Classical.byContradiction q53) (Tropic.Step.prod_nz q6 q2 q2 q3 rfl q24 q24) (Tropic.Mag.twoMark q6 (Q 25000000)) :);
                                              have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ q10 q11 _ (Tropic.spot_intro q6 q13 1 q11 15 rfl rfl) q2 _
                                              (Tropic.spot_intro q6 q13 2 q2 15 rfl rfl) (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q6 _)) 2) _ q54 :); have q56 := (Tropic.Mag.plus _ _ _ _ q27 _
                                              (Tropic.Mag.plus _ _ _ _ q41 _ q55) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ (Tropic.spot_intro q6 q13 1 q11 15 rfl rfl) q23 q8 _ q56 q58 :); (Tropic.Mag.finish _ _ q59 :)
                                            exact Classical.byContradiction q60))

lemma vol_volLong : Vol volLong := by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000 rfl
                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                       let q5 := Q 25000000
                                       have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 1000000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                       let q8 := Q 10000000
                                       have q10 := fun (q7 : Tropic.Good q4 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (@And.left _ _ (@Q_large _))
                                         (Tropic.Step.of_zero q4 q8 true q7)
                                       let q11 : (Hy ℝ) := hnatCast volLong
                                       let q12 := q8 ^ 20
                                       let q13 := pencilWidth * q12
                                       have q14 := Tropic.spot_intro q4 ({ base := 89, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q11) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                             (fun h => q12) fun h => q13))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                         (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q11 q13))) }) 2 q8 89 rfl rfl
                                       have q15 := Tropic.spot_intro q4 ({ base := 89, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q11) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                             (fun h => q12) fun h => q13))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                         (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q11 q13))) }) 3 q12 89 rfl rfl
                                       have q16 := Tropic.Mag.ofPow _ _ _ _ q14 _ _ q15 _ (@Eq.refl (Obj.El (fixed ℝ)) q12) q10
                                       let q17 := Tropic.Mag.join q4 q5 q8
                                       have q21 := fun (q18 : Tropic.Good q4 false false q12) => have q19 := (Tropic.Step.of_zero q4 q8 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q8 q12 19 (@Eq.refl (Obj.El (fixed ℝ)) q12)) q18) :);
                                         (@Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (@And.left _ _ (@Q_large _)) q19 :)
                                       have q22 := Tropic.Step.prod_nz q4 (Q 1000000000) q12 q13 rfl (Tropic.Step.cmp_z _ _ _ _ q6) q21
                                       have q23 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 89 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q4 _ 4 q13 89 rfl rfl) rfl q22
                                       have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q16) _ (Tropic.Mag.ofUnit _ _ q17 _ q23)
                                       have q25 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q17)
                                       have q26 := Tropic.spot_intro q4 ({ base := 89, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q11) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                             (fun h => q12) fun h => q13))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                         (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q11 q13))) }) 5 (Tropic.Step.cost q4 q8) 89 rfl rfl
                                       have q27 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q26 q25) 20
                                       let q29 := Tropic.Step.two q4
                                       have q30 := Tropic.spot_intro q4 ({ base := 89, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q11) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                             (fun h => q12) fun h => q13))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                         (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q11 q13))) }) 9 (Tropic.Op.sub q4 q11 q13) 89 rfl rfl
                                       have q31 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q11 q13) volLong_real)
                                       have q32 := Tropic.spot_intro q4 ({ base := 89, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q11) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                             (fun h => q12) fun h => q13))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                         (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q11 q13))) }) 4 q13 89 rfl rfl
                                       have q41 := Tropic.spot_intro q4 ({ base := 89, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q11) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                             (fun h => q12) fun h => q13))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                         (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q11 q13))) }) 1 q11 89 rfl rfl
                                       have q45 := Tropic.spot_intro q4 ({ base := 89, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q11) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                             (fun h => q12) fun h => q13))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                         (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q11 q13))) }) 0 (Q 1000000000) 89 rfl rfl
                                       have q46 := Tropic.checked q4 ({ base := 89, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q11) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                          (fun h => q12) fun h => q13))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                         (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q11 q13))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 89 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 2)) 20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 3))))
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 0)) (Tropic.Pack.spot (Nat.pow 89 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 4))))) (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 5))) 20) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 89 2)))) 20) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 1)))))))) 89 rfl rfl
                                       have q50 := fun (q48 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q48)
                                       have q51 := @Nat.le_of_ble_eq_true (Nat.succ 10000000) 25000000 rfl
                                       have q52 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q5 (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q51)
                                       have q53 := Tropic.spot_intro q4 ({ base := 89, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q11) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                             (fun h => q12) fun h => q13))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                         (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q11 q13))) }) 7 q5 89 rfl rfl
                                       have q54 := Tropic.spot_intro q4 ({ base := 89, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q11) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                             (fun h => q12) fun h => q13))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                         (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q11 q13))) }) 8 (Tropic.Step.cost q4 q5) 89 rfl rfl
                                       have q55 := Tropic.Mag.weak _ _ _ q29 _ _ q53 _ _ q54 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q4 q17)
                                       have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q17 q5 _ (@Tropic.spot_intro q4 _ 8 _ 89 rfl rfl) (@Tropic.Mag.leftMark q4 q17 q5 q8 (Tropic.Mag.rootMark q4 q17))) _ q55
                                       have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q17 _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 6 _ 89 rfl rfl))) _ q56
                                       have q58 := Tropic.spot_intro q4 ({ base := 89, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q11) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                             (fun h => q12) fun h => q13))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                         (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q11 q13))) }) 6 (Tropic.Step.one q4) 89 rfl rfl
                                       have q59 := Tropic.checked q4 ({ base := 89, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q11) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                          (fun h => q12) fun h => q13))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                         (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q11 q13))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 89 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 8))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 7))))))) 89 rfl rfl
                                       have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ q58 _ _ q53 q52 q50 _ q57 q59
                                       have q62 := fun (q1 : ¬Vol volLong) => have q38 := (fun (q35 : Tropic.Good q4 true true q11) => have q36 := (Tropic.Step.sign_zero q4 q11 (trop_hnatCast volLong) q35 :); (Tropic.Step.cmp_z q4 q5 q11
                                         (Q 1000000000) q1 q36 :) :); have q40 := (fun (q28 : ¬Tropic.Cmp q4 q29 q11 q13) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 4)))
                                         (Tropic.Lin.ofSmall _ _ true _ true _ _ q32 q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 9))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q30 q31) :); have q34 := (Tropic.Lin.plus _ _ _ _ _
                                         (@Tropic.Lin.ofZero q4 _ _ q11 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 9 _ 89 rfl rfl) q13 _ (@Tropic.spot_intro q4 _ 4 q13 89 rfl rfl) q11 _ (@Tropic.spot_intro q4 _ 1 q11 89 rfl rfl)
                                         (@Tropic.Op.subRow q4 q11 q13))) _ q33 :); (Tropic.Lin.finish q4 ({ base := 89, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q11) (Tropic.fork q4 2
                                                                                                               (fun h => q8) (Tropic.fork q4 3 (fun h => q12) fun h => q13))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h =>
                                         Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q11 q13))) }) true q11 true
                                         (Tropic.Pack.spot (Nat.pow 89 1)) (@Tropic.spot_intro q4 _ 1 q11 89 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 9)) (Tropic.Pack.spot (Nat.pow 89 4)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 9))))) q34 0
                                         (@Tropic.checked q4 _ _ 89 rfl rfl) q38 :) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ q32 (Classical.byContradiction q40) (Tropic.Step.cmp_z q4 q5 q11 (Q 1000000000) q1)
                                         (Tropic.Mag.twoMark q4 q17) :); have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ q17 _ (@Tropic.Mag.weak q4 _ q17 _ q8 _ q14 _ _ q26 (@Tropic.Step.cost_lb q4 q8) q10
                                         (@Tropic.Mag.twoMark q4 q17)) 20) _ q42 :); have q44 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q27 _ q43) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q45 _ _ q41 q1
                                         (Tropic.Step.cmp_z _ _ _ _ q6) _ q44 q46 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q60) :)
                                       exact Classical.byContradiction q62)
lemma vol_volExtra : Vol volExtra := by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000 rfl
                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                         let q5 := Q 25000000
                                         have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 1000000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                         let q8 := Q 10000000
                                         let q9 := q8 ^ 21
                                         have q13 := fun (q7 : Tropic.Good q4 false false q8) => have q10 := (Tropic.Step.of_zero q4 q9 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 q8 q9 20 rfl) q7) :); have q11 := (Iff.mp
                                           (Tropic.Step.pow_odd q4 q8 q9 10 rfl true) q10 :); (@Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (@And.left _ _ (@Q_large _)) q11 :)
                                         let q14 : (Hy ℝ) := hnatCast volExtra
                                         let q15 := pencilWidth * q9
                                         have q16 := Tropic.spot_intro q4 ({ base := 93, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q14) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                               (fun h => q9) fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                           (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q14 q15))) }) 2 q8 93 rfl rfl
                                         have q17 := Tropic.spot_intro q4 ({ base := 93, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q14) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                               (fun h => q9) fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                           (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q14 q15))) }) 3 q9 93 rfl rfl
                                         have q18 := Tropic.Mag.ofPow _ _ _ _ q16 _ _ q17 _ (@Eq.refl (Obj.El (fixed ℝ)) q9) q13
                                         let q19 := Tropic.Mag.join q4 q5 q8
                                         have q22 := fun (q20 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                           (Tropic.Step.pow_odd q4 q8 q9 10 rfl true) (@Tropic.Step.of_zero q4 q9 _ q20))
                                         have q23 := Tropic.Step.prod_nz q4 (Q 1000000000) q9 q15 rfl (Tropic.Step.cmp_z _ _ _ _ q6) q22
                                         have q24 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 93 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro q4 _ 4 q15 93 rfl rfl) rfl q23
                                         have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q18) _ (Tropic.Mag.ofUnit _ _ q19 _ q24)
                                         have q26 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q19)
                                         have q27 := Tropic.spot_intro q4 ({ base := 93, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q14) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                               (fun h => q9) fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                           (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q14 q15))) }) 5 (Tropic.Step.cost q4 q8) 93 rfl rfl
                                         have q28 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q27 q26) 21
                                         let q30 := Tropic.Step.two q4
                                         have q31 := Tropic.spot_intro q4 ({ base := 93, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q14) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                               (fun h => q9) fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                           (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q14 q15))) }) 9 (Tropic.Op.sub q4 q14 q15) 93 rfl rfl
                                         have q32 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q14 q15) volExtra_real)
                                         have q33 := Tropic.spot_intro q4 ({ base := 93, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q14) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                               (fun h => q9) fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                           (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q14 q15))) }) 4 q15 93 rfl rfl
                                         have q42 := Tropic.spot_intro q4 ({ base := 93, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q14) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                               (fun h => q9) fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                           (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q14 q15))) }) 1 q14 93 rfl rfl
                                         have q46 := Tropic.spot_intro q4 ({ base := 93, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q14) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                               (fun h => q9) fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                           (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q14 q15))) }) 0 (Q 1000000000) 93 rfl rfl
                                         have q47 := Tropic.checked q4 ({ base := 93, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q14) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                            (fun h => q9) fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                           (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q14 q15))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 93 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 2)) 21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 3))))
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4))))) (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 5))) 21) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 93 2)))) 21) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1)))))))) 93 rfl rfl
                                         have q51 := fun (q49 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q49)
                                         have q52 := @Nat.le_of_ble_eq_true (Nat.succ 10000000) 25000000 rfl
                                         have q53 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q5 (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q52)
                                         have q54 := Tropic.spot_intro q4 ({ base := 93, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q14) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                               (fun h => q9) fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                           (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q14 q15))) }) 7 q5 93 rfl rfl
                                         have q55 := Tropic.spot_intro q4 ({ base := 93, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q14) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                               (fun h => q9) fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                           (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q14 q15))) }) 8 (Tropic.Step.cost q4 q5) 93 rfl rfl
                                         have q56 := Tropic.Mag.weak _ _ _ q30 _ _ q54 _ _ q55 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q4 q19)
                                         have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q19 q5 _ (@Tropic.spot_intro q4 _ 8 _ 93 rfl rfl) (@Tropic.Mag.leftMark q4 q19 q5 q8 (Tropic.Mag.rootMark q4 q19))) _ q56
                                         have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q19 _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 6 _ 93 rfl rfl))) _ q57
                                         have q59 := Tropic.spot_intro q4 ({ base := 93, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q14) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                               (fun h => q9) fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                           (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q14 q15))) }) 6 (Tropic.Step.one q4) 93 rfl rfl
                                         have q60 := Tropic.checked q4 ({ base := 93, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q14) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3
                                                                            (fun h => q9) fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5)
                                           (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 q14 q15))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 93 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 8))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 7))))))) 93 rfl rfl
                                         have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ q59 _ _ q54 q53 q51 _ q58 q60
                                         have q63 := fun (q1 : ¬Vol volExtra) => have q39 := (fun (q36 : Tropic.Good q4 true true q14) => have q37 := (Tropic.Step.sign_zero q4 q14 (trop_hnatCast volExtra) q36 :);
                                           (Tropic.Step.cmp_z q4 q5 q14 (Q 1000000000) q1 q37 :) :); have q41 := (fun (q29 : ¬Tropic.Cmp q4 q30 q14 q15) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 93 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q33 q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 9))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q31 q32) :);
                                           have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q14 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 9 _ 93 rfl rfl) q15 _ (@Tropic.spot_intro q4 _ 4 q15 93 rfl rfl) q14 _
                                           (@Tropic.spot_intro q4 _ 1 q14 93 rfl rfl) (@Tropic.Op.subRow q4 q14 q15))) _ q34 :); (Tropic.Lin.finish q4
                                           ({ base := 93, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Q 1000000000) fun h => q14) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3 (fun h => q9) fun h => q15)))
                                                (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.one q4) (Tropic.fork q4 7 (fun h => q5) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5) fun h =>
                                           Tropic.Op.sub q4 q14 q15))) }) true q14 true (Tropic.Pack.spot (Nat.pow 93 1)) (@Tropic.spot_intro q4 _ 1 q14 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 93 9)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 93 9))))) q35 0 (@Tropic.checked q4 _ _ 93 rfl rfl) q39 :) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ q33 (Classical.byContradiction q41)
                                           (Tropic.Step.cmp_z q4 q5 q14 (Q 1000000000) q1) (Tropic.Mag.twoMark q4 q19) :); have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ q19 _ (@Tropic.Mag.weak q4 _ q19 _ q8 _ q16 _ _ q27
                                           (@Tropic.Step.cost_lb q4 q8) q13 (@Tropic.Mag.twoMark q4 q19)) 21) _ q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q28 _ q44) :);
                                           have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q42 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q45 q47 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q61) :)
                                         exact Classical.byContradiction q63)

lemma twoSize_volLong : TwoSize volLong :=
  (TwoSize.qn _).mul ((TwoSize.qn _).pow _)

lemma twoSize_volExtra : TwoSize volExtra :=
  (TwoSize.qn _).mul ((TwoSize.qn _).pow _)

lemma volLong_dvd : volLong ∣ pencilWidthN * pencilWidthN :=
  twoSize_volLong.dvd_cabin vol_volLong

lemma volExtra_dvd : volExtra ∣ pencilWidthN * pencilWidthN :=
  twoSize_volExtra.dvd_cabin vol_volExtra

example : (volLong : ℝˢ) ≺ₐ[Q 1000000] volExtra := by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := Q 1000000
                                                       let q3 : (Hy ℝ) := hnatCast volLong
                                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                       have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                       let q12 := Tropic.Step.two q6
                                                       let q13 := Q 10000000
                                                       let q14 := q13 ^ 21
                                                       let q15 := pencilWidth * q14
                                                       let q16 := Q 1000000000
                                                       let q17 := q13 ^ 20
                                                       let q18 := pencilWidth * q17
                                                       let q19 : (Tropic.Basis q6) := { base := 59, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q13) (Tropic.fork q6 2 (fun h =>
                                                                                          hnatCast volExtra) (Tropic.fork q6 3 (fun h => q3) fun h => q14))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q16) (Tropic.fork q6 6 (fun h => q15)
                                                         fun h => q17)) (Tropic.fork q6 8 (fun h => q18) (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 (hnatCast volExtra) q15) fun h => Tropic.Op.sub q6 q3 q18))) }
                                                       have q20 := Tropic.spot_intro q6 q19 9 (Tropic.Op.sub q6 (hnatCast volExtra) q15) 59 rfl rfl
                                                       have q21 := Tropic.spot_intro q6 q19 2 (hnatCast volExtra) 59 rfl rfl
                                                       have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q6 q19 6 q15 59 rfl rfl) _ _ q21 (Tropic.Op.subRow q6 (hnatCast volExtra) q15)
                                                       have q23 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzNeg _ _ _ q22)
                                                       have q24 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q15) volExtra_real)
                                                       have q27 := @Nat.le_of_ble_eq_true (Nat.succ 10000000) 1000000000 rfl
                                                       have q28 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q16 (Tropic.Step.one q6)) (@Iff.refl _) (Q_gap q27)
                                                       have q30 := @Nat.le_of_ble_eq_true (Nat.succ 1000000) 10000000 rfl
                                                       have q31 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q13 (Tropic.Step.one q6)) (@Iff.refl _) (Q_gap q30)
                                                       have q33 := fun (q29 : Tropic.Good q6 false false q14) => have q32 := (@Iff.mp (Tropic.Good q6 false false q14) (Tropic.Good q6 false false q13)
                                                         (Tropic.Step.pow_zero_link q6 q13 q14 20 rfl) q29 :); (Tropic.Step.cmp_z _ _ _ _ q31 q32 :)
                                                       let q35 := Tropic.Step.zero q6
                                                       have q37 := fun (q34 : ¬Tropic.Good q6 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q35 q16) (@And.left _ _ (@Q_large _))
                                                         (Tropic.Step.sign_cover _ _ q34)
                                                       have q40 := fun (q38 : ¬Tropic.Good q6 true false q14) => @Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q35 q13) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                                         (@Tropic.Step.pow_odd q6 q13 q14 10 rfl _) (@Tropic.Step.sign_cover q6 q14 q38))
                                                       have q41 := Tropic.Step.prod_sign q6 q16 q14 q15 rfl false false (Classical.byContradiction q37) (Classical.byContradiction q40)
                                                       have q43 := fun (q26 : Tropic.Good q6 true true q15) => Tropic.Step.prod_nz q6 q16 q14 q15 rfl (Tropic.Step.cmp_z _ _ _ _ q28) q33 (Tropic.Step.sign_zero _ _ q41 q26)
                                                       have q45 := fun (q11 : ¬Tropic.Cmp q6 q12 q15 (hnatCast volExtra)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))
                                                         (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q11) (Tropic.Pack.spot (Nat.pow 59 9)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q20 q24) :);
                                                         (Tropic.Lin.finish q6 q19 true q15 true (Tropic.Pack.spot (Nat.pow 59 6)) (@Tropic.spot_intro q6 _ 6 q15 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 9)) (Tropic.Pack.spot (Nat.pow 59 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 59 2))) (Tropic.Pack.spot (Nat.pow 59 9)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q25) 0 (@Tropic.checked q6 q19 _ 59 rfl rfl) q43 :)
                                                       have q46 := Tropic.Step.prod_nz q6 q16 q14 q15 rfl (Tropic.Step.cmp_z _ _ _ _ q28) q33
                                                       have q47 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q46
                                                       have q50 := Tropic.Mag.ofUnit _ _ q2 _ (@Tropic.Mag.negUnit q6 q19 _ (@Tropic.Mag.ofPow q6 q19 q13 _ (@Tropic.spot_intro q6 q19 1 q13 59 rfl rfl) q14 _
                                                         (@Tropic.spot_intro q6 q19 4 q14 59 rfl rfl) 21 rfl (@Tropic.Step.cmp_z q6 q2 q13 _ q31)))
                                                       have q51 := Tropic.Mag.ofUnit _ _ q2 _ (@Tropic.Mag.negUnit q6 q19 _ (@Tropic.Mag.ofMul q6 q19 q16 _ (@Tropic.spot_intro q6 q19 5 q16 59 rfl rfl) q14 _
                                                         (@Tropic.spot_intro q6 q19 4 q14 59 rfl rfl) q15 _ (Tropic.spot_intro q6 q19 6 q15 59 rfl rfl) rfl q46))
                                                       have q55 := fun (q53 : Tropic.Good q6 false false q17) => Tropic.Step.cmp_z _ _ _ _ q31 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q13 q17 19 rfl) q53)
                                                       have q56 := Tropic.Step.prod_nz q6 q16 q17 q18 rfl (Tropic.Step.cmp_z _ _ _ _ q28) q55
                                                       have q57 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q19 5 q16 59 rfl rfl) _ _ (Tropic.spot_intro q6 q19 7 q17 59 rfl rfl) _ _ (Tropic.spot_intro q6 q19 8 q18 59 rfl rfl) rfl q56
                                                       have q58 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q19 1 q13 59 rfl rfl) _ _ (Tropic.spot_intro q6 q19 7 q17 59 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q31)
                                                       have q59 := Tropic.Mag.ofUnit _ _ q2 _ q58
                                                       have q60 := Tropic.Mag.ofUnit _ _ q2 _ q57
                                                       have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 6 q15 59 rfl rfl) _ _ q21 (Classical.byContradiction q45) q46 (Tropic.Mag.twoMark q6 q2)
                                                       have q64 := Tropic.spot_intro q6 q19 10 (Tropic.Op.sub q6 q3 q18) 59 rfl rfl
                                                       have q65 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 q18) volLong_real)
                                                       have q77 := Tropic.spot_intro q6 q19 0 (Tropic.Step.one q6) 59 rfl rfl
                                                       have q78 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))))
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 1)) 21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 4))))) (Tropic.Pack.swap
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Pack.spot (Nat.pow 59 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6))))))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 1)) 20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Pack.spot (Nat.pow 59 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 59 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 59 3)))))))) 59 rfl rfl
                                                       have q80 := fun (q1 : ¬Much q2 q3 (hnatCast volExtra)) => have q10 := (fun (q9 : ¬Tropic.Cmp q6 q2 (hnatCast volExtra) q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                                                         have q48 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q6 q19 3 q3 59 rfl rfl) (Classical.byContradiction q10) q47 (Tropic.Mag.rootMark q6 q2) :);
                                                         have q49 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q2 _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 _ 59 rfl rfl))) _ q48 :);
                                                         have q52 := (Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q50 _ q51) :); have q71 := (fun (q68 : Tropic.Good q6 true true q3) => have q69 := (Tropic.Step.sign_zero q6 q3
                                                         (trop_hnatCast volLong) q68 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q10) q47 q69 :) :); have q73 := (fun (q62 : ¬Tropic.Cmp q6 q12 q3 q18) =>
                                                         have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 8 q18 59 rfl rfl) q62 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 59 8))) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 10))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q64 q65) :); have q67 := (Tropic.Lin.plus _ _ _ _ _
                                                         (@Tropic.Lin.ofZero q6 q19 _ q3 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 10 _ 59 rfl rfl) q18 _ (Tropic.spot_intro q6 q19 8 q18 59 rfl rfl) q3 _
                                                         (Tropic.spot_intro q6 q19 3 q3 59 rfl rfl) (@Tropic.Op.subRow q6 q3 q18))) _ q66 :); (Tropic.Lin.finish q6 q19 true q3 true (Tropic.Pack.spot (Nat.pow 59 3))
                                                         (Tropic.spot_intro q6 q19 3 q3 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 10)) (Tropic.Pack.spot (Nat.pow 59 8)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 59 10))))) q67 0 (@Tropic.checked q6 q19 _ 59 rfl rfl) q71 :) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q10) q47 :);
                                                         have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 3 q3 59 rfl rfl) _ _ (Tropic.spot_intro q6 q19 8 q18 59 rfl rfl) (Classical.byContradiction q73) q74
                                                         (Tropic.Mag.twoMark q6 q2) :); have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q59 _ q60) _ (Tropic.Mag.plus _ _ _ _ q61 _ q75) :);
                                                         have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ q77 _ _ (Tropic.spot_intro q6 q19 1 q13 59 rfl rfl) q31 q8 _ (Tropic.Mag.plus _ _ _ _ q52 _ q76) q78 :); (Tropic.Mag.finish _ _ q79 :)
                                                       exact Classical.byContradiction q80)

example (z : ℝˢ) (hz : z ≼ₐ[pasFuel] 1) :
    |ticks z * tick - z| ≺ₐ[Q 10000000] 1 ∧ (ticks z : ℝˢ) ≼ₐ[pasFuel] pencilWidth := by (set_option backward.isDefEq.respectTransparency false in
                                                                                          let q2 := Q 10000000
                                                                                          let q3 : (Hy ℝ) := hintCast (ticks z)
                                                                                          let q4 := |q3 * tick - z|
                                                                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                          let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                          let q8 := Tropic.Step.one q7
                                                                                          have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                                                                          let q11 := Q 25000000
                                                                                          let q12 := Q 1000000000
                                                                                          let q13 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 1000000000000) q2) q11) q12
                                                                                          have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q13)
                                                                                          have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                                                                          let q16 := Igneous.expU 5119
                                                                                          let q17 := q2 ^ 22
                                                                                          let q18 := pencilWidth * q17
                                                                                          let q19 := Tropic.Op.inv q7 q18
                                                                                          let q20 := shearBase / q18
                                                                                          let q21 : (Hy ℝ) := hintCast drive
                                                                                          let q22 := Tropic.Op.sub q7 q21 q20
                                                                                          let q23 := q21 / shearBase
                                                                                          let q24 := Tropic.Op.inv q7 q16
                                                                                          let q25 := Tropic.Op.sub q7 q3 (z / tick)
                                                                                          let q26 := Tropic.Step.zero q7
                                                                                          let q27 : (Tropic.Basis q7) := { base := 119, env := Tropic.fork q7 17 (Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0
                                                                                                                             (fun h => q8) fun h => q16) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q2) fun h => q2)) (Tropic.fork q7 5
                                                                                                                             (Tropic.fork q7 4 (fun h => q17) fun h => q12) (Tropic.fork q7 6 (fun h => q18) (Tropic.fork q7 7 (fun h => q19)
                                                                                                                             fun h => q20)))) (Tropic.fork q7 12 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => Tropic.Step.cost q7 q12)
                                                                                                                             fun h => q22) (Tropic.fork q7 11 (fun h => q11) fun h => Tropic.Step.cost q7 q11)) (Tropic.fork q7 14
                                                                                                                             (Tropic.fork q7 13 (fun h => Q 1000000000000) fun h => Tropic.Step.cost q7 (Q 1000000000000)) (Tropic.fork q7 15
                                                                                                                             (fun h => q21) (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7 tick q23) fun h => q23))))) (Tropic.fork q7 26
                                                                                            (Tropic.fork q7 21 (Tropic.fork q7 19 (Tropic.fork q7 18 (fun h => tick) fun h => q3) (Tropic.fork q7 20 (fun h => z) fun h =>
                                                                                            Tropic.Op.inv q7 tick)) (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => z / tick) fun h => q24) (Tropic.fork q7 24 (fun h => q25) (Tropic.fork q7 25
                                                                                            (fun h => z / tick - 1) fun h => Tropic.Op.sub q7 (z / tick - 1) q3)))) (Tropic.fork q7 30 (Tropic.fork q7 28 (Tropic.fork q7 27 (fun h =>
                                                                                            Tropic.Op.neg q7 (q3 * tick - z)) fun h => q3 * tick - z) (Tropic.fork q7 29 (fun h => q26) fun h => Tropic.Op.sub q7 q4 (q3 * tick - z)))
                                                                                            (Tropic.fork q7 32 (Tropic.fork q7 31 (fun h => q4) fun h => Tropic.Op.sub q7 q4 (Tropic.Op.neg q7 (q3 * tick - z))) (Tropic.fork q7 33 (fun h =>
                                                                                            Tropic.Op.sub q7 q4 tick) (Tropic.fork q7 34 (fun h => q20 - 1) fun h => Tropic.Op.sub q7 (q20 - 1) q21))))) }
                                                                                          have q28 := Tropic.spot_intro q7 q27 2 (Tropic.Step.cost q7 q2) 119 rfl rfl
                                                                                          have q29 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q28 q15) 22
                                                                                          have q32 := fun (q30 : Tropic.Good q7 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 q26 q2) (@And.left _ _
                                                                                            (@Q_large _)) (Tropic.Step.of_zero q7 q2 true q30)
                                                                                          let q33 := Tropic.Step.two q7
                                                                                          have q34 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q27 3 q2 119 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q7 q2) q32
                                                                                            (Tropic.Mag.twoMark q7 q13)
                                                                                          have q35 := Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.times _ _ _ _ q34 22)
                                                                                          have q36 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000 rfl
                                                                                          have q37 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q12 q8) (@Iff.refl _) (Q_gap q36)
                                                                                          have q41 := fun (q38 : Tropic.Good q7 false false q17) => have q39 := (Tropic.Step.of_zero q7 q2 true (@Iff.mp _ _
                                                                                            (@Tropic.Step.pow_zero_link q7 q2 q17 21 rfl) q38) :); (@Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 q26 q2) (@And.left _ _
                                                                                                                                                      (@Q_large _)) q39 :)
                                                                                          have q42 := Tropic.Step.prod_nz q7 q12 q17 q18 rfl (Tropic.Step.cmp_z _ _ _ _ q37) q41
                                                                                          have q43 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q27 5 q12 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 4 q17 119 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q7 q27 6 q18 119 rfl rfl) rfl q42
                                                                                          have q44 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q27 6 q18 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 7 q19 119 rfl rfl) rfl q42
                                                                                          have q45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q43) _ (Tropic.Mag.ofUnit _ _ q13 _ q44)
                                                                                          have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q27 q13 _ (@Tropic.Mag.ofPow q7 q27 q2 _ (Tropic.spot_intro q7 q27 3 q2 119 rfl rfl) q17 _
                                                                                            (@Tropic.spot_intro q7 q27 4 q17 119 rfl rfl) 22 rfl q32)) _ q45
                                                                                          have q51 := fun (q47 : Tropic.Good q7 false false q16) => have q48 := (Iff.mpr (Tropic.Step.inv_good q7 q16 q24 rfl false false) q47 :);
                                                                                            have q49 := (Iff.mp (Tropic.Step.inv_good q7 q16 q24 rfl true true) (Tropic.Step.of_zero _ _ true q48) :);
                                                                                            (@Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q26 q16) (@And.left _ _ (@Igneous.expU_large _)) q49 :)
                                                                                          have q54 := fun (q52 : Tropic.Good q7 false false q19) => Tropic.Step.prod_nz q7 q12 q17 q18 rfl (Tropic.Step.cmp_z _ _ _ _ q37) q41 (@Iff.mp _ _
                                                                                            (@Tropic.Step.inv_good q7 q18 q19 rfl _ _) q52)
                                                                                          have q55 := Tropic.Step.prod_nz q7 q16 q19 q20 (Tropic.Op.divRow q7 q16 q18) q51 q54
                                                                                          have q56 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q27 1 q16 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 7 q19 119 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q7 q27 8 q20 119 rfl rfl) (Tropic.Op.divRow q7 q16 q18) q55
                                                                                          have q57 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q56)
                                                                                          have q58 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q27 9 _ 119 rfl rfl) (@Tropic.Mag.rightMark q7 q13 _ q12 (Tropic.Mag.rootMark q7 q13))
                                                                                          have q60 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q7 q27 _ (@Tropic.Lin.radd q7 q27 q22 _
                                                                                            (Tropic.spot_intro q7 q27 10 q22 119 rfl rfl) q20 _ (Tropic.spot_intro q7 q27 8 q20 119 rfl rfl) q21 _
                                                                                            (@Tropic.spot_intro q7 q27 15 q21 119 rfl rfl) (@Tropic.Op.subRow q7 q21 q20)))
                                                                                          have q65 := Tropic.Mag.strong _ _ q11 _ _ _ (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 5 q12 119 rfl rfl) q37 q10
                                                                                          have q67 := Tropic.spot_intro q7 q27 22 (z / tick) 119 rfl rfl
                                                                                          have q69 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.marked q7 q27 _ q2 _ q28 (@Tropic.Mag.rightMark q7 _ q11 q2 (@Tropic.Mag.rootMark q7 _))) 22
                                                                                          have q70 := Tropic.Mag.plus _ _ _ _ q69 _ (@Tropic.Mag.times q7 q27 _ _ (@Tropic.Mag.weak q7 q27 _ q33 q2 _
                                                                                            (Tropic.spot_intro q7 q27 3 q2 119 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q7 q2) q32 (@Tropic.Mag.twoMark q7 _)) 22)
                                                                                          have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q27 _ _ (@Tropic.Mag.negUnit q7 q27 _ (@Tropic.Mag.ofOne q7 q27 _
                                                                                            (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl)))) _ q70
                                                                                          have q77 := Tropic.spot_intro q7 q27 21 (Tropic.Op.inv q7 tick) 119 rfl rfl
                                                                                          have q79 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q7 q27 _ (@Tropic.Lin.radd q7 q27 _ _
                                                                                            (@Tropic.spot_intro q7 q27 16 _ 119 rfl rfl) q23 _ (Tropic.spot_intro q7 q27 17 q23 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 18 tick 119 rfl rfl)
                                                                                            (@Tropic.Op.subRow q7 _ q23)))
                                                                                          have q81 := Tropic.spot_intro q7 q27 16 (Tropic.Op.sub q7 tick q23) 119 rfl rfl
                                                                                          have q82 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q23) tick_def)
                                                                                          have q88 := fun (q86 : Tropic.Good q7 false false q24) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q26 q16)
                                                                                            (@And.left _ _ (@Igneous.expU_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q16 q24 rfl true true) (@Tropic.Step.of_zero q7 q24 _ q86))
                                                                                          have q94 := fun (q92 : ¬Tropic.Good q7 true false q24) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q26 q16)
                                                                                            (@And.left _ _ (@Igneous.expU_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q16 q24 rfl true true) (@Tropic.Step.sign_cover q7 q24 q92))
                                                                                          let q103 := Tropic.Mag.join q7 q11 q2
                                                                                          have q105 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q27 1 q16 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 23 q24 119 rfl rfl) rfl q51
                                                                                          have q113 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl)
                                                                                          have q114 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q103)
                                                                                          have q115 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q27 12 _ 119 rfl rfl) q114
                                                                                          have q116 := @Nat.le_of_ble_eq_true (Nat.succ 10000000) 25000000 rfl
                                                                                          have q117 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q11 q8) (@Iff.refl _) (Q_gap q116)
                                                                                          have q118 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q27 11 q11 119 rfl rfl) _ _ (@Tropic.spot_intro q7 q27 12 _ 119 rfl rfl)
                                                                                            (Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q117) (Tropic.Mag.twoMark q7 q103)
                                                                                          have q119 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q103 _ q113) _ (Tropic.Mag.plus _ _ _ _ q115 _ q118)
                                                                                          have q120 := Tropic.checked q7 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 12)))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 11))))))) 119 rfl rfl
                                                                                          have q121 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q7 q27 11 q11 119 rfl rfl) q117 q10 _ q119 q120
                                                                                          have q131 := Tropic.spot_intro q7 q27 25 (z / tick - 1) 119 rfl rfl
                                                                                          have q132 := Tropic.Lin.radd _ _ _ _ q131 _ _ (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) _ _ q67 (Tropic.Op.subRow q7 (z / tick) q8)
                                                                                          have q133 := Tropic.Lin.rzPlus _ _ _ q132 _ (@Tropic.Lin.rzPlus q7 q27 _ (@Tropic.Lin.radd q7 q27 _ _
                                                                                            (@Tropic.spot_intro q7 q27 26 _ 119 rfl rfl) q3 _ (Tropic.spot_intro q7 q27 19 q3 119 rfl rfl) _ _ q131 (@Tropic.Op.subRow q7 _ q3)) _
                                                                                            (@Tropic.Lin.radd q7 q27 q25 _ (Tropic.spot_intro q7 q27 24 q25 119 rfl rfl) _ _ q67 q3 _ (Tropic.spot_intro q7 q27 19 q3 119 rfl rfl)
                                                                                            (@Tropic.Op.subRow q7 q3 _)))
                                                                                          have q135 := Tropic.spot_intro q7 q27 26 (Tropic.Op.sub q7 (z / tick - 1) q3) 119 rfl rfl
                                                                                          have q136 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (z / tick - 1) q3)) (Tropic.Op.leSub q7 (z / tick - 1) q3) (@And.left _ _
                                                                                            (@ticks_round z))
                                                                                          have q152 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q103)
                                                                                          have q154 := Tropic.Mag.strong _ _ q103 _ _ _ (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 3 q2 119 rfl rfl) (@Iff.mp _ _
                                                                                            (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                                                                                          have q159 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q27 q103 _ (@Tropic.Mag.negUnit q7 q27 _ q43)) _ (@Tropic.Mag.plus q7 q27 q103 _
                                                                                            (@Tropic.Mag.ofUnit q7 q27 q103 _ (@Tropic.Mag.negUnit q7 q27 _ q44)) _ (@Tropic.Mag.ofUnit q7 q27 q103 _ q56))
                                                                                          have q163 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q23) tick_def)
                                                                                          have q172 := Tropic.spot_intro q7 q27 33 (Tropic.Op.sub q7 q4 tick) 119 rfl rfl
                                                                                          have q173 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 tick)) (Tropic.Op.leSub q7 q4 tick) (ticks_phase z)
                                                                                          have q178 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q27 _ (@Tropic.Lin.radd q7 q27 _ _ (@Tropic.spot_intro q7 q27 30 _ 119 rfl rfl) _ _
                                                                                            (@Tropic.spot_intro q7 q27 28 _ 119 rfl rfl) q4 _ (Tropic.spot_intro q7 q27 31 q4 119 rfl rfl) (@Tropic.Op.subRow q7 q4 _))) _
                                                                                            (@Tropic.Lin.rzNeg q7 q27 _ (@Tropic.Lin.radd q7 q27 _ _ (@Tropic.spot_intro q7 q27 32 _ 119 rfl rfl) _ _
                                                                                            (@Tropic.spot_intro q7 q27 27 _ 119 rfl rfl) q4 _ (Tropic.spot_intro q7 q27 31 q4 119 rfl rfl) (@Tropic.Op.subRow q7 q4 _)))
                                                                                          have q179 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q27 _ _ (@Tropic.spot_intro q7 q27 27 _ 119 rfl rfl) _ _
                                                                                            (@Tropic.spot_intro q7 q27 28 _ 119 rfl rfl) q26 _ (@Tropic.spot_intro q7 q27 29 q26 119 rfl rfl) (@Tropic.Op.negRow q7 _)) _ q178
                                                                                          have q180 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q26)
                                                                                          have q181 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q7 q27 29 q26 119 rfl rfl) q180
                                                                                          have q182 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q179) (Tropic.Pack.spot (Nat.pow 119 29)) q181
                                                                                          have q183 := Tropic.Lin.ofGood _ _ true q4 false _ _ (@Tropic.spot_intro q7 q27 30 _ 119 rfl rfl) (@Tropic.Op.maxX q7 _ _)
                                                                                          have q184 := Tropic.Lin.ofGood _ _ true q4 false _ _ (@Tropic.spot_intro q7 q27 32 _ 119 rfl rfl) (@Tropic.Op.maxY q7 _ _)
                                                                                          have q185 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 119 30)) q183 (Tropic.Pack.spot (Nat.pow 119 32)) q184
                                                                                          have q187 := fun (q177 : ¬Tropic.Good q7 true false q4) => Tropic.Lin.finish q7 q27 true q4 false (Tropic.Pack.spot (Nat.pow 119 31))
                                                                                            (Tropic.spot_intro q7 q27 31 q4 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.spot (Nat.pow 119 27)) (Tropic.Pack.spot (Nat.pow 119 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 29)))) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 30)) (Tropic.Pack.spot (Nat.pow 119 28))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 119 31))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 32)) (Tropic.Pack.spot
                                                                                            (Nat.pow 119 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 31))))))) (Tropic.Pack.spot (Nat.pow 119 29))) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.spot (Nat.pow 119 30)) (Tropic.Pack.spot (Nat.pow 119 32)))) (Tropic.Lin.plus _ _ _ _ _ q182 _ q185) 1
                                                                                            (@Tropic.checked q7 q27 _ 119 rfl rfl) q177
                                                                                          have q201 := @Iff.mp _ (Tropic.Good q7 true true q22) (Tropic.Op.leSub q7 q21 q20) (@And.right _ _ drive_round)
                                                                                          have q202 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q7 q27 10 q22 119 rfl rfl) q201
                                                                                          have q213 := fun (q211 : ¬Tropic.Good q7 true false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 q26 q12)
                                                                                            (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q211)
                                                                                          have q214 := Tropic.Step.prod_sign q7 q12 q17 q18 rfl false false (Classical.byContradiction q213) (Tropic.Step.pow_even q7 q2 q17 11 rfl)
                                                                                          have q215 := Iff.mpr (Tropic.Step.inv_good q7 q18 q19 rfl true false) q214
                                                                                          have q216 := Tropic.Step.prod_sign q7 q16 q19 q20 (Tropic.Op.divRow q7 q16 q18) false false (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q16 q24 rfl _ _)
                                                                                            (Classical.byContradiction q94)) q215
                                                                                          have q218 := fun (q210 : Tropic.Good q7 true true q20) => Tropic.Step.prod_nz q7 q16 q19 q20 (Tropic.Op.divRow q7 q16 q18) q51 q54
                                                                                            (Tropic.Step.sign_zero _ _ q216 q210)
                                                                                          have q223 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q27 _ _ (@Tropic.spot_intro q7 q27 34 _ 119 rfl rfl) q8 _
                                                                                            (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) q20 _ (Tropic.spot_intro q7 q27 8 q20 119 rfl rfl) (@Tropic.Op.subRow q7 q20 q8)) _
                                                                                            (@Tropic.Lin.rzPlus q7 q27 _ (@Tropic.Lin.radd q7 q27 _ _ (@Tropic.spot_intro q7 q27 35 _ 119 rfl rfl) q21 _
                                                                                            (Tropic.spot_intro q7 q27 15 q21 119 rfl rfl) _ _ (@Tropic.spot_intro q7 q27 34 _ 119 rfl rfl) (@Tropic.Op.subRow q7 _ q21)) _
                                                                                            (@Tropic.Lin.radd q7 q27 q22 _ (Tropic.spot_intro q7 q27 10 q22 119 rfl rfl) q20 _ (Tropic.spot_intro q7 q27 8 q20 119 rfl rfl) q21 _
                                                                                            (Tropic.spot_intro q7 q27 15 q21 119 rfl rfl) (@Tropic.Op.subRow q7 q21 q20)))
                                                                                          have q225 := Tropic.spot_intro q7 q27 35 (Tropic.Op.sub q7 (q20 - 1) q21) 119 rfl rfl
                                                                                          have q226 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (q20 - 1) q21)) (@Tropic.Op.leSub q7 _ q21) (@And.left _ _ drive_round)
                                                                                          have q239 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 1000000000000) q16 q8) (@Iff.refl _) (@And.right _ _ (@Igneous.expU_large _))
                                                                                          have q240 := Tropic.checked q7 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 2))) 22) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 3)))) 22)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 119 3)) 22) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 119 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 5)) (Tropic.Pack.spot
                                                                                            (Nat.pow 119 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 6)) (Tropic.Pack.spot
                                                                                            (Nat.pow 119 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 1))
                                                                                            (Tropic.Pack.spot (Nat.pow 119 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 9))))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 5)))) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 8)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                            (Nat.pow 119 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 10))))))))) 119 rfl rfl
                                                                                          have q242 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q113) _ (@Tropic.Mag.plus q7 q27 q13 _ (@Tropic.Mag.marked q7 q27 q13 q11 _
                                                                                            (@Tropic.spot_intro q7 q27 12 _ 119 rfl rfl) (@Tropic.Mag.rightMark q7 q13 _ q11 q14)) _ (@Tropic.Mag.weak q7 q27 q13 q33 q11 _
                                                                                            (Tropic.spot_intro q7 q27 11 q11 119 rfl rfl) _ _ (@Tropic.spot_intro q7 q27 12 _ 119 rfl rfl) (Tropic.Step.cost_lb q7 q11)
                                                                                            (Tropic.Step.cmp_z _ _ _ _ q117) (Tropic.Mag.twoMark q7 q13)))
                                                                                          have q243 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q7 q27 11 q11 119 rfl rfl) q117 q10 _ q242 q120
                                                                                          have q244 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q113) _ (@Tropic.Mag.plus q7 q27 q13 _ q58 _ (@Tropic.Mag.weak q7 q27 q13 q33 q12 _
                                                                                            (Tropic.spot_intro q7 q27 5 q12 119 rfl rfl) _ _ (@Tropic.spot_intro q7 q27 9 _ 119 rfl rfl) (@Tropic.Step.cost_lb q7 q12)
                                                                                            (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q7 q13)))
                                                                                          have q245 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q7 q27 5 q12 119 rfl rfl) q37 q10 _ q244 (@Tropic.checked q7 q27 _ 119 rfl rfl)
                                                                                          have q247 := Tropic.spot_intro q7 q27 13 (Q 1000000000000) 119 rfl rfl
                                                                                          have q248 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                                                                          have q249 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q27 14 _ 119 rfl rfl) q248
                                                                                          have q250 := @Nat.le_of_ble_eq_true (Nat.succ 1000000000) 1000000000000 rfl
                                                                                          have q251 := @Iff.mp _ (¬Tropic.Cmp q7 q12 (Q 1000000000000) q8) (@Iff.refl _) (Q_gap q250)
                                                                                          have q252 := Tropic.Mag.weak _ _ _ q33 _ _ q247 _ _ (@Tropic.spot_intro q7 q27 14 _ 119 rfl rfl) (Tropic.Step.cost_lb q7 (Q 1000000000000))
                                                                                            (Tropic.Step.cmp_z _ _ _ _ q251) (Tropic.Mag.twoMark q7 q13)
                                                                                          have q253 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q113) _ (Tropic.Mag.plus _ _ _ _ q249 _ q252)
                                                                                          have q254 := Tropic.checked q7 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 13)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 14)))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 13))))))) 119 rfl rfl
                                                                                          have q255 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) _ _ q247 q251 q10 _ q253 q254
                                                                                          have q257 := fun (q1 : ¬(Much q2 q4 1 ∧ Grow pasFuel q3 pencilWidth)) => have q206 := (fun (q61 : Tropic.Promo q7 true q20 q21) =>
                                                                                            have q85 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61) q55 :); have q91 := (fun (q89 : ¬Tropic.Good q7 true false q21) =>
                                                                                            Tropic.Step.promo_sign _ _ _ _ q61 (Tropic.Step.sign_cover _ _ q89) :); have q95 := (Tropic.Step.prod_sign q7 q21 q24 q23
                                                                                            (Tropic.Op.divRow q7 q21 q16) false false (Classical.byContradiction q91) (Classical.byContradiction q94) :); have q97 := (fun
                                                                                            (q84 : Tropic.Good q7 true true q23) => Tropic.Step.prod_nz _ q21 _ _ (Tropic.Op.divRow q7 q21 q16) q85 q88 (Tropic.Step.sign_zero _ _ q95 q84) :);
                                                                                            have q99 := (fun (q78 : ¬Tropic.Promo q7 true q23 tick) => have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                            (Tropic.spot_intro q7 q27 18 tick 119 rfl rfl) q78 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 18))) q80 (Tropic.Pack.spot (Nat.pow 119 16)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q81 q82) :); (Tropic.Lin.finish q7 q27 true q23 true
                                                                                            (Tropic.Pack.spot (Nat.pow 119 17)) (Tropic.spot_intro q7 q27 17 q23 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 16)) (Tropic.Pack.spot (Nat.pow 119 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 18)))))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 18))) (Tropic.Pack.spot (Nat.pow 119 16))))
                                                                                            (Tropic.Lin.plus _ _ _ _ _ q79 _ q83) 0 (@Tropic.checked q7 q27 _ 119 rfl rfl) q97 :) :); have q100 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                            (Classical.byContradiction q99) :); have q101 := (Tropic.Step.prod_nz _ q21 _ q23 (Tropic.Op.divRow q7 q21 q16) q85 q88 :);
                                                                                            have q102 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q27 18 tick 119 rfl rfl) _ _ q77 rfl (Tropic.Step.cmp_link _ q33 _ _ q100 q101) :);
                                                                                            have q104 := (Tropic.Mag.ofUnit _ _ q103 _ (Tropic.Mag.negUnit _ _ _ q102) :); have q108 := (Tropic.Mag.plus _ _ _ _
                                                                                            (@Tropic.Mag.ofUnit q7 q27 q103 _ (@Tropic.Mag.negUnit q7 q27 _ (@Tropic.Mag.ofMul q7 q27 q21 _ (Tropic.spot_intro q7 q27 15 q21 119 rfl rfl) q24 _
                                                                                            (Tropic.spot_intro q7 q27 23 q24 119 rfl rfl) q23 _ (Tropic.spot_intro q7 q27 17 q23 119 rfl rfl) (Tropic.Op.divRow q7 q21 q16) q101))) _
                                                                                            (@Tropic.Mag.ofUnit q7 q27 q103 _ (@Tropic.Mag.ofPow q7 q27 q2 _ (Tropic.spot_intro q7 q27 3 q2 119 rfl rfl) q17 _
                                                                                            (Tropic.spot_intro q7 q27 4 q17 119 rfl rfl) 22 rfl q32)) :); have q109 := (Tropic.Mag.plus _ _ _ _ q108 _ (@Tropic.Mag.plus q7 q27 q103 _
                                                                                            (@Tropic.Mag.ofUnit q7 q27 q103 _ q43) _ (@Tropic.Mag.ofUnit q7 q27 q103 _ q44)) :); have q149 := (fun (q64 : ¬Tropic.Cmp q7 q11 q3 q12) =>
                                                                                            have q123 := (fun (q68 : Tropic.Cmp q7 q33 q3 (z / tick)) => have q75 := (fun (q72 : Tropic.Good q7 false false z) =>
                                                                                            have q73 := (Tropic.Step.prod_left q7 z (Tropic.Op.inv q7 tick) (z / tick) (Tropic.Op.divRow q7 z tick) q72 :); (Tropic.Step.cmp_link _ _ _ _ q68
                                                                                            (Tropic.Step.cmp_z _ _ _ _ q64) q73 :) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 20 z 119 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) hz q75 (@Tropic.Mag.leftMark q7 _ q11 q2 (@Tropic.Mag.rootMark q7 _)) :);
                                                                                            have q106 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q27 q103 _ (@Tropic.Mag.ofMul q7 q27 z _
                                                                                            (Tropic.spot_intro q7 q27 20 z 119 rfl rfl) _ _ q77 _ _ q67 (Tropic.Op.divRow q7 z tick) (@Tropic.Step.cmp_link q7 q33 q3 _ q68
                                                                                            (Tropic.Step.cmp_z _ _ _ _ q64)))) _ (Tropic.Mag.ofUnit _ _ q103 _ q105) :); have q107 := (Tropic.Mag.plus _ _ _ _
                                                                                            (Tropic.Mag.plus _ _ _ _ q76 _ q104) _ q106 :); have q110 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q27 q103 _
                                                                                            (@Tropic.Mag.ofUnit q7 q27 q103 _ (Tropic.Mag.negUnit _ _ _ q56)) _ (@Tropic.Mag.weak q7 q27 q103 q33 q20 _
                                                                                            (Tropic.spot_intro q7 q27 8 q20 119 rfl rfl) q21 _ (Tropic.spot_intro q7 q27 15 q21 119 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q61) q55
                                                                                            (@Tropic.Mag.twoMark q7 q103))) _ (@Tropic.Mag.plus q7 q27 q103 _ (@Tropic.Mag.weak q7 q27 q103 q33 q23 _
                                                                                            (Tropic.spot_intro q7 q27 17 q23 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 18 tick 119 rfl rfl) q100 q101 (@Tropic.Mag.twoMark q7 q103)) _
                                                                                            (@Tropic.Mag.weak q7 q27 q103 q33 q3 _ (Tropic.spot_intro q7 q27 19 q3 119 rfl rfl) _ _ q67 q68 (Tropic.Step.cmp_z _ _ _ _ q64)
                                                                                            (@Tropic.Mag.twoMark q7 q103))) :); have q111 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q71 _ q107) _
                                                                                            (Tropic.Mag.plus _ _ _ _ q109 _ q110) :); have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q27 5 q12 119 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q7 q27 19 q3 119 rfl rfl) q64 (Tropic.Step.cmp_z _ _ _ _ q37) _ q111 (@Tropic.checked q7 q27 _ 119 rfl rfl) :);
                                                                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q112 q121) :) :); have q128 := (fun (q66 : ¬Tropic.Cmp q7 q33 q3 q25) =>
                                                                                            have q124 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q27 24 q25 119 rfl rfl) q66 :); have q125 := (Tropic.Lin.plus _ _ _ _
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 22))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q67 q123) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 24))) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q27 _ q3 _ (@Tropic.Lin.radd q7 q27 q25 _
                                                                                            (Tropic.spot_intro q7 q27 24 q25 119 rfl rfl) _ _ (@Tropic.spot_intro q7 q27 22 _ 119 rfl rfl) q3 _ (Tropic.spot_intro q7 q27 19 q3 119 rfl rfl)
                                                                                            (@Tropic.Op.subRow q7 q3 _))) _ q125 :); (Tropic.Lin.finish q7 q27 false q3 true (Tropic.Pack.spot (Nat.pow 119 19))
                                                                                            (Tropic.spot_intro q7 q27 19 q3 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 24))
                                                                                            (Tropic.Pack.spot (Nat.pow 119 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 24))))) q126 0 (@Tropic.checked q7 q27 _ 119 rfl rfl)
                                                                                            (Tropic.Step.cmp_z _ _ _ _ q64) :) :); have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 19 q3 119 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q7 q27 24 q25 119 rfl rfl) (Classical.byContradiction q128) (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.twoMark q7 q11) :);
                                                                                            have q142 := (fun (q139 : Tropic.Good q7 true false q25) => have q140 := (Tropic.Step.sign_zero _ _ q139 (@Iff.mp _ _ (@Tropic.Op.leSub q7 q3 _)
                                                                                            (@And.right _ _ (@ticks_round z))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) (Tropic.Step.cmp_z _ _ _ _ q64) q140 :) :);
                                                                                            have q144 := (fun (q130 : ¬Tropic.Cmp q7 q33 q25 q8) => have q134 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                            (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) q130 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 0))) q134 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 26))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q135 q136) :);
                                                                                            have q138 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q133) _ q137 :); (Tropic.Lin.finish q7 q27 true q25 false
                                                                                            (Tropic.Pack.spot (Nat.pow 119 24)) (Tropic.spot_intro q7 q27 24 q25 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 25)) (Tropic.Pack.spot (Nat.pow 119 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 22))))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 26)) (Tropic.Pack.spot (Nat.pow 119 19))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 119 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 24)) (Tropic.Pack.spot (Nat.pow 119 22)))
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 19)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 0))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 119 26))))) q138 0 (@Tropic.checked q7 q27 _ 119 rfl rfl) q142 :) :); have q145 := (Tropic.Step.cmp_link _ _ _ _
                                                                                            (Classical.byContradiction q128) (Tropic.Step.cmp_z _ _ _ _ q64) :); have q146 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                            (Tropic.spot_intro q7 q27 24 q25 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) (Classical.byContradiction q144) q145
                                                                                            (Tropic.Mag.twoMark q7 q11) :); have q147 := (Tropic.Mag.plus _ _ _ _ q65 _ (Tropic.Mag.plus _ _ _ _ q129 _ q146) :);
                                                                                            have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q27 5 q12 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 19 q3 119 rfl rfl) q64
                                                                                            (Tropic.Step.cmp_z _ _ _ _ q37) _ q147 (@Tropic.checked q7 q27 _ 119 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :) :); have q151 := (fun
                                                                                            (q63 : ¬Tropic.Cmp q7 q2 q8 q4) => have q150 := (@And.intro (Much q2 q4 1) (Grow pasFuel q3 pencilWidth) (@Iff.mpr _ _ (@Iff.refl _) q63)
                                                                                            (Classical.byContradiction q149) :); (q1 q150 :) :); have q153 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q7 q27 31 q4 119 rfl rfl) (Classical.byContradiction q151) q10 q152 :); have q155 := (Tropic.Mag.plus _ _ _ _ q153 _
                                                                                            (Tropic.Mag.times _ _ _ _ q154 22) :); have q156 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q27 _ _ (@Tropic.Mag.ofUnit q7 q27 _ _
                                                                                            (@Tropic.Mag.ofOne q7 q27 _ (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl))) 24) _ q155 :); have q157 := (Tropic.Mag.plus _ _ _ _
                                                                                            (@Tropic.Mag.ofUnit q7 q27 q103 _ (@Tropic.Mag.ofMul q7 q27 q21 _ (Tropic.spot_intro q7 q27 15 q21 119 rfl rfl) q24 _
                                                                                            (Tropic.spot_intro q7 q27 23 q24 119 rfl rfl) q23 _ (Tropic.spot_intro q7 q27 17 q23 119 rfl rfl) (Tropic.Op.divRow q7 q21 q16) q101)) _
                                                                                            (@Tropic.Mag.ofUnit q7 q27 q103 _ (@Tropic.Mag.negUnit q7 q27 _ (@Tropic.Mag.ofPow q7 q27 q2 _ (Tropic.spot_intro q7 q27 3 q2 119 rfl rfl) q17 _
                                                                                            (Tropic.spot_intro q7 q27 4 q17 119 rfl rfl) 22 rfl q32))) :); have q158 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q27 q103 _
                                                                                            (@Tropic.Mag.negUnit q7 q27 _ q105)) _ q157 :); have q166 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q99) :); have q168 := (fun
                                                                                            (q161 : ¬Tropic.Cmp q7 q33 tick q23) => have q162 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q27 17 q23 119 rfl rfl) q161 :);
                                                                                            have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 17))) q162 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 16))) (Tropic.Lin.ofGood _ _ _ tick _ _ _ q81 q163) :); have q165 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q27 _ _ _
                                                                                            (@Tropic.Lin.radd q7 q27 _ _ q81 q23 _ (Tropic.spot_intro q7 q27 17 q23 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 18 tick 119 rfl rfl)
                                                                                            (@Tropic.Op.subRow q7 _ q23))) _ q164 :); (Tropic.Lin.finish q7 q27 true tick true (Tropic.Pack.spot (Nat.pow 119 18))
                                                                                            (Tropic.spot_intro q7 q27 18 tick 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 16))
                                                                                            (Tropic.Pack.spot (Nat.pow 119 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 16))))) q165 0 (@Tropic.checked q7 q27 _ 119 rfl rfl) q166 :) :);
                                                                                            have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 18 tick 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 17 q23 119 rfl rfl)
                                                                                            (Classical.byContradiction q168) (Tropic.Step.cmp_link _ q33 _ _ q100 q101) (Tropic.Mag.twoMark q7 q103) :); have q190 := (fun
                                                                                            (q176 : Tropic.Good q7 true true q4) => have q188 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q187) q176 :);
                                                                                            (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q151) q10 q188 :) :); have q192 := (fun (q170 : ¬Tropic.Cmp q7 q33 q4 tick) =>
                                                                                            have q171 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q27 18 tick 119 rfl rfl) q170 :); have q174 := (Tropic.Lin.plus _ _ _ _
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 18))) q171 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 33)))
                                                                                            (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q172 q173) :); have q175 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q27 _ q4 _
                                                                                            (@Tropic.Lin.radd q7 q27 _ _ (@Tropic.spot_intro q7 q27 33 _ 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 18 tick 119 rfl rfl) q4 _
                                                                                            (Tropic.spot_intro q7 q27 31 q4 119 rfl rfl) (@Tropic.Op.subRow q7 q4 _))) _ q174 :); (Tropic.Lin.finish q7 q27 true q4 true (Tropic.Pack.spot
                                                                                            (Nat.pow 119 31)) (Tropic.spot_intro q7 q27 31 q4 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                            (Nat.pow 119 33)) (Tropic.Pack.spot (Nat.pow 119 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 31)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 119 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 33))))) q175 0
                                                                                            (@Tropic.checked q7 q27 _ 119 rfl rfl) q190 :) :); have q193 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q151) q10 :);
                                                                                            have q194 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 31 q4 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 18 tick 119 rfl rfl)
                                                                                            (Classical.byContradiction q192) q193 (Tropic.Mag.twoMark q7 q103) :); have q199 := (fun (q62 : Tropic.Cmp q7 q33 q21 q20) =>
                                                                                            have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 15 q21 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 8 q20 119 rfl rfl) q62 q85
                                                                                            (Tropic.Mag.twoMark q7 q103) :); have q195 := (Tropic.Mag.plus _ _ _ _ q160 _ (Tropic.Mag.plus _ _ _ _ q169 _ q194) :);
                                                                                            have q196 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q156 _ q158) _ (Tropic.Mag.plus _ _ _ _ q159 _ q195) :);
                                                                                            have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q7 q27 5 q12 119 rfl rfl) q37 q10 _ q196 (@Tropic.checked q7 q27 _ 119 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                                            (Tropic.Mag.joinOut _ _ _ _ q197 q121) :) :); have q200 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                            (Tropic.spot_intro q7 q27 8 q20 119 rfl rfl) q199 :); have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 8))) q200 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 10))) q202 :); have q204 := (Tropic.Lin.plus _ _ _ _ _
                                                                                            (@Tropic.Lin.ofZero q7 q27 _ q21 _ (@Tropic.Lin.radd q7 q27 q22 _ (Tropic.spot_intro q7 q27 10 q22 119 rfl rfl) q20 _
                                                                                            (Tropic.spot_intro q7 q27 8 q20 119 rfl rfl) q21 _ (Tropic.spot_intro q7 q27 15 q21 119 rfl rfl) (@Tropic.Op.subRow q7 q21 q20))) _ q203 :);
                                                                                            (Tropic.Lin.finish q7 q27 true q21 true (Tropic.Pack.spot (Nat.pow 119 15)) (Tropic.spot_intro q7 q27 15 q21 119 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 10)) (Tropic.Pack.spot (Nat.pow 119 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 10))))) q204 0 (@Tropic.checked q7 q27 _ 119 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q61) :) :);
                                                                                            have q207 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q27 15 q21 119 rfl rfl) q206 :); have q220 := (fun
                                                                                            (q59 : ¬Tropic.Cmp q7 q33 q20 q22) => have q208 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q27 10 q22 119 rfl rfl) q59 :);
                                                                                            have q209 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 15))) q207 (Tropic.Pack.spot (Nat.pow 119 10)) q208 :);
                                                                                            (Tropic.Lin.finish q7 q27 true q20 true (Tropic.Pack.spot (Nat.pow 119 8)) (Tropic.spot_intro q7 q27 8 q20 119 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 10)) (Tropic.Pack.spot (Nat.pow 119 8))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 119 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 15))) (Tropic.Pack.spot
                                                                                            (Nat.pow 119 10)))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q209) 0 (@Tropic.checked q7 q27 _ 119 rfl rfl) q218 :) :);
                                                                                            have q221 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 8 q20 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 10 q22 119 rfl rfl)
                                                                                            (Classical.byContradiction q220) q55 (Tropic.Mag.twoMark q7 q13) :); have q231 := (fun (q229 : Tropic.Good q7 true false q22) =>
                                                                                            Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q220) q55 (Tropic.Step.sign_zero _ _ q229 q201) :); have q233 := (fun
                                                                                            (q222 : ¬Tropic.Cmp q7 q33 q22 q8) => have q224 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) q222 :);
                                                                                            have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 0))) q224 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 35))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q225 q226) :); have q228 := (Tropic.Lin.plus _ _ _ _ _
                                                                                            (Tropic.Lin.ofZero _ _ true q22 _ q223) _ q227 :); (Tropic.Lin.finish q7 q27 true q22 false (Tropic.Pack.spot (Nat.pow 119 10))
                                                                                            (Tropic.spot_intro q7 q27 10 q22 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                            (Nat.pow 119 34)) (Tropic.Pack.spot (Nat.pow 119 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 35)) (Tropic.Pack.spot (Nat.pow 119 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 34))))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 10)) (Tropic.Pack.spot (Nat.pow 119 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 119 35))))) q228 0 (@Tropic.checked q7 q27 _ 119 rfl rfl) q231 :) :); have q234 := (Tropic.Step.cmp_link _ _ _ _
                                                                                            (Classical.byContradiction q220) q55 :); have q235 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 10 q22 119 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) (Classical.byContradiction q233) q234 (Tropic.Mag.twoMark q7 q13) :);
                                                                                            have q236 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q27 q13 q33 q12 _ (Tropic.spot_intro q7 q27 5 q12 119 rfl rfl) _ _
                                                                                            (@Tropic.spot_intro q7 q27 9 _ 119 rfl rfl) (@Tropic.Step.cost_lb q7 q12) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q7 q13)) _
                                                                                            (Tropic.Mag.plus _ _ _ _ q221 _ q235) :); have q237 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q58) _ q236 :);
                                                                                            have q238 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q46) _ q237 :); have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                            (Tropic.spot_intro q7 q27 0 q8 119 rfl rfl) _ _ (Tropic.spot_intro q7 q27 1 q16 119 rfl rfl) q239 q10 _ q238 q240 :);
                                                                                            have q246 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q241 q243) q245 :);
                                                                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q246 q255) :)
                                                                                          exact Classical.byContradiction q257)

end OAI.NumberTheory.RankCircuits.Pas
