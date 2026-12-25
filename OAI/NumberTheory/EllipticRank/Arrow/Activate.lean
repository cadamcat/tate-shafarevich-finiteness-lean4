-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Arrow.Session
public import OAI.NumberTheory.EllipticRank.Ambient.Premiere
public import OAI.NumberTheory.RankCircuits.Rectangle.Slice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Showpiece
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod Knobs.pi

variable {z : Playhouse} (b : Showpiece z) (v : View)

/-- Section doubling injectivity by arithmetic vx law at 2. -/
theorem double {plain} (a : Plates plain) [SectionPage a] {x} (hx : a.Width x) :
    (Hom.id (a.V x) + Hom.id (a.V x)).Injective := by
  have e : a.natMat 2 = 1 + 1 := by
    (suffices q0 : ∀ (capture : Type), ∀ (x7 : StationField), @Eq (Matrix capture capture x7.K) (@HSMul.hSMul x7.K (Matrix capture capture x7.K) (Matrix capture capture x7.K) _ (Nat.cast (Nat.cast (nat_lit 2))) (@OfNat.ofNat
       (Matrix capture capture x7.K) (nat_lit 1) (@One.toOfNat1 (Matrix capture capture x7.K) (@Matrix.one capture x7.K (fun a b => Classical.propDecidable (a = b)) _ _)))) (@HAdd.hAdd (Matrix capture capture x7.K)
       (Matrix capture capture x7.K) (Matrix capture capture x7.K) _ (@OfNat.ofNat (Matrix capture capture x7.K) (nat_lit 1) (@One.toOfNat1 (Matrix capture capture x7.K) (@Matrix.one capture x7.K (fun a b => Classical.propDecidable
       (a = b)) _ _))) (@OfNat.ofNat (Matrix capture capture x7.K) (nat_lit 1) (@One.toOfNat1 (Matrix capture capture x7.K) (@Matrix.one capture x7.K (fun a b => Classical.propDecidable (a = b)) _ _)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := a.toParams
        let q5 := q4.L
        let q8 := q4.k
        have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q10 := NF.nn q8 2
        let q17 := NF.mat q8 q5 q5
        have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ q2 q20 q3 :); have q30 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 q8 q6) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q5 _ q2 q11 q3 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ q2 q12 q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q8 2) _
          (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q11 (@Transfer.tr_std q1 ℕ _)) :); have q15 := (@Transfer.Prog.models_push q1 ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) (NF.K q8)
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q8) q5) q5) q10 (fun i => ⟨⟨⟨PUnit.unit, q6 i⟩, q2 i⟩, q2 i⟩) (fun i => Nat.cast (Nat.cast 2)) q13 q14 :);
          have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q8 q5) _ (@Transfer.Prog.models_push q1 _ _ _ _ q8 _ q6 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3) q7) :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q17 _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q2 i) (q2 i) (q6 i).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 i) (q2 i) (q6 i).K)
          (@Matrix.one (q2 i) ((q6 i).K) (fun a b => Classical.propDecidable (a = b)) _ _))) q15 q16 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q8 q5 q5 q10 1) _ q18 :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ q6 q21 q7 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q17 _ 1 _ (fun (i : ShelfModel.Sample) =>
          @OfNat.ofNat (Matrix (q2 i) (q2 i) (q6 i).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 i) (q2 i) (q6 i).K) (@Matrix.one (q2 i) ((q6 i).K) (fun a b => Classical.propDecidable (a = b)) _ _))) q22 q16 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q17 _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q2 i) (q2 i) (q6 i).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 i) (q2 i) (q6 i).K)
          (@Matrix.one (q2 i) ((q6 i).K) (fun a b => Classical.propDecidable (a = b)) _ _))) q23 q16 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElMat._proof_1 q8 q5 q5 1 1) _ q24 :); have q26 := (Transfer.tr_eq _ _
          (Params.natMat q4 2) _ _ _ q19 q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 (q2 q27) (q6 q27) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
          (Type 1) StationField) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q32 :)
        exact Transfer.doneClose _ _ q34); intro capture capture)
    norm_num; simp [two_smul]
  rw [← a.vx_one hx, ← a.vx_add hx.diag hx.diag, ← e]
  apply a.vx_nat_inj hx hx (by (suffices q0 : @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (Nat.cast (nat_lit 2)) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                   have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                                   have q3 := @Transfer.tr_std ShelfModel.Stage.first ℕ (Nat.cast 2)
                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have q5 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q2 q3
                                   have q6 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5
                                   exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); decide)
  unfold Params.logSize
  rw [show ((2:ℕˢ):ℝˢ) = 2 by (suffices q0 : Eq (α := ℝ) (Nat.cast (Nat.cast (nat_lit 2))) (Nat.cast (nat_lit 2)) from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                  have q3 := @Transfer.tr_std ShelfModel.Stage.first ℕ (Nat.cast 2)
                                  have q4 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q2 q3
                                  have q5 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast 2) _ q4
                                  have q6 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 2)
                                  exact Transfer.finish _ _ (Transfer.tr_eq _ _ (hnatCast 2) _ _ _ q5 q6) (fun (q7 : ShelfModel.Sample) => q0))); norm_num]
  have : hlog 2 ≤ 1 := by (suffices q0 : Real.log (Nat.cast (nat_lit 2)) ≤ OfNat.ofNat (nat_lit 1) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              have q3 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 2)
                              have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) q1 q3
                              have q5 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q4
                              have q6 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q1 q5
                              have q7 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                              have q8 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7
                              exact Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0))); exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := a.toSettings
   let q3 := Scale.v q2.sharp
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := hlog 2
   let q6 : (Hy ℝ) := hnatCast q2.n
   let q7 := q5 / q6
   let q8 := x + q7
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Tropic.Step.two q11
   let q13 := q8 - x
   let q14 := max q13 0
   let q15 := Tropic.Op.sub q11 q14 q13
   let q16 := Tropic.Step.one q11
   let q17 := Tropic.Op.inv q11 q6
   let q18 : (Tropic.Basis q11) := { base := 31, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => x) (Tropic.fork q11 1 (fun h => q7) fun h => q8)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q13) fun h => q15)
                                       (Tropic.fork q11 5 (fun h => q14) fun h => Tropic.Op.sub q11 q14 (Tropic.Step.zero q11)))) (Tropic.fork q11 10 (Tropic.fork q11 8 (Tropic.fork q11 7 (fun h => Tropic.Step.zero q11) fun h =>
     Tropic.Op.sub q11 q5 q16) (Tropic.fork q11 9 (fun h => q16) fun h => q5)) (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => hnatCast q2.T) fun h => q6) (Tropic.fork q11 13 (fun h => q17) fun h => hnatCast q2.T ^ 4))) }
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q18 0 x 31 rfl rfl) _ _ (Tropic.spot_intro q11 q18 1 q7 31 rfl rfl) _ _ (Tropic.spot_intro q11 q18 2 q8 31 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q18 3 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q18 0 x 31 rfl rfl) _ _ (Tropic.spot_intro q11 q18 2 q8 31 rfl rfl) (Tropic.Op.subRow q11 q8 x)
   have q21 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzNeg _ _ _ q20)
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q18 4 q15 31 rfl rfl) _ _ (Tropic.spot_intro q11 q18 3 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q18 5 q14 31 rfl rfl) (Tropic.Op.subRow q11 q14 q13)
   have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzNeg q11 q18 _ (@Tropic.Lin.radd q11 q18 _ _ (@Tropic.spot_intro q11 q18 6 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q18 7 _ 31 rfl rfl) q14 _
     (Tropic.spot_intro q11 q18 5 q14 31 rfl rfl) (@Tropic.Op.subRow q11 q14 _)))
   have q24 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
   have q25 := Tropic.spot_intro q11 q18 7 (Tropic.Step.zero q11) 31 rfl rfl
   have q26 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q11)
   have q27 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q25 (Tropic.Step.of_zero _ _ false q26)
   have q28 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.spot (Nat.pow 31 7)) q27
   have q30 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q11 q18 6 _ 31 rfl rfl) (Tropic.Op.maxY q11 q13 (Tropic.Step.zero q11))
   let q38 := q2.bar
   have q39 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.u) q38 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q40 := Tropic.Step.cmp_link q11 (Scale.v q2.r) q38 q16 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q39)
   have q58 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q18 9 q16 31 rfl rfl)
   have q59 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q3 _ q58) 4
   have q60 := @Iff.mp _ (¬Tropic.Cmp q11 q3 q6 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
   have q61 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q18 12 q6 31 rfl rfl) _ _ (Tropic.spot_intro q11 q18 13 q17 31 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q60)
   have q62 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q61)
   have q66 := Tropic.Mag.strong _ _ q3 _ _ _ (Tropic.spot_intro q11 q18 9 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q18 11 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))) q40
   have q67 := @Iff.mp _ (¬Tropic.Cmp q11 q3 (hnatCast q2.T) q16) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
   have q68 := Tropic.Mag.ofPow _ _ _ _ (@Tropic.spot_intro q11 q18 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q18 14 _ 31 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q67)
   have q69 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q68)
   have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q66 3) _ q69
   have q73 := fun (q71 : (Tropic.Good q11 false false (hnatCast q2.T ^ 4) :)) => Tropic.Step.cmp_z _ _ _ _ q67 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 _ _ 3 rfl) q71)
   have q74 := Tropic.Mag.strong _ _ q3 _ _ _ (@Tropic.spot_intro q11 q18 14 _ 31 rfl rfl) _ _ (Tropic.spot_intro q11 q18 12 q6 31 rfl rfl) q60 q73
   have q86 := Tropic.spot_intro q11 q18 8 (Tropic.Op.sub q11 q5 q16) 31 rfl rfl
   have q87 := @Iff.mp (hlog 2 ≤ 1) (Tropic.Good q11 true true (Tropic.Op.sub q11 q5 q16)) (Tropic.Op.leSub q11 q5 q16) this
   have q94 := fun (q92 : ¬Tropic.Good q11 true false q17) => @Iff.mp (q6 > 0) (¬Tropic.Good q11 true true q6) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q6) (@And.left _ _ (@Settings.on_n q2)) (@Iff.mp _ _
     (@Tropic.Step.inv_good q11 q6 q17 rfl _ _) (@Tropic.Step.sign_cover q11 q17 q92))
   have q102 := fun (q1 : ¬AlmostLE q3 q8 x) => have q37 := (fun (q36 : ¬Tropic.Cmp q11 q3 q16 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q40 :);
     have q48 := (fun (q42 : ¬Tropic.Good q11 false false q15) => have q43 := (Tropic.Op.maxComp q11 q13 (Tropic.Step.zero q11) q42 :); have q44 := (Tropic.Lin.ofGood _ _ false q14 true _ _
     (@Tropic.spot_intro q11 q18 6 _ 31 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Lin.ofGood _ _ false q14 true _ _ q25 rfl) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 6))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q18 _ q14 _ (@Tropic.Lin.radd q11 q18 _ _ (@Tropic.spot_intro q11 q18 6 _ 31 rfl rfl) _ _ q25 q14 _ (Tropic.spot_intro q11 q18 5 q14 31 rfl rfl)
     (@Tropic.Op.subRow q11 q14 _))) _ q45 :); (Tropic.Lin.finish q11 q18 false q14 true (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q11 q18 5 q14 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 6))))) q46 0 (@Tropic.checked q11 q18 _ 31 rfl rfl) q41 :) :); have q50 := (fun (q35 : Tropic.Cmp q11 q12 q14 q15) => Tropic.Step.cmp_link _ _ _ _ q35 q41 (Classical.byContradiction q48) :);
     have q51 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q18 4 q15 31 rfl rfl) q50 :); have q55 := (fun (q33 : ¬Tropic.Cmp q11 q12 q14 q7) => have q34 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q11 q18 1 q7 31 rfl rfl) q33 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q51 :);
     have q53 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q18 _ q14 _ (@Tropic.Lin.rzPlus q11 q18 _ q19 _ (@Tropic.Lin.rzPlus q11 q18 _ (Tropic.Lin.rzNeg _ _ _ q20) _ q22))) _ q52 :); (Tropic.Lin.finish q11 q18 false q14 true
     (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q11 q18 5 q14 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) q53 0 (@Tropic.checked q11 q18 _ 31 rfl rfl) q41 :) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q18 9 q16 31 rfl rfl) _ _
     (Tropic.spot_intro q11 q18 5 q14 31 rfl rfl) (Classical.byContradiction q37) q40 (Tropic.Mag.rootMark q11 q3) :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q18 q3 _ (@Tropic.Mag.ofMul q11 q18 q5 _
     (Tropic.spot_intro q11 q18 10 q5 31 rfl rfl) q17 _ (Tropic.spot_intro q11 q18 13 q17 31 rfl rfl) q7 _ (Tropic.spot_intro q11 q18 1 q7 31 rfl rfl) (Tropic.Op.divRow q11 q5 q6) (@Tropic.Step.cmp_link q11 q12 q14 q7
     (Classical.byContradiction q55) q41))) _ q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q59 _ q62) _ q64 :); have q78 := (fun (q75 : Tropic.Good q11 false false q5) =>
     have q76 := (Tropic.Step.prod_left q11 q5 q17 q7 (Tropic.Op.divRow q11 q5 q6) q75 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q41 q76 :) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q18 5 q14 31 rfl rfl) _ _ (Tropic.spot_intro q11 q18 1 q7 31 rfl rfl) (Classical.byContradiction q55) q41 (Tropic.Mag.twoMark q11 q3) :); have q84 := (fun (q57 : Tropic.Cmp q11 q12 q5 q16) =>
     have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q18 10 q5 31 rfl rfl) _ _ (Tropic.spot_intro q11 q18 9 q16 31 rfl rfl) q57 q78 (Tropic.Mag.twoMark q11 q3) :); have q81 := (Tropic.Mag.plus _ _ _ _ q74 _
     (Tropic.Mag.plus _ _ _ _ q79 _ q80) :); have q82 := (Tropic.Mag.plus _ _ _ _ q65 _ (Tropic.Mag.plus _ _ _ _ q70 _ q81) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q18 9 q16 31 rfl rfl) _ _
     (@Tropic.spot_intro q11 q18 11 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))) q40 _ q82 (@Tropic.checked q11 q18 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :);
     have q85 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q18 9 q16 31 rfl rfl) q84 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q85 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 8))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q86 q87) :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q18 _ q5 _ (@Tropic.Lin.radd q11 q18 _ _ (@Tropic.spot_intro q11 q18 8 _ 31 rfl rfl) q16 _
     (@Tropic.spot_intro q11 q18 9 q16 31 rfl rfl) q5 _ (Tropic.spot_intro q11 q18 10 q5 31 rfl rfl) (@Tropic.Op.subRow q11 q5 q16))) _ q88 :); have q91 := (fun (q56 : ¬Tropic.Good q11 true true q5) => Tropic.Lin.finish q11 q18 true q5 true
     (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q11 q18 10 q5 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) q89 0 (@Tropic.checked q11 q18 _ 31 rfl rfl) q56 :);
     have q95 := (Tropic.Step.prod_sign q11 q5 q17 q7 (Tropic.Op.divRow q11 q5 q6) true false (Classical.byContradiction q91) (Classical.byContradiction q94) :); have q97 := (fun (q32 : Tropic.Good q11 true false q7) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q41 (Tropic.Step.sign_zero _ _ q32 q95) :); have q99 := (fun (q9 : ¬Tropic.Cmp q11 q12 q7 q15) => have q29 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q11 q18 4 q15 31 rfl rfl) q9 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q29 (Tropic.Pack.spot (Nat.pow 31 6)) q30 :); (Tropic.Lin.finish q11 q18 true q7 false
     (Tropic.Pack.spot (Nat.pow 31 1)) (@Tropic.spot_intro q11 _ 1 q7 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))))) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0 (@Tropic.checked q11 q18 _ 31 rfl rfl) q97 :) :); have q100 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q55) q41 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q100 (Classical.byContradiction q48) :)
   exact Classical.byContradiction q102)

open ScaleSeq

namespace Signed
variable {b} {t : Souvenirs z} (s : b.Signed t)

/-- Request action. -/
abbrev opener := s.session .high (x := 1) (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := Playhouse.raw z View.high
                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                               let q5 := Tropic.Step.one q4
                                               let q6 : (Tropic.Basis q4) := { base := 3, env := fun h => q5 }
                                               have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                               have q13 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                               have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 50) q5) (@Iff.refl _) q13
                                               have q15 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                               have q17 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod
                                                 (Params.d q2) 1) (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q6 0 q5 3 rfl rfl) _ _
                                                 (Tropic.spot_intro q4 q6 0 q5 3 rfl rfl) q12 q15 _ (Tropic.Mag.zero q4 q6 (Scale.v (Params.d q2))) (@Tropic.checked q4 q6 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q16 :)
                                               exact Classical.byContradiction q17))

/-- Request activation at readiness tolerance 1/e₂₀. Even ambient
(unpadded) kernel has this small length. -/
theorem start {a} (h : (z.showing .high).Ready (Ej 20)⁻¹ a) :
    (EjS 8).Tiny (s.opener.gate a).ker.dim.val := by
  have h₁ := s.spark .high (x := 1) (by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := Playhouse.raw z View.high
                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                         let q5 := Tropic.Step.one q4
                                         let q6 : (Tropic.Basis q4) := { base := 3, env := fun h => q5 }
                                         have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                         have q13 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                         have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 50) q5) (@Iff.refl _) q13
                                         have q15 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                         have q17 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod
                                           (Params.d q2) 1) (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q6 0 q5 3 rfl rfl) _ _
                                           (Tropic.spot_intro q4 q6 0 q5 3 rfl rfl) q12 q15 _ (Tropic.Mag.zero q4 q6 (Scale.v (Params.d q2))) (@Tropic.checked q4 q6 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q16 :)
                                         exact Classical.byContradiction q17)) h (by (set_option backward.isDefEq.respectTransparency false in
                                                                                      let q2 := Ej 20
                                                                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                      let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                      let q5 := Q 510000000
                                                                                      have q6 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Ej 0) q2) fun h => q2)
                                                                                                                           (Tropic.fork q4 2 (fun h => Ej 0) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Ej 0) q5) fun h => q5)) }) 0
                                                                                        (Tropic.Op.sub q4 (Ej 0) q2) 11 rfl rfl
                                                                                      have q7 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Ej 0) q2) fun h => q2)
                                                                                                                           (Tropic.fork q4 2 (fun h => Ej 0) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Ej 0) q5) fun h =>
                                                                                        q5)) }) 1 q2 11 rfl rfl
                                                                                      have q8 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Ej 0) q2) fun h => q2)
                                                                                                                           (Tropic.fork q4 2 (fun h => Ej 0) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Ej 0) q5) fun h => q5)) }) 2
                                                                                        (Ej 0) 11 rfl rfl
                                                                                      have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q4 (Ej 0) q2)
                                                                                      have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) q5 _
                                                                                        (@Tropic.spot_intro q4 _ 4 q5 11 rfl rfl) _ _ q8 (@Tropic.Op.subRow q4 _ q5))
                                                                                      have q11 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                                                                                      have q12 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) q2)) (Tropic.Op.leSub q4 (Ej 0) q2) (@And.left _ _ (@Ej_trigger _))
                                                                                      have q13 := Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q6 q12)
                                                                                      have q16 := fun (q14 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5)
                                                                                        (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q14)
                                                                                      have q17 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Ej 0) q2) fun h => q2)
                                                                                                                            (Tropic.fork q4 2 (fun h => Ej 0) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Ej 0) q5) fun h =>
                                                                                        q5)) }) 4 q5 11 rfl rfl
                                                                                      have q18 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q17 (Classical.byContradiction q16)
                                                                                      have q19 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q5)) (Tropic.Op.eqSub q4 (Ej 0) q5) (And.left (And.right (Ej_trigger 0)))
                                                                                      have q20 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Ej 0) q2) fun h => q2)
                                                                                                                            (Tropic.fork q4 2 (fun h => Ej 0) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Ej 0) q5) fun h => q5)) }) 3
                                                                                        (Tropic.Op.sub q4 (Ej 0) q5) 11 rfl rfl
                                                                                      have q21 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q20 (Tropic.Step.of_zero _ _ false q19)
                                                                                      have q22 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q18 (Tropic.Pack.spot (Nat.pow 11 3)) q21
                                                                                      have q26 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Ej 0) q2) fun h => q2)
                                                                                                                         (Tropic.fork q4 2 (fun h => Ej 0) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Ej 0) q5) fun h => q5)) })
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                        (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1))) 11 rfl rfl
                                                                                      have q28 := fun (q1 : ¬0 ≤ q2⁻¹) => have q25 := (fun (q23 : Tropic.Good q4 true false q2) => have q24 := (Iff.mpr (Tropic.Step.inv_good q4 q2
                                                                                        (q2⁻¹) rfl true false) q23 :); (q1 q24 :) :);
                                                                                        (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Ej 0) q2) fun h => q2) (Tropic.fork q4 2
                                                                                           (fun h => Ej 0) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Ej 0) q5) fun h => q5)) }) true q2 false (Tropic.Pack.spot (Nat.pow 11 1)) q7
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                                                                           (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))))
                                                                                           (Tropic.Lin.plus _ _ _ _ _ q13 _ q22) 0 q26 q25 :)
                                                                                      exact Classical.byContradiction q28)) (by 
                                                              (set_option backward.isDefEq.respectTransparency false in
                                                               have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 50 rfl)
                                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                               have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 20) (Ej 50) (Tropic.Step.one q4)) (@Iff.refl _) q2
                                                               have q6 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) (Tropic.Step.one q4) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
                                                               have q7 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (Ej 20)⁻¹) fun h => Ej 20) }) 0
                                                                 (Tropic.Step.one q4) 9 rfl rfl
                                                               have q8 := Tropic.Mag.ofUnit _ _ (Scale.v (View.level View.high)) _ (Tropic.Mag.ofOne _ _ _ q7)
                                                               have q9 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 20 rfl)
                                                               have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 20) (Tropic.Step.one q4)) (@Iff.refl _) q9
                                                               have q11 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (Ej 20)⁻¹) fun h => Ej 20) }) 2
                                                                 (Ej 20) 9 rfl rfl
                                                               have q12 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (Ej 20)⁻¹) fun h => Ej 20) }) 1
                                                                 ((Ej 20)⁻¹) 9 rfl rfl
                                                               have q13 := Tropic.Mag.ofInv _ _ _ _ q11 _ _ q12 (@Eq.refl (NSA.Obj.El (fixed ℝ)) ((Ej 20)⁻¹)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                               have q14 := Tropic.Mag.ofUnit _ _ (Scale.v (View.level View.high)) _ (Tropic.Mag.negUnit _ _ _ q13)
                                                               have q15 := Tropic.Mag.plus _ _ _ _ q14 _ (@Tropic.Mag.strong q4 _ _ _ _ _ q7 _ _ q11 q10 q6)
                                                               have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q8 2) _ q15
                                                               have q17 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (Ej 20)⁻¹) fun h => Ej 20) }) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                 (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                                               have q19 := fun (q1 : ¬Scale.Mod (View.level View.high) (Ej 20)⁻¹) => have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q12 q1 q6 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                                                               exact Classical.byContradiction q19))
  rw [(z.showing .high).dim_booth] at h₁
  have w : (z.showing .high).width ≤ StageSize.rolls := z.width
  have c : 1 ≤ (z.showing .high).width := by (suffices q0 : ∀ (P : Production), 1 ≤ Gate.Dial.width P.dial from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q14 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2
                                                   (q4.run i) = q2 (q4.run i)) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 1) :);
                                                   have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((Playhouse.showing z View.high).p) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                   (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (width._proof_1 (Playhouse.showing z View.high)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                   (width (Playhouse.showing z View.high)) _ (fun i => Gate.Dial.width (q2 (q4.run i)).dial) q6 q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :);
                                                   have q12 := (fun (q11 : ShelfModel.Sample) => q0 (q2 (q4.run q11)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q10 q12) :) :); (Transfer.dischargeProof _ _ _ rfl _
                                                   (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q16 :)
                                                 exact Transfer.doneClose _ _ q18); intro P); exact P.dial.width_ge
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (plates b View.high Rack.solo).toSettings
   let q3 := q2.G
   let q4 := Playhouse.showing z View.high
   let q5 := Scale.R.val (Sub.dim (Hom.ker ((opener s).gate a)))
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Q 300000000
   let q10 := Tropic.Step.zero q8
   have q12 := fun (q6 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 q10 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q9 true q6)
   let q13 := Scale.v q2.r
   let q14 := Tropic.Step.one q8
   have q15 := Tropic.Step.cmp_link q8 q13 q9 q14 (@And.right _ _ (@QS_cmp _)) q12
   let q16 := Tropic.Step.cost q8 (Scale.v (EjS 8))
   let q17 := Scale.v q3
   let q18 := width q4
   let q19 := q18 - Scale.R.val (Scale.res q3 q18)
   let q20 := (Ej 20)⁻¹
   let q21 := Scale.R.val (Scale.res (View.level View.high) q20)
   let q22 := Scale.R.val (Scale.res q4.G q18)
   let q23 := q21 * q22
   let q24 : (Hy ℝ) := hnatCast (pad q4)
   let q25 := q24 * q18
   let q26 := Scale.v q2.h
   let q27 := Q 510000000
   let q28 := Tropic.Step.cost q8 q27
   let q29 := q20 - Scale.R.val (Scale.res q3 q20)
   have q30 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                         (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h => q23)
                                         (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 4 (Tropic.Step.cost q8 q17) 23 rfl rfl
   let q31 := Tropic.Step.two q8
   let q32 := Tropic.Mag.join q8 q31 q17
   let q33 := Tropic.Mag.join q8 q32 (Ej 8)
   have q34 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q33)
   have q35 := Tropic.Mag.marked _ _ _ _ _ q30 (Tropic.Mag.rightMark _ _ _ _ q34)
   have q36 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q37 := @Iff.mp _ (¬Tropic.Cmp q8 q26 q17 q14) (@Iff.refl _) (And.right (And.right q36))
   have q38 := Tropic.Mag.weak _ _ _ q31 _ _ (@Tropic.spot_intro q8 _ 3 q17 23 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q8 q17) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.leftMark _ _ _ _ q34)
   have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q14 23 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q35 _ q38)
   have q40 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                         (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h => q23)
                                         (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 1 q14 23 rfl rfl
   have q41 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                         (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h => q23)
                                         (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 3 q17 23 rfl rfl
   have q42 := @Iff.mp _ (¬Tropic.Cmp q8 q31 q17 q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp q2))
   have q43 := Tropic.checked q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                      (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h => q23)
                                      (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
   have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q41 q42 q15 _ q39 q43
   have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ q32 q17 _ q30 (@Tropic.Mag.rightMark q8 q32 q31 q17 (@Tropic.Mag.rootMark q8 q32))) _ (@Tropic.Mag.weak q8 _ q32 q31 q17 _ q41 _ _ q30 (Tropic.Step.cost_lb q8 q17)
     (Tropic.Step.cmp_z _ _ _ _ q37) (@Tropic.Mag.leftMark q8 q32 q31 q17 (@Tropic.Mag.rootMark q8 q32)))
   have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q32 _ (@Tropic.Mag.ofOne q8 _ _ q40)) _ q46
   have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q41 q42 q15 _ q47 q43
   have q50 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q51 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q50 rfl
   have q52 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q53 := Tropic.X.NF.scale q8 q14 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8))) 0 2 1 0 rfl (Tropic.Op.castRow q8 2) (Tropic.X.NF.one q8) q51
   have q56 := fun (q54 : ¬Tropic.Good q8 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2) (Tropic.Step.sign_cover _ _ q54)
   have q57 := Tropic.X.D.good _ _ q14 _ _ _ q53 (Classical.byContradiction q56)
   have q58 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
   have q59 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q57 q58) (Tropic.X.NF.one q8)
   have q60 := @Iff.mp (1 ≤ q24) (Tropic.Good q8 true true (Tropic.Op.sub q8 q14 q24)) (Tropic.Op.leSub q8 q14 q24) (@And.left _ _ (@dimensions q4 (@Playhouse.instAiryShowingHigh z)))
   have q61 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   let q62 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q63 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q64 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q63 q61
   have q65 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q14 q24) (Tropic.X.NF.one q8) (Tropic.X.NF.atom q8 q24) q64
   have q66 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
   have q68 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q66 q63 q67
   have q69 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q65 q60) q68
   have q70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q73 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q63 q72
   have q75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q78 := fun (q49 : ¬Tropic.Cmp q8 q31 q14 q24) => have q71 := (Tropic.X.D.small q8 true q14 true q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q62) (Tropic.X.NF.atom q8 q24) q49 :);
     have q74 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q71 q70) q69 q73 :); have q76 := (Tropic.X.D.doneNeg _ _ _ _ _ q74 (Tropic.X.NF.one q8) q75 :);
     (Tropic.Step.cmp_link q8 q13 q9 q14 (@And.right _ _ (@QS_cmp _)) q12 (Tropic.Step.sign_zero _ _ q59 q76) :)
   have q79 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q15
   have q81 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                         (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h => q23)
                                         (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 14 q24 23 rfl rfl
   have q82 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                         (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h => q23)
                                         (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 13 q18 23 rfl rfl
   have q83 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                         (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h => q23)
                                         (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 15 q25 23 rfl rfl
   have q87 := And.right (@And.right _ _ (@dimensions q4 (@Playhouse.instAiryShowingHigh z)))
   let q89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q90 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) q62
   have q91 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q18 _ _ _ 1 q90
   have q92 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
   have q93 := Tropic.X.NF.mul q8 q24 q18 q25 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q62) q89 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18
     (nat_lit 1) q62)) (@Eq.refl (Hy ℝ) q25) (Tropic.X.NF.atom q8 q24) (Tropic.X.NF.atom q8 q18) q92
   have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) q62) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q95 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (volume q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8))))
   have q96 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q94 q95
   have q97 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (volume q4) q25) (Tropic.X.NF.atom q8 (volume q4)) q93 q96
   have q98 := Tropic.X.D.good _ false q25 true _ _ q97 (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q25) (@And.left _ _ q87))
   have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (volume q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q100 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q99 q94 q67
   have q102 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) q62))
   have q103 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q99 q102
   have q108 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q32)
   have q113 := fun (q45 : ¬Tropic.Cmp q8 q17 q18 q14) => have q80 := (Tropic.Step.prod_nz q8 q24 q18 q25 rfl q79 (Tropic.Step.cmp_z _ _ _ _ q45) :); have q84 := (Tropic.Mag.ofMul _ _ _ _ q81 _ _ q82 _ _ q83 (@Eq.refl (Hy ℝ) q25) q80 :);
     have q85 := (Tropic.Mag.ofUnit _ _ q32 _ (Tropic.Mag.negUnit _ _ _ q84) :); have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q32 _ (@Tropic.Mag.ofOne q8 _ _ q40)) _ q85 :); have q106 := (fun (q88 : ¬Tropic.Cmp q8 q31 q25
     (volume q4)) => have q101 := (Tropic.X.D.small q8 false q25 false (volume q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (volume q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 (volume q4)) q88 :); have q104 := (Tropic.X.D.plus _ _ _ _ _ _ q101 (Tropic.X.D.negate _ _ _ _ _ q98 q100) q103 :); (Tropic.Step.prod_nz q8 q24 q18 q25 rfl q79
     (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.X.D.donePos _ _ _ _ q104 q93) :) :); have q107 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q80 :); have q109 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q8 _ 16 _ 23 rfl rfl) _ _ q40 (And.right q87) q107 q108 :); have q110 := (Tropic.Mag.plus _ _ _ _ q109 _ (@Tropic.Mag.plus q8 _ q32 _ (@Tropic.Mag.weak q8 _ q32 q31 q14 _ q40 q24 _ q81
     (Classical.byContradiction q78) q15 (@Tropic.Mag.leftMark q8 q32 q31 q17 (Tropic.Mag.rootMark q8 q32))) _ (@Tropic.Mag.weak q8 _ q32 q31 q25 _ q83 _ _ (@Tropic.spot_intro q8 _ 16 _ 23 rfl rfl) (Classical.byContradiction q106) q80
     (@Tropic.Mag.leftMark q8 q32 q31 q17 (Tropic.Mag.rootMark q8 q32)))) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q8 _ 13 q18 23 rfl rfl) q45 q15 _ (Tropic.Mag.plus _ _ _ _ q86 _ q110)
     (@Tropic.checked q8 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q111) :)
   have q114 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q18) (Classical.byContradiction q113)
   have q115 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q14 q19) (@Iff.refl _) q114
   let q119 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) q5
   have q120 := @Scale.R.gap q3 0 (Sub.dim (Hom.ker ((opener s).gate a)))
   let q129 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q130 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q131 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 (nat_lit 1) q130)
   have q132 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q130
   have q133 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q21 _ _ _ 1 q132
   have q134 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q133 rfl
   have q135 := Tropic.X.NF.mul q8 q21 q22 q23 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q129) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q130) q131 (@Eq.refl (Hy ℝ) q23) (Tropic.X.NF.atom q8 q21)
     (Tropic.X.NF.atom q8 q22) q134
   have q136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 (nat_lit 1) q130) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 (nat_lit 1) q130) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q139 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q140 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q138 q139
   have q141 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q5 q23) (Tropic.X.NF.atom q8 q5) q135 q140
   have q143 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 })
     ({ base := 3, env := fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 } }) 0
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }) 3 rfl rfl
   have q147 := fun (q145 : ¬Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 } true false
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 })) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q145)
   have q150 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q151 := @Iff.mp _ (¬Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 } (Ej 0) (Ej 50)
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 })) (@Iff.refl _) q150
   have q152 := Tropic.Step.cmp_link ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }) (Scale.v (EjS 50)) (Ej 50)
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q151)
   have q153 := Tropic.Mag.zero ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 })
     ({ base := 3, env := fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 } }) (Scale.v (Params.d (Playhouse.raw z View.high)))
   have q155 := fun (q142 : ¬Params.Width (Playhouse.raw z View.high) 1) => have q149 := (fun (q144 : Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 } (Scale.v (Params.d
     (Playhouse.raw z View.high))) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 })
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 })) => have q148 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod (Params.d (Playhouse.raw z View.high)) 1)
     (Classical.byContradiction q147) q144 :); (q142 q148 :) :); have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ q143 _ _ q143 q149 q152 _ q153 (@Tropic.checked _ _ _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q154 :)
   have q156 := Classical.byContradiction q155
   have q157 := @Iff.mp (Scale.R.val (Sub.dim (Hom.ker ((session View.high s q156).gate a))) ≤ Scale.R.val (Scale.res (View.level View.high) q20 * Scale.res q4.G q18)) (Tropic.Good q8 true true (Tropic.Op.sub q8 q5 q23))
     (Tropic.Op.leSub q8 q5 q23) (@Iff.mp _ _ (@RTrop.le q3 _ _) h₁)
   have q158 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q159 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q158 q138 q67
   have q160 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q5 _ _ _ q141 q157) q159
   have q161 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q162 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q138 q161
   have q163 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q167 := Tropic.X.D.good q8 true q119 false q5 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (Tropic.X.NF.atom q8 q5) (@Iff.mp _ _ (@RTrop.le q3 _ _) (@Sub.dim_nonneg q3 _ _ _ _))
   have q168 := Tropic.X.NF.sub q8 q10 q5 q119 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (Tropic.Op.subRow q8 q10 q5) rfl
     (Tropic.X.NF.atom q8 q5) q163
   have q176 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q26 q14) (@Iff.refl _) (@And.left _ _ (And.right q36))
   have q177 := Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.cost_lb q8 q26) (Tropic.Step.cmp_z _ _ _ _ q176)
   have q181 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 17 (Tropic.Step.cost q8 q26) 23 rfl rfl
   have q185 := fun (q175 : Tropic.Cmp q8 q31 (Tropic.Step.cost q8 q26) q14) => have q178 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 17 _ 23 rfl rfl) _ _ q40 q175 q177 (Tropic.Mag.twoMark q8 q13) :);
     have q179 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q13 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q40))) _ q178 :); have q180 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 17 _ 23 rfl rfl) _ q179
     (@Tropic.checked q8 _ _ 23 rfl rfl) :); have q182 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q181 q180) _ (@Tropic.Mag.weak q8 _ q13 q31 q26 _ (@Tropic.spot_intro q8 _ 18 q26 23 rfl rfl) _ _ q181
     (Tropic.Step.cost_lb q8 q26) (Tropic.Step.cmp_z _ _ _ _ q176) (Tropic.Mag.twoMark q8 q13)) :); have q183 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q13 _ (@Tropic.Mag.ofOne q8 _ _ q40)) _ q182 :);
     have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q8 _ 18 q26 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (And.right q36))) q15 _ q183 (@Tropic.checked q8 _ _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q184 :)
   have q186 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 18 q26 23 rfl rfl
   let q187 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q13 (Q 400000000)) (Q 500000000)
   let q188 := Tropic.Mag.join q8 q187 (Ej 8)
   have q189 := Tropic.Mag.weak _ _ _ q31 _ _ q181 _ _ q186 (Tropic.Step.cost_ub _ _ q185) q177 (Tropic.Mag.twoMark q8 q188)
   have q190 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q188 _ _ (@Tropic.Mag.leftMark q8 q188 q187 _ (@Tropic.Mag.rootMark q8 q188)))
   have q191 := Tropic.Mag.weak _ _ _ _ _ _ q186 _ _ q40 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q176) q190
   have q192 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q40))) _ (Tropic.Mag.plus _ _ _ _ q189 _ q191)
   have q193 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 17 _ 23 rfl rfl) _ q192 (@Tropic.checked q8 _ _ 23 rfl rfl)
   have q194 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q181 q193) _ (@Tropic.Mag.weak q8 _ q188 q31 q26 _ q186 _ _ q181 (Tropic.Step.cost_lb q8 q26) (Tropic.Step.cmp_z _ _ _ _ q176) (Tropic.Mag.twoMark q8 q188))
   have q195 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q40)) _ q194
   have q196 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q8 _ 18 q26 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (And.right q36))) q15 _ q195 (@Tropic.checked q8 _ _ 23 rfl rfl)
   have q197 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 23 (Tropic.Step.cost q8 (Q 500000000)) 23 rfl rfl
   have q198 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q188)
   have q199 := Tropic.Mag.marked _ _ _ _ _ q197 (Tropic.Mag.rightMark _ _ _ _ q198)
   have q200 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 500000000 rfl
   have q201 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 400000000) (Q 500000000) q14) (@Iff.refl _) (Q_gap q200)
   have q202 := Tropic.Mag.weak _ _ _ q31 _ _ (@Tropic.spot_intro q8 _ 22 _ 23 rfl rfl) _ _ q197 (Tropic.Step.cost_lb q8 (Q 500000000)) (Tropic.Step.cmp_z _ _ _ _ q201) (Tropic.Mag.twoMark q8 q188)
   have q203 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q188 _ (@Tropic.Mag.ofOne q8 _ _ q40)) _ (Tropic.Mag.plus _ _ _ _ q199 _ q202)
   have q204 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 22 (Q 500000000) 23 rfl rfl
   have q205 := Tropic.checked q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                       (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h => q23)
                                       (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 22))))))) 23 rfl rfl
   have q206 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q204 q201 q15 _ q203 q205
   have q207 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 8 rfl)
   have q208 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 0) (Ej 8) q14) (@Iff.refl _) q207
   have q209 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 12 (Ej 8) 23 rfl rfl
   have q210 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 20 (Tropic.Step.cost q8 (Ej 8)) 23 rfl rfl
   have q211 := Tropic.Mag.weak _ _ _ q31 _ _ q209 _ _ q210 (Tropic.Step.cost_lb q8 (Ej 8)) (Tropic.Step.cmp_z _ _ _ _ q208) (Tropic.Mag.twoMark q8 q188)
   have q212 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ q188 _ _ (@Tropic.spot_intro q8 _ 20 _ 23 rfl rfl) (@Tropic.Mag.rightMark q8 q188 q187 _ (Tropic.Mag.rootMark q8 q188))) _ q211
   have q214 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q187 _ _ (@Tropic.Mag.rootMark q8 q187))
   have q215 := Tropic.Mag.weak _ _ _ _ _ _ q186 _ _ q40 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q176) q214
   have q216 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q187 q31 _ _ q181 q26 _ q186 (Tropic.Step.cost_ub _ _ q185) q177 (@Tropic.Mag.twoMark q8 q187)) _ q215
   have q217 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q187 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q40))) _ q216
   have q218 := Tropic.Mag.forceMark _ _ _ _ _ q181 _ q217 (@Tropic.checked q8 _ _ 23 rfl rfl)
   have q219 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q181 q218) _ (@Tropic.Mag.weak q8 _ q187 q31 q26 _ q186 _ _ q181 (Tropic.Step.cost_lb q8 q26) (Tropic.Step.cmp_z _ _ _ _ q176) (@Tropic.Mag.twoMark q8 q187))
   have q220 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q187 _ (@Tropic.Mag.ofOne q8 _ _ q40)) _ q219
   have q221 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q186 q176 q15 _ q220 (@Tropic.checked q8 _ _ 23 rfl rfl)
   have q222 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ q187 _ _ q197 (@Tropic.Mag.rightMark q8 q187 _ _ (@Tropic.Mag.rootMark q8 q187))) _ (@Tropic.Mag.weak q8 _ q187 q31 _ _ q204 _ _ q197 (Tropic.Step.cost_lb q8 (Q 500000000))
     (Tropic.Step.cmp_z _ _ _ _ q201) (@Tropic.Mag.twoMark q8 q187))
   have q223 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q187 _ (@Tropic.Mag.ofOne q8 _ _ q40)) _ q222
   have q224 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q204 q201 q15 _ q223 q205
   have q227 := fun (q225 : Tropic.Good q8 false false q28) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q225)
   have q231 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 19 q28 23 rfl rfl
   have q232 := @Nat.le_of_ble_eq_true (Nat.succ 500000000) 510000000 rfl
   have q233 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 500000000) q27 q14) (@Iff.refl _) (Q_gap q232)
   have q234 := Tropic.Mag.weak _ _ _ q31 _ _ (@Tropic.spot_intro q8 _ 21 q27 23 rfl rfl) _ _ q231 (Tropic.Step.cost_lb q8 q27) (Tropic.Step.cmp_z _ _ _ _ q233) (Tropic.Mag.twoMark q8 q187)
   have q237 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 21 q27 23 rfl rfl
   have q238 := Tropic.checked q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                       (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h => q23)
                                       (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 21))))))) 23 rfl rfl
   have q241 := fun (q213 : Tropic.Cmp q8 q31 q28 q14) => have q228 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 19 q28 23 rfl rfl) _ _ q40 q213 q227 (Tropic.Mag.twoMark q8 q187) :); have q229 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 _ q187 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q40))) _ q228 :); have q230 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 19 q28 23 rfl rfl) _ q229
     (@Tropic.checked q8 _ _ 23 rfl rfl) :); have q235 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q231 q230) _ q234 :); have q236 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q187 _
     (@Tropic.Mag.ofOne q8 _ _ q40)) _ q235 :); have q239 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q237 q233 q15 _ q236 q238 :); have q240 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q221 q224) q239 :);
     (Tropic.Mag.finish _ _ q240 :)
   have q242 := Tropic.Mag.weak _ _ _ q31 _ _ q231 _ _ q237 (Tropic.Step.cost_ub _ _ q241) q227 (Tropic.Mag.twoMark q8 q188)
   have q244 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 8) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q245 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q246 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q244 q245
   have q247 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (Ej 0) (Ej 8)) (Tropic.X.NF.atom q8 (Ej 0)) (Tropic.X.NF.atom q8 (Ej 8)) q246
   have q248 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Ej 0) (Ej 8))) (Tropic.Op.leSub q8 (Ej 0) (Ej 8)) (@And.left _ _ (@Ej_trigger _))
   have q249 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q250 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q244 q249 q67
   have q251 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q27 _ _ _ q247 q248) q250
   have q252 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (Ej 0) q27)) (Tropic.Op.eqSub q8 (Ej 0) q27) (And.left (And.right (Ej_trigger 0)))
   have q253 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q254 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q255 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q253 q254
   have q256 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (Ej 0) q27) (Tropic.X.NF.atom q8 (Ej 0)) (Tropic.X.NF.atom q8 q27) q255
   have q257 := Tropic.X.D.good _ _ q27 _ _ _ q256 (Tropic.Step.of_zero _ _ false q252)
   have q258 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q259 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q260 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q258 q259
   have q261 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 8) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q262 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q260 q261
   have q263 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 8) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q265 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q244 q259
   have q269 := fun (q243 : ¬Tropic.Promo q8 true q27 (Ej 8)) => have q264 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q8 q27 _ _ _ (Tropic.X.NF.atom q8 (Ej 8)) q243) q263 :); have q266 := (Tropic.X.D.plus _ _ _ _ _ _ q264
     (Tropic.X.D.plus _ _ _ _ _ _ q251 q257 q262) q265 :); have q267 := (Tropic.X.D.doneNeg _ _ _ _ _ q266 (Tropic.X.NF.atom q8 q27) q253 :);
     (@Iff.mp (0 < q27) (¬Tropic.Good q8 true true q27) (Tropic.Op.ltNot q8 q10 q27) (@And.left _ _ (@Q_large _)) q267 :)
   have q270 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q269)
   have q271 := Tropic.Mag.weak _ _ _ q31 _ _ q237 _ _ q209 q270 (Tropic.Step.cmp_z _ _ _ _ q233) (Tropic.Mag.twoMark q8 q188)
   have q272 := Tropic.Mag.plus _ _ _ _ q212 _ (Tropic.Mag.plus _ _ _ _ q242 _ q271)
   have q273 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 19 q28 23 rfl rfl) _ q272 (@Tropic.checked q8 _ _ 23 rfl rfl)
   have q274 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q231 q273) _ (@Tropic.Mag.weak q8 _ q188 q31 q27 _ q237 q28 _ q231 (Tropic.Step.cost_lb q8 q27) (Tropic.Step.cmp_z _ _ _ _ q233) (Tropic.Mag.twoMark q8 q188))
   have q275 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q188 _ (@Tropic.Mag.ofOne q8 _ _ q40)) _ q274
   have q276 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q237 q233 q15 _ q275 q238
   have q277 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q196 q206) q276
   have q281 := fun (q279 : Tropic.Good q8 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q279)
   have q287 := fun (q278 : Tropic.Cmp q8 q31 q16 q14) => have q282 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q16 23 rfl rfl) _ _ q40 q278 q281 (Tropic.Mag.twoMark q8 (Ej 0)) :); have q283 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q40))) _ q282 :); have q284 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q16 23 rfl rfl) _ q283 (@Tropic.checked q8 _ _ 23 rfl rfl) :);
     have q285 := (Tropic.Mag.weak _ _ _ _ _ _ q209 _ _ q40 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q208) q284 :); have q286 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q209 q208 q15 _ q285
     (@Tropic.checked q8 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q286 :)
   have q288 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 0 q16 23 rfl rfl
   have q289 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 2 (Scale.v (EjS 8)) 23 rfl rfl
   have q290 := Tropic.Mag.weak _ _ _ q31 _ _ q288 _ _ q289 (Tropic.Step.cost_ub _ _ q287) q281 (Tropic.Mag.twoMark q8 q188)
   have q291 := Tropic.Mag.plus _ _ _ _ q290 _ (@Tropic.Mag.weak q8 _ q188 _ _ _ q289 q14 _ q40 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q8 q31 q16 _ (Tropic.Step.cost_ub _ _ q287) q281) (@Tropic.Mag.rightMark q8 q188 q187 _
     (Tropic.Mag.rootMark q8 q188)))
   have q292 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q188 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q40))) _ q291
   have q293 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q16 23 rfl rfl) _ q292 (@Tropic.checked q8 _ _ 23 rfl rfl)
   have q296 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 8) 20 rfl)
   have q297 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 8) (Ej 20) q14) (@Iff.refl _) q296
   have q298 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 10 (Ej 20) 23 rfl rfl
   have q299 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 11 q20 23 rfl rfl
   have q300 := Tropic.Mag.ofInv _ _ _ _ q298 _ _ q299 (@Eq.refl (Hy ℝ) q20) (Tropic.Step.cmp_z _ _ _ _ q297)
   have q301 := Tropic.Mag.ofUnit _ _ q188 _ (Tropic.Mag.negUnit _ _ _ q300)
   have q306 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 _ q32 _ (@Tropic.Mag.ofUnit q8 _ q32 _ (@Tropic.Mag.ofOne q8 _ _ q40)) 2) _ (@Tropic.Mag.plus q8 _ q32 _ (@Tropic.Mag.ofUnit q8 _ q32 _ (Tropic.Mag.negUnit _ _ _ q300)) _
     (@Tropic.Mag.strong q8 _ q32 _ q14 _ q40 _ _ q298 q297 q15))
   have q309 := fun (q305 : ¬Tropic.Cmp q8 q17 q20 q14) => have q307 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q299 q305 q15 _ q306 (@Tropic.checked q8 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q307) :)
   have q310 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q20) (Classical.byContradiction q309)
   have q311 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q14 q29) (@Iff.refl _) q310
   have q318 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 8 q22 23 rfl rfl
   have q319 := Tropic.X.G.upper _ _ _ (XRTrop.val q3 (Scale.res q4.G q18)) (@Eq.refl Bool true)
   have q323 := Tropic.spot_intro q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                          q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) 6 q5 23 rfl rfl
   have q324 := XRTrop.val q3 (Sub.dim (Hom.ker ((opener s).gate a)))
   have q332 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q333 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q334 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q332 q333
   have q335 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q20 q21) (Tropic.X.NF.atom q8 q20) (Tropic.X.NF.atom q8 q21) q334
   have q337 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q338 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q332 q337 q67
   have q340 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q129)
   have q341 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q337 q340
   have q349 := And.left (@And.right _ _ (@dimensions q4 (@Playhouse.instAiryShowingHigh z)))
   have q350 := @Iff.mp (1 ≤ q18) (Tropic.Good q8 true true (Tropic.Op.sub q8 q14 q18)) (Tropic.Op.leSub q8 q14 q18) q349
   have q351 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q352 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q351 q61
   have q353 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q14 q18) (Tropic.X.NF.one q8) (Tropic.X.NF.atom q8 q18) q352
   have q354 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q66 q351 q67
   have q355 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q353 q350) q354
   have q357 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q358 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q351 q72
   have q362 := fun (q348 : ¬Tropic.Promo q8 true q14 q18) => have q356 := (Tropic.X.D.lack q8 q14 true q18 q89 (Tropic.X.NF.atom q8 q18) q348 :); have q359 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q356 q357) q355 q358 :); have q360 := (Tropic.X.D.doneNeg _ _ _ _ _ q359 (Tropic.X.NF.one q8) q75 :);
     (Tropic.Step.cmp_link q8 q13 q9 q14 (@And.right _ _ (@QS_cmp _)) q12 (Tropic.Step.sign_zero _ _ q59 q360) :)
   have q363 := Tropic.Op.subRow q8 q18 (hnatCast (QN 500000000))
   have q364 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q89
   have q365 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (hnatCast (QN 500000000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q366 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q365 q364
   have q367 := Tropic.X.NF.sub _ _ _ _ _ _ _ q363 (Tropic.X.NF.atom q8 q18) (Tropic.X.NF.atom q8 (hnatCast (QN 500000000))) q366
   have q368 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q18 (hnatCast (QN 500000000)))) (Tropic.Op.leSub q8 q18 (hnatCast (QN 500000000))) w
   have q369 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q357 q365 q67
   have q370 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q367 q368) q369
   have q371 := Tropic.Op.subRow q8 (hnatCast (QN 500000000)) (Q 500000000)
   have q372 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Q 500000000) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q373 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (hnatCast (QN 500000000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8))))
   have q374 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q372 q373
   have q375 := Tropic.X.NF.sub _ _ _ _ _ _ _ q371 (Tropic.X.NF.atom q8 (hnatCast (QN 500000000))) (Tropic.X.NF.atom q8 (Q 500000000)) q374
   have q376 := Tropic.Op.eqSub q8 (hnatCast (QN 500000000)) (Q 500000000)
   have q377 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (hnatCast (QN 500000000)) (Q 500000000))) q376 (QN_cast 500000000)
   have q378 := Tropic.X.D.good _ _ q18 _ _ _ q375 (Tropic.Step.of_zero _ _ true q377)
   have q379 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (hnatCast (QN 500000000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q380 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q372 q379 q67
   have q381 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Q 500000000) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q383 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (hnatCast (QN 500000000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8))))
   have q384 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q372 q383
   have q386 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q387 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q379 q386
   have q390 := fun (q347 : ¬Tropic.Cmp q8 q31 q18 (Q 500000000)) => have q382 := (Tropic.X.D.small q8 true q18 true (Q 500000000) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8)
     (Q 500000000) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 (Q 500000000)) q347 :); have q385 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q382 q381)
     (Tropic.X.D.negate _ _ _ _ _ q378 q380) q384 :); have q388 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q370 q385 q387) (Tropic.X.NF.atom q8 q18) q351 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q362) q388 :)
   have q391 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q362)
   have q392 := Tropic.Mag.weak _ _ _ _ _ _ q82 _ _ q204 (Classical.byContradiction q390) (Tropic.Step.cmp_link _ q31 _ _ q391 q15) (Tropic.Mag.twoMark q8 q188)
   have q396 := Tropic.checked q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                       (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h => q23)
                                       (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15
     (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22
     (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))))))) 23 rfl rfl
   have q401 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q402 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q401 q364
   have q403 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q18 q22) (Tropic.X.NF.atom q8 q18) (Tropic.X.NF.atom q8 q22) q402
   have q405 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q357 q401 q67
   have q406 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q130)
   have q407 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q357 q406
   have q413 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q33 q31 q16 _ q288 _ _ q289 (Tropic.Step.cost_ub _ _ q287) q281 (Tropic.Mag.leftMark _ _ _ _ q34)) _ (@Tropic.Mag.weak q8 _ q33 _ _ _ q289 q14 _ q40 (@And.left _ _ (@EjS_cmp _))
     (@Tropic.Step.cmp_link q8 q31 q16 _ (Tropic.Step.cost_ub _ _ q287) q281) (@Tropic.Mag.rightMark q8 q33 q32 _ (Tropic.Mag.rootMark q8 q33)))
   have q414 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q33 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q40))) _ q413
   have q415 := Tropic.Mag.forceMark _ _ _ _ _ q288 _ q414 (@Tropic.checked q8 _ _ 23 rfl (@Eq.refl Bool true))
   have q427 := fun (q1 : ¬Scale.Tiny (EjS 8) q5) => have q123 := (fun (q122 : ¬Tropic.Cmp q8 (Scale.v (EjS 8)) q14 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q122) :); have q125 := (fun (q121 : @Eq (NSA.Obj.El (fixed ℝ))
     (@Scale.R.val q3 0) q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) q15 (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q5) q121) :); have q126 := (Tropic.Op.impApp _ _ q120 (Iff.mpr (@Iff.refl _) q125) :); have q128 := (fun
     (q118 : ¬Tropic.Cmp q8 q17 q14 q119) => @Iff.mp _ (¬¬Grow q17 1 q119) (@Iff.refl _) q126 (@Iff.mpr _ _ (@Iff.refl _) q118) :); have q171 := (fun (q117 : ¬Tropic.Promo q8 true q5 q23) => have q137 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack q8 q5 true q23 q131 q135 q117) q136 :); have q164 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q137 q160 q162) (Tropic.X.NF.atom q8 q5) q163 :); have q165 := (Tropic.X.D.good q8 true q119 true q5
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 q5) q164 :);
     have q166 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q165 q158) (@Tropic.X.NF.sub q8 q10 q5 q119 _ _ _ (@Tropic.Op.subRow q8 q10 q5) rfl (Tropic.X.NF.atom q8 q5) q163) :); have q169 := (Tropic.Step.sign_zero _ _ q166
     (Tropic.X.D.doneNeg _ _ _ _ _ q167 q168 q158) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) q15 q169 :) :); have q172 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q171) :);
     have q173 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) q15 :); have q294 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q8 _ 6 q5 23 rfl rfl) (Classical.byContradiction q123) q15 q293 :);
     have q295 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 _ q188 _ (@Tropic.Mag.ofUnit q8 _ q188 _ (@Tropic.Mag.ofOne q8 _ _ q40)) 2) _ q294 :); have q302 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q188 _
     (@Tropic.Mag.ofMul q8 _ q21 _ (@Tropic.spot_intro q8 _ 7 q21 23 rfl rfl) q22 _ (@Tropic.spot_intro q8 _ 8 q22 23 rfl rfl) q23 _ (@Tropic.spot_intro q8 _ 9 q23 23 (@Eq.refl (Hy ℝ) q23) rfl) (@Eq.refl (Hy ℝ) q23)
     (@Tropic.Step.cmp_link q8 q31 q5 q23 q172 q173))) _ (Tropic.Mag.plus _ _ _ _ q301 _ q199) :); have q314 := (fun (q312 : Tropic.Good q8 false false q21) => Tropic.Step.cmp_link _ q31 _ _ q172 q173
     (Tropic.Step.prod_left q8 q21 q22 q23 rfl q312) :); have q317 := (fun (q315 : Tropic.Good q8 false false q22) => Tropic.Step.cmp_link _ q31 _ _ q172 q173 (Tropic.Step.prod_right q8 q21 q22 q23 rfl q315) :);
     have q320 := (Tropic.Mag.weak q8 ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17)
                                           (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h =>
                                           q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24))
     (Tropic.fork q8 15 (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8)))
     (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) q32 q17 q22 (Tropic.Pack.spot (Nat.pow 23 8)) q318 q14 (Tropic.Pack.spot
     (Nat.pow 23 1)) q40 q319 q317 q108 :); have q321 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q32 _ (@Tropic.Mag.ofMul q8 _ q21 _ (@Tropic.spot_intro q8 _ 7 q21 23 rfl rfl) q22 _ (@Tropic.spot_intro q8 _ 8 q22 23 rfl rfl) q23 _
     (@Tropic.spot_intro q8 _ 9 q23 23 (@Eq.refl (Hy ℝ) q23) rfl) (@Eq.refl (Hy ℝ) q23) (@Tropic.Step.cmp_link q8 q31 q5 q23 q172 q173))) _ q320 :); have q322 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q32 _
     (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q40))) _ q321 :); have q325 := (Tropic.X.G.lower _ _ _ q324 rfl q173 :); have q326 := (Tropic.Mag.weak q8
     ({ base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q14) fun h => Scale.v (EjS 8))) (Tropic.fork q8 3 (fun h => q17) (Tropic.fork q8 4 (fun h =>
          Tropic.Step.cost q8 q17) fun h => q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => q21) fun h => q22)) (Tropic.fork q8 9 (fun h => q23) (Tropic.fork q8 10 (fun h => Ej 20) fun h => q20))))
          (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Ej 8) (Tropic.fork q8 13 (fun h => q18) fun h => q24)) (Tropic.fork q8 15 (fun h => q25) (Tropic.fork q8 16 (fun h => volume q4) fun h =>
     Tropic.Step.cost q8 q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q26) (Tropic.fork q8 19 (fun h => q28) fun h => Tropic.Step.cost q8 (Ej 8))) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q27) fun h => Q 500000000)
     (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 500000000)) fun h => q29)))) }) q32 q17 q14 (Tropic.Pack.spot (Nat.pow 23 1)) q40 q5 (Tropic.Pack.spot (Nat.pow 23 6)) q323 q325 q15 q108 :); have q331 := (fun
     (q304 : Tropic.Cmp q8 q31 q21 q29) => have q327 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q32 q31 q5 _ q323 q23 _ (@Tropic.spot_intro q8 _ 9 q23 23 (@Eq.refl (Hy ℝ) q23) rfl) q172 q173 (@Tropic.Mag.leftMark q8 q32 q31 q17
     (Tropic.Mag.rootMark q8 q32))) _ (@Tropic.Mag.weak q8 _ q32 q31 q21 _ (@Tropic.spot_intro q8 _ 7 q21 23 rfl rfl) q29 _ (@Tropic.spot_intro q8 _ 24 q29 23 rfl rfl) q304 q314 (@Tropic.Mag.leftMark q8 q32 q31 q17
     (Tropic.Mag.rootMark q8 q32))) :); have q328 := (Tropic.Mag.plus _ _ _ _ q322 _ (Tropic.Mag.plus _ _ _ _ q326 _ q327) :); have q329 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 24 q29 23 rfl rfl) _ _ q40 q311
     (Tropic.Step.cmp_link _ _ _ _ q304 q314) _ q328 (@Tropic.checked q8 _ _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q329) :) :); have q336 := (Tropic.X.D.small q8 false q21 true q29
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q129) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) q335 q331 :); have q345 := (fun (q303 : ¬Tropic.Cmp q8 q31 q21 q20) => have q339 := (Tropic.X.D.small q8 false q21 false q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 q20) q303 :); have q342 := (Tropic.X.D.plus _ _ _ _ _ _ q339
     (Tropic.X.D.negate _ _ _ _ _ q336 q338) q341 :); have q343 := (Tropic.X.D.donePos _ _ _ _ q342 (Tropic.X.NF.atom q8 q21) :); (Tropic.Step.cmp_link _ q31 _ _ q172 q173 (Tropic.Step.prod_left q8 q21 q22 q23 rfl q343) :) :);
     have q346 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 7 q21 23 rfl rfl) _ _ q299 (Classical.byContradiction q345) q314 (Tropic.Mag.twoMark q8 q188) :); have q399 := (fun (q174 : Tropic.Cmp q8 q31 q22 q18) =>
     have q393 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q188 q31 q22 _ q318 q18 _ q82 q174 q317 (Tropic.Mag.twoMark q8 q188)) _ q392 :); have q394 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 _ q188 _ q202 _
     (@Tropic.Mag.weak q8 _ q188 q31 q5 _ (@Tropic.spot_intro q8 _ 6 q5 23 rfl rfl) q23 _ (@Tropic.spot_intro q8 _ 9 q23 23 (@Eq.refl (Hy ℝ) q23) rfl) q172 q173 (Tropic.Mag.twoMark q8 q188))) _ (Tropic.Mag.plus _ _ _ _ q346 _ q393) :);
     have q395 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q295 _ q302) _ q394 :); have q397 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q298 q297 q15 _ q395 q396 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q277 q397) :) :); have q400 := (Tropic.X.D.small q8 false q22 false q18 q89 (Tropic.X.NF.atom q8 q18) q399 :); have q411 := (fun (q116 : ¬Tropic.Cmp q8 q31 q22 q19) =>
     have q404 := (Tropic.X.D.small q8 false q22 true q19 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q89 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q130)) q403 q116 :); have q408 := (Tropic.X.D.plus _ _ _ _ _ _ q400
     (Tropic.X.D.negate _ _ _ _ _ q404 q405) q407 :); have q409 := (Tropic.X.D.donePos _ _ _ _ q408 (Tropic.X.NF.atom q8 q22) :); (Tropic.Step.cmp_link _ q31 _ _ q172 q173 (Tropic.Step.prod_right q8 q21 q22 q23 rfl q409) :) :);
     have q412 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q411) q317 :); have q416 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q323 (Classical.byContradiction q123) q15 q415 :); have q417 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 _ q33 _ (@Tropic.Mag.ofOne q8 _ _ q40)) _ q416 :); have q418 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q33 _ (@Tropic.Mag.ofMul q8 _ q21 _ (@Tropic.spot_intro q8 _ 7 q21 23 rfl rfl) q22 _ q318 q23 _
     (@Tropic.spot_intro q8 _ 9 q23 23 (@Eq.refl (Hy ℝ) q23) rfl) (@Eq.refl (Hy ℝ) q23) (@Tropic.Step.cmp_link q8 q31 q5 q23 q172 q173))) _ (@Tropic.Mag.ofUnit q8 _ q33 _ (Tropic.Mag.negUnit _ _ _ q300)) :);
     have q419 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 _ q33 _ (@Tropic.Mag.strong q8 _ q33 _ q14 _ q40 _ _ q298 q297 q15) _ (@Tropic.Mag.weak q8 _ q33 q31 q5 _ q323 q23 _ (@Tropic.spot_intro q8 _ 9 q23 23 (@Eq.refl
     (Hy ℝ) q23) rfl) q172 q173 (Tropic.Mag.leftMark _ _ _ _ q34))) _ (@Tropic.Mag.plus q8 _ q33 _ (@Tropic.Mag.weak q8 _ q33 q31 q21 _ (@Tropic.spot_intro q8 _ 7 q21 23 rfl rfl) q20 _ q299 (Classical.byContradiction q345) q314
     (Tropic.Mag.leftMark _ _ _ _ q34)) _ (@Tropic.Mag.weak q8 _ q33 q31 q22 _ q318 q19 _ (@Tropic.spot_intro q8 _ 5 q19 23 rfl rfl) (Classical.byContradiction q411) q317 (Tropic.Mag.leftMark _ _ _ _ q34))) :);
     have q420 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q417 _ q418) _ q419 :); have q421 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 5 q19 23 rfl rfl) _ _ q40 q115 q412 _ q420 (@Tropic.checked q8 _ _ 23 rfl
     (@Eq.refl Bool true)) :); have q422 := (Tropic.Mag.plus _ _ _ _ q416 _ (@Tropic.Mag.ofUnit q8 _ q33 _ (@Tropic.Mag.ofMul q8 _ q21 _ (@Tropic.spot_intro q8 _ 7 q21 23 rfl rfl) q22 _ q318 q23 _ (@Tropic.spot_intro q8 _ 9 q23 23 (@Eq.refl
     (Hy ℝ) q23) rfl) (@Eq.refl (Hy ℝ) q23) (@Tropic.Step.cmp_link q8 q31 q5 q23 q172 q173))) :); have q423 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q33 _ (@Tropic.Mag.ofOne q8 _ _ q40)) _ q422 :);
     have q424 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 _ q33 _ (@Tropic.Mag.ofUnit q8 _ q33 _ (Tropic.Mag.negUnit _ _ _ q300)) _ (@Tropic.Mag.weak q8 _ q33 q17 q22 _ q318 q14 _ q40 q319 q317 (Tropic.Mag.rightMark _ _ _ _ q34))) _
     (@Tropic.Mag.plus q8 _ q33 _ (@Tropic.Mag.weak q8 _ q33 q31 q5 _ q323 q23 _ (@Tropic.spot_intro q8 _ 9 q23 23 (@Eq.refl (Hy ℝ) q23) rfl) q172 q173 (Tropic.Mag.leftMark _ _ _ _ q34)) _ (@Tropic.Mag.weak q8 _ q33 q31 q21 _
     (@Tropic.spot_intro q8 _ 7 q21 23 rfl rfl) q20 _ q299 (Classical.byContradiction q345) q314 (Tropic.Mag.leftMark _ _ _ _ q34))) :); have q425 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q298 q297 q15 _
     (Tropic.Mag.plus _ _ _ _ q423 _ q424) (@Tropic.checked q8 _ _ 23 rfl (@Eq.refl Bool true)) :); have q426 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q421) q425 :); (Tropic.Mag.finish _ _ q426 :)
   exact Classical.byContradiction q427)

end Signed
end OAI.NumberTheory.EllipticRank.Casting.Showpiece
