-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.XTR.Lanes

public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Window

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


/-- Space for the payload and its regular representation. -/
private def price (W : Window) : ℝ := W.card + (Nat.card (Perm W) : ℝ)

private theorem big_window : ∃ T : fixed Window,
    (∀ A : Window, (Transfer.Prog.readProp ((_ : PUnit.{1}) × Window) (fun ρ => A ⊆ (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty T))) ∧ 
                               (Transfer.Prog.read ((_ : PUnit.{1}) × Window) (fun ρ => ℝ) (fun ρ => price (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty T) (fixed ℝ) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 T q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ T _ q2
                                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => price ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q6 :)
                                    exact Transfer.doneClose _ _ q8))) ≤ Q 0 := by
  let f : fixed ℕ ⟶ᵢ fixed ℝ := Transfer.Prog.read PUnit.{1} (fun ρ => ℕ → ℝ) (fun ρ n => price (Finset.range n)) Transfer.Prog.empty (Arr (fixed ℕ) (fixed ℝ)) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                     have q2 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q1 (@Transfer.tr_std ShelfModel.Stage.first Type ℕ)
                                     have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q2 (@Transfer.tr_std ShelfModel.Stage.first Type ℝ)
                                     have q4 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3
                                     exact Transfer.Prog.fits _ (fun ρ => ℕ → ℝ) (fun ρ n => price (Finset.range n)) _ (Arr (fixed ℕ) (fixed ℝ)) _ q1 q4))
  have h (n : ℕ) : f (std n) ≤ Q 0 := by
    have : f (std n) = std (price (Finset.range n)) := by unfold f; (suffices q0 : (fun n => price (Finset.range n)) n = price (Finset.range n) from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        let q1 := Arr (fixed ℕ) (fixed ℝ)
                                                                        have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                        have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q2 (@Transfer.tr_std ShelfModel.Stage.first Type ℕ)
                                                                        have q4 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q3 (@Transfer.tr_std ShelfModel.Stage.first Type ℝ)
                                                                        have q5 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q4
                                                                        have q6 := Transfer.Prog.fits _ (fun ρ => ℕ → ℝ) (fun ρ n => price (Finset.range n)) _ q1 _ q2 q5
                                                                        let q7 := Transfer.Prog.read PUnit.{1} (fun ρ => ℕ → ℝ) (fun ρ n => price (Finset.range n)) Transfer.Prog.empty q1 q6
                                                                        have q8 := Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℝ) q7 (std n)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                                                          (@Transfer.Prog.models_push _ _ _ q1 _ q7 _ _ q4 (@Transfer.Prog.rep_read _ (PUnit.{1}) _ _ _ q1 q6 _ q2)) (@Transfer.tr_std _ ℕ n))
                                                                        have q9 := @Transfer.tr_std ShelfModel.Stage.first ℝ (price (Finset.range n))
                                                                        have q10 := Transfer.tr_eq _ _ (ieval q7 (std n)) _ _ _ q8 q9
                                                                        exact Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) => q0))); rfl
    rw [this]; (set_option backward.isDefEq.respectTransparency false in
                let q2 := std (price (Finset.range n))
                let q3 := Q 0
                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                let q7 := Tropic.Step.one q6
                have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                let q11 := Tropic.Op.sub q6 q2 q3
                let q12 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q2) fun h => q11) }
                have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 3 q11 7 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q2 7 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
                have q14 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q13)
                have q26 := fun (q24 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q3 true q24)
                let q27 := Tropic.Step.two q6
                have q30 := @Iff.mp _ (¬Tropic.Cmp q6 q27 q3 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                have q31 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                have q33 := fun (q1 : ¬q2 ≤ q3) => have q18 := (fun (q16 : ¬Tropic.Good q6 true false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q3) (@Tropic.Step.sign_cover q6 q11 q16)) :);
                  have q19 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q12 3 q11 7 rfl rfl) (Classical.byContradiction q18) :); have q22 := (fun (q10 : ¬Tropic.Promo q6 true q3 q2) =>
                  have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q12 2 q2 7 rfl rfl) q10 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q15 (Tropic.Pack.spot
                  (Nat.pow 7 3)) q19 :); (Tropic.Lin.finish q6 q12 true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot
                  (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q20) 0 (@Tropic.checked q6 q12 _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q3) (@And.left _ _ (@Q_large _))) :) :); have q23 := (Tropic.Step.promo_cmp _ _ _ _
                  (Classical.byContradiction q22) :); have q28 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q12 2 q2 7 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q7 7 rfl rfl) (And.left (trop_std (price (Finset.range n))))
                  (Tropic.Step.cmp_link _ q27 _ _ q23 q26) (Tropic.Mag.rootMark q6 q27) :); have q29 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q12 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q2 7 rfl rfl) q23 q26
                  (Tropic.Mag.rootMark q6 q27) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 7 rfl rfl) q30 q9 _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) q31 :);
                  (Tropic.Mag.finish _ _ q32 :)
                exact Classical.byContradiction q33)
  obtain ⟨n,hn,big⟩ := overspill (p := fun n => f n ≤ Q 0) (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
    (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const f J) ‹Plot x›)) (legal_auto (Q 0) J))) h
  refine ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Finset ℕ) (fun ρ => Finset.range (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (fixed Window) (by
              (set_option backward.isDefEq.respectTransparency false in
               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                 have q5 := (Transfer.Prog.fits _ (fun ρ => Finset ℕ) (fun ρ => Finset.range ρ.2) _ (fixed Window) _ q4 (@Transfer.tr_std q1 Type Window) :); (Transfer.doneBase q1 _ q5 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
               exact Transfer.doneClose _ _ q8))), fun A => ?_, ?_⟩
  · have b := big (A.sup id + 1)
    (suffices q0 : ∀ (n : ℕ), Finset.sup A id + 1 ≤ n → A ⊆ Finset.range n from (by
        set_option backward.isDefEq.respectTransparency false in
        have q16 := fun (q9 : ShelfModel.Stage) => have q14 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q9 n q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q10 (@Transfer.Prog.models_empty q9) q11 :);
          have q13 := (Transfer.Prog.fits _ (fun ρ => Finset ℕ) (fun ρ => Finset.range ρ.2) _ (fixed Window) _ q12 (@Transfer.tr_std q9 Type Window) :); (Transfer.doneBase q9 _ q13 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℕ) q14 :)
        have q19 := Transfer.doneClose _ _ q16
        have q27 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (Finset.sup A id + 1)) _ (fun i => Finset.sup A id + 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
          (Finset.sup A id + 1)) :); have q25 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q5 :); have q24 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finset.sup A id + 1 ≤ q2 (q7.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run i))
          (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q16) _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _
          (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Finset ℕ) (fun ρ => Finset.range ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (fixed Window) q19) _ (fun i => Finset.range (q2 (q7.run i)))
          (@Transfer.Prog.models_empty q7.stage) q18 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => A ⊆ ρ.2) _ _ q20 :); have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0 _ (q8 q22)) :);
          (Transfer.doneBase q7.stage _ q23 :) :); (Transfer.dischargeProof _ _ _ b _ q6 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :)
        exact Transfer.doneClose _ _ q27); clear n hn big b; intro n b)
    exact fun i hi => Finset.mem_range.mpr
      (lt_of_le_of_lt (Finset.le_sup (f := id) hi) b)
  · unfold f at hn; (suffices q0 : ∀ (n : ℕ) (capture : ℝ), (fun n => price (Finset.range n)) n ≤ capture → price (Finset.range n) ≤ capture from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q6 := fixed ℝ
                        let q7 := Arr (fixed ℕ) q6
                        have q8 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                        let q9 := GermKit.U.standard Type
                        have q10 := Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (fixed ℕ) _ (fun i => ℕ) q8 (@Transfer.tr_std ShelfModel.Stage.first Type ℕ)
                        have q11 := Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q6 _ (fun i => ℝ) q10 (@Transfer.tr_std ShelfModel.Stage.first Type ℝ)
                        have q12 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11
                        have q13 := Transfer.Prog.fits _ (fun ρ => ℕ → ℝ) (fun ρ n => price (Finset.range n)) _ q7 _ q8 q12
                        let q14 := Transfer.Prog.read PUnit.{1} (fun ρ => ℕ → ℝ) (fun ρ n => price (Finset.range n)) Transfer.Prog.empty q7 q13
                        let q29 := fixed Window
                        have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q30 n q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q31
                          (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => Finset ℕ) (fun ρ => Finset.range ρ.2) _ q29 _ q33 (@Transfer.tr_std q30 Type Window) :); (Transfer.doneBase q30 _ q34 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type ℕ) q35 :)
                        have q38 := Transfer.doneClose _ _ q37
                        let q39 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Finset ℕ) (fun ρ => Finset.range ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q29 q38
                        have q44 := fun (q26 : ShelfModel.Stage) => have q42 := (fun (q27 : ShelfModel.Sample → Window) (q28 : Rep q26 q39 q27) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Window) q29 _ q39 _ q27
                          (@Transfer.Prog.models_empty q26) q28 :); have q41 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => price ρ.2) _ q6 _ q40 (@Transfer.tr_std q26 Type ℝ) :); (Transfer.doneBase q26 _ q41 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Window) q42 :)
                        let q48 := Transfer.Prog.push PUnit.{1} (fun ρ => Window) q29 Transfer.Prog.empty q39
                        have q49 := Transfer.doneClose _ _ q44
                        have q61 := fun (q1 : ShelfModel.Stage) => have q15 := (Transfer.Prog.rep_read _ _ _ _ _ q13 _ (@Transfer.Prog.models_empty q1) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (fixed ℕ) _ (fun i =>
                          ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q6 _ (fun i => ℝ) q16 (@Transfer.tr_std q1 Type ℝ) :);
                          have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q7 _ q14 _ (fun i n => price (Finset.range n)) q17 q15 :); have q59 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) =>
                          have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ n _ q2 q18 q3 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q6 q14 n) _ q19 :);
                          have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval q14 n) _ (fun i => price (Finset.range (q2 i))) (@Transfer.Prog.models_empty q1) q20 :); have q57 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1
                          (Q 0) q4) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Q 0) _ q4 q21 q5 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); have q56 := (fun (q24 : Reidx q1)
                          (q25 : ∀ (i : ShelfModel.Sample), price (Finset.range (q2 (q24.run i))) ≤ q4 (q24.run i)) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q24.run i))
                          (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q3 q24) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Window) q29 _ q39 _ (fun i => Finset.range (q2 (q24.run i))) (@Transfer.Prog.models_empty q24.stage)
                          (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q45) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q46 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Transfer.Prog.read
                          ((_ : PUnit.{1}) × Window) (fun ρ => ℝ) (fun ρ => price ρ.2) q48 q6 q49) _ (fun i => price (Finset.range (q2 (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) q47 :); have q51 := (Transfer.Prog.models_push _
                          (fun ρ => ℝ) q6 _ (Q 0) _ (fun i => q4 (q24.run i)) q50 (Rep.reidx q5 q24) :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q54 := (fun (q53 : ShelfModel.Sample) => q0 _ _
                          (q25 q53) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q52 q54) :) :); (Transfer.dischargeProof _ _ _ hn _ q23 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q57 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q59 :)
                        exact Transfer.doneClose _ _ q61); clear n hn big; intro n capture hn); exact hn

@[no_expose] def payload : fixed Window := big_window.choose

theorem covers (A : Window) : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Window) (fun ρ => A ⊆ (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload)) := big_window.choose_spec.1 _

def Keys : NSA.Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × Window) (fun ρ => ↥(delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload)

instance : HFinite Keys := by (suffices q0 : ∀ (capture : Window), Finite ↥capture from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Window)
                                    (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window)
                                    (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 i⟩) q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 i))
                                    (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q6 :); have q9 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite Keys) _ q7) (fun
                                    (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q10 :)
                                  exact Transfer.doneClose _ _ q12); intro capture); infer_instance
instance : Nonempty Keys := by
  have h := covers {0}; (suffices q0 : ∀ (capture : Window), {0} ⊆ capture → Nonempty ↥capture from (by
                            set_option backward.isDefEq.respectTransparency false in
                            have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q9 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), {0} ⊆ q2 (q4.run i)) =>
                              have q6 := (Transfer.tr_nonempty Keys _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) :);
                              have q8 := (Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0 _ (q5 q7)) :); (Transfer.doneBase q4.stage _ q8 :) :); (Transfer.dischargeProof _ _ _ h _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                              (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q11 :)
                            exact Transfer.doneClose _ _ q13); clear h; intro capture h)
  exact ⟨⟨_, h (Finset.mem_singleton_self _)⟩⟩

lemma big_keys (m : ℕ) : std m ≤ hcard Keys := by
  have h := covers (Finset.range m)
  (suffices q0 : ∀ (capture : Window), (@LE.le Window _ (Finset.range m) capture) → m ≤ Nat.card ↥capture from (by
      set_option backward.isDefEq.respectTransparency false in
      have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q13 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Finset.range m ⊆ q2 (q4.run i)) =>
        have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std m) _ (fun i => m) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℕ m) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ _ q2 q3 q4))) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Keys) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Keys) _
        (fun i => Nat.card ↥(q2 (q4.run i))) q6 q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q12 := (Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) => q0 _ (q5 q11)) :);
        (Transfer.doneBase q4.stage _ q12 :) :); (Transfer.dischargeProof _ _ _ h _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q13 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q15 :)
      exact Transfer.doneClose _ _ q17); clear h; intro capture h)
  simpa using Finset.card_le_card h

abbrev GroupOnly := HPerm (Packet Keys)
instance : Nonempty GroupOnly := ⟨1⟩
abbrev Slots := Keys ×ᵢ GroupOnly
instance : Nonempty Slots := ⟨ipair (Classical.arbitrary _) 1⟩

lemma sizes : (hcard Keys : ℝˢ) ≤ Q 0 ∧ (hcard GroupOnly : ℝˢ) ≤ Q 0 := by
  have p : (Transfer.Prog.read ((_ : PUnit.{1}) × Window) (fun ρ => ℝ) (fun ρ => price (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fixed ℝ) (by
               (set_option backward.isDefEq.respectTransparency false in
                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => price ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q6 :)
                exact Transfer.doneClose _ _ q8))) ≤ Q 0 := big_window.choose_spec.2
  (suffices q0 : ∀ (capture : Window) (capture_1 : ℝ), price capture ≤ capture_1 → Nat.cast (Nat.card ↥capture) ≤ capture_1 ∧ Nat.cast (Nat.card ((↥capture → Bool) ≃ (↥capture → Bool))) ≤ capture_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed ℝ
      have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → Window) (q9 : Rep q7 payload q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q8
        (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => price ρ.2) _ q6 _ q10 (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q11 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Window) q12 :)
      let q17 := Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload
      have q18 := Transfer.doneClose _ _ q14
      have q24 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Keys)
      have q33 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard GroupOnly)
      have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Window)
        (fun ρ => ℝ) (fun ρ => price ρ.2) q17 q6 q18) _ (fun i => price (q2 i)) (@Transfer.Prog.models_empty q1) q16 :); have q47 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 (Q 0) q4) => have q20 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q6 _ (Q 0) _ q4 q19 q5 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q46 := (fun (q22 : Reidx q1) (q23 : ∀ (i : ShelfModel.Sample), price (q2 (q22.run i)) ≤ q4 (q22.run i)) =>
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22) :); have q26 := (@Transfer.Prog.rep_readType q22.stage
        ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q17 (fun i => ⟨PUnit.unit, q2 (q22.run i)⟩) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 (q22.run i)))
        (@Transfer.Prog.models_empty q22.stage) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Keys) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Keys) _ (fun i => Nat.card ↥(q2
        (q22.run i))) (@Transfer.Prog.models_empty q22.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast (hcard Keys)) _ (fun i => Nat.cast (Nat.card ↥(q2 (q22.run i))))
        (@Transfer.Prog.models_empty q22.stage) (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q29) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Q 0) _ (fun i => q4 (q22.run i)) q30 (Rep.reidx q5 q22) :);
        have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet Keys) _ (fun i => ↥(q2 (q22.run i)) → Bool)
        (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q27 (@Transfer.tr_std _ Type Bool))) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (Packet Keys) _ (fun i => ↥(q2 (q22.run i)) → Bool) q34 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q27 (@Transfer.tr_std _ Type Bool))) :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ GroupOnly _ (fun i => (↥(q2 (q22.run i)) → Bool) ≃ (↥(q2
        (q22.run i)) → Bool)) (@Transfer.Prog.models_empty q22.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 GroupOnly) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (hcard GroupOnly) _ (fun i => Nat.card ((↥(q2 (q22.run i)) → Bool) ≃ (↥(q2 (q22.run i)) → Bool))) (@Transfer.Prog.models_empty q22.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast
        (hcard GroupOnly)) _ (fun i => Nat.cast (Nat.card ((↥(q2 (q22.run i)) → Bool) ≃ (↥(q2 (q22.run i)) → Bool)))) (@Transfer.Prog.models_empty q22.stage) (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q39) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Q 0) _ (fun i => q4 (q22.run i)) q40 (Rep.reidx q5 q22) :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q41 :); have q44 := (fun
        (q43 : ShelfModel.Sample) => q0 _ _ (q23 q43) :); have q45 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q32 q42) q44 :); (Transfer.doneBase q22.stage _ q45 :) :); (Transfer.dischargeProof _ _ _ p _ q21 q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q49 :)
      exact Transfer.doneClose _ _ q51); clear p; intro capture capture p)
  unfold price at p
  exact ⟨by simp; exact (le_add_of_nonneg_right (by positivity)).trans p,
    (le_add_of_nonneg_left (by positivity)).trans p⟩

lemma slots_bound : (hcard Slots : ℝˢ) ≤ Q 100000000 := by
  have hs : (hcard Slots : ℝˢ) = (hcard Keys : ℝˢ) * hcard GroupOnly := by (suffices q0 : ∀ (capture : Window), Nat.cast (Nat.card (↥capture × ((↥capture → Bool) ≃ (↥capture → Bool)))) = HMul.hMul (α := ℝ) (Nat.cast (Nat.card ↥capture))
                                                                              (Nat.cast (Nat.card ((↥capture → Bool) ≃ (↥capture → Bool)))) from (by
                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                               have q4 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Slots)
                                                                               have q16 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard Keys)) (hnatCast (hcard GroupOnly))
                                                                               have q17 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Keys)
                                                                               have q21 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard GroupOnly)
                                                                               have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q5 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Window) (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window)
                                                                                 (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 i⟩) q5 :);
                                                                                 have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
                                                                                 have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet Keys) _ (fun i => ↥(q2 i) → Bool) (@Transfer.Prog.models_empty q1)
                                                                                 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q7 (@Transfer.tr_std q1 Type Bool))) :);
                                                                                 have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet Keys) _ (fun i => ↥(q2 i) → Bool) q8
                                                                                 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q7 (@Transfer.tr_std q1 Type Bool))) :);
                                                                                 have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                 (GermKit.U.standard Type) _ GroupOnly _ (fun i => (↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool)) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                 ρ.1.2 × ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Slots _ (fun i =>
                                                                                 ↥(q2 i) × ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool))) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                 (hcard._proof_1 Slots) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Slots) _ (fun i => Nat.card
                                                                                 (↥(q2 i) × ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool)))) (@Transfer.Prog.models_empty q1) q14 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                 (hcard._proof_1 Keys) _ q7 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Keys) _ (fun i => Nat.card ↥(q2 i))
                                                                                 (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard Keys)) _ (fun i => Nat.cast
                                                                                 (Nat.card ↥(q2 i))) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q19) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                 (hcard._proof_1 GroupOnly) _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) q10) :);
                                                                                 have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard GroupOnly) _ (fun i => Nat.card ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool)))
                                                                                 (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard GroupOnly)) _ (fun i => Nat.cast
                                                                                 (Nat.card ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool)))) q20 (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q23) :); have q25 := (Transfer.tr_eq _ _ (hnatCast
                                                                                 (hcard Slots)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q15) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q24) :); have q27 := (Transfer.finish _ _ q25 (fun
                                                                                 (q26 : ShelfModel.Sample) => q0 (q2 q26)) :); (Transfer.doneBase q1 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q28 :)
                                                                               exact Transfer.doneClose _ _ q30); intro capture); simp
  rw [hs]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hcard Keys)
   let q3 : (Hy ℝ) := hnatCast (hcard GroupOnly)
   let q4 := q2 * q3
   let q5 := Q 100000000
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   have q11 := fun (q6 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
   let q13 := Tropic.Step.two q8
   let q14 := Q 0
   let q15 := Tropic.Op.sub q8 q4 q5
   let q16 := Tropic.Op.sub q8 q2 q14
   let q17 := Tropic.Op.sub q8 q3 q14
   let q18 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q5) (Tropic.fork q8 2 (fun h => q2) (Tropic.fork q8 3 (fun h => q3) fun h => q4))) (Tropic.fork q8 6
     (Tropic.fork q8 5 (fun h => Tropic.Step.cost q8 q14) fun h => q14) (Tropic.fork q8 7 (fun h => q15) (Tropic.fork q8 8 (fun h => q16) fun h => q17))) }
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q18 7 q15 19 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q8 q18 4 q4 19 rfl rfl) (Tropic.Op.subRow q8 q4 q5)
   have q20 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q29 := @Nat.le_of_ble_eq_true (Nat.succ 0) 100000000 rfl
   have q30 := @Iff.mp _ (¬Tropic.Cmp q8 q14 q5 q9) (@Iff.refl _) (Q_gap q29)
   have q33 := Tropic.spot_intro q8 q18 5 (Tropic.Step.cost q8 q14) 19 rfl rfl
   have q34 := Tropic.Mag.marked _ _ _ _ _ q33 (Tropic.Mag.rootMark q8 q14)
   have q36 := Tropic.Mag.times _ _ _ _ q34 2
   have q40 := fun (q38 : Tropic.Good q8 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q14 true q38)
   have q41 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q8 q18 6 q14 19 rfl rfl) _ _ q33 (Tropic.Step.cost_lb q8 q14) q40 (Tropic.Mag.twoMark q8 q14)
   have q46 := @Iff.mp _ (Tropic.Good q8 true true q16) (Tropic.Op.leSub q8 q2 q14) (@And.left _ _ sizes)
   have q47 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q8 q18 8 q16 19 rfl rfl) q46
   have q62 := @Iff.mp _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q3 q14) (@And.right _ _ sizes)
   have q63 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q8 q18 9 q17 19 rfl rfl) q62
   have q77 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 5))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))))) 19 rfl rfl
   have q79 := fun (q1 : ¬q4 ≤ q5) => have q24 := (fun (q22 : ¬Tropic.Good q8 true false q15) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q4 q5) (@Tropic.Step.sign_cover q8 q15 q22)) :); have q25 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _
     (Tropic.spot_intro q8 q18 7 q15 19 rfl rfl) (Classical.byContradiction q24) :); have q28 := (fun (q12 : ¬Tropic.Cmp q8 q13 q5 q4) => have q21 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 4 q4 19 rfl rfl) q12 :);
     have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q21 (Tropic.Pack.spot (Nat.pow 19 7)) q25 :); (Tropic.Lin.finish q8 q18 true q5 true (Tropic.Pack.spot (Nat.pow 19 1))
     (@Tropic.spot_intro q8 _ 1 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q26) 0 (@Tropic.checked q8 q18 _ 19 rfl rfl) (@Iff.mp _ _
     (@Tropic.Op.ltNot q8 _ q5) (@And.left _ _ (@Q_large _))) :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q30) :); have q32 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q8 q18 2 q2 19 rfl rfl) _ _ (Tropic.spot_intro q8 q18 3 q3 19 rfl rfl) _ _ (Tropic.spot_intro q8 q18 4 q4 19 rfl rfl) (@Eq.refl (Hy ℝ) q4) q31 :); have q35 := (Tropic.Mag.ofUnit _ _ q14 _ q32 :);
     have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q18 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q8 q18 4 q4 19 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q8 q14) :); have q43 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q41 2) _ q42 :); have q53 := (fun (q50 : Tropic.Good q8 true true q2) => have q51 := (Tropic.Step.sign_zero q8 q2 (trop_hnatCast (hcard Keys)) q50 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Step.prod_left q8 q2 q3 q4 rfl q51) :) :); have q55 := (fun (q44 : ¬Tropic.Cmp q8 q13 q2 q14) => have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q8 q18 6 q14 19 rfl rfl) q44 :); have q48 := (Tropic.Lin.plus q8 q18 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q47 :);
     have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q18 _ q2 _ (@Tropic.Lin.radd q8 q18 q16 _ (@Tropic.spot_intro q8 q18 8 q16 19 rfl rfl) q14 _ (Tropic.spot_intro q8 q18 6 q14 19 rfl rfl) q2 _
     (Tropic.spot_intro q8 q18 2 q2 19 rfl rfl) (@Tropic.Op.subRow q8 q2 q14))) _ q48 :); (Tropic.Lin.finish q8 q18 true q2 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q8 q18 2 q2 19 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) q49 0 (@Tropic.checked q8 q18 _ 19 rfl rfl) q53 :) :); have q58 := (fun (q56 : Tropic.Good q8 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28)
     (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Step.prod_left q8 q2 q3 q4 rfl q56) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 2 q2 19 rfl rfl) _ _ (Tropic.spot_intro q8 q18 6 q14 19 rfl rfl)
     (Classical.byContradiction q55) q58 (Tropic.Mag.twoMark q8 q14) :); have q69 := (fun (q66 : Tropic.Good q8 true true q3) => have q67 := (Tropic.Step.sign_zero q8 q3 (trop_hnatCast (hcard GroupOnly)) q66 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Step.prod_right q8 q2 q3 q4 rfl q67) :) :); have q71 := (fun (q60 : ¬Tropic.Cmp q8 q13 q3 q14) =>
     have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 6 q14 19 rfl rfl) q60 :); have q64 := (Tropic.Lin.plus q8 q18 true q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q61 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 9))) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q18 _ q3 _ (@Tropic.Lin.radd q8 q18 q17 _ (@Tropic.spot_intro q8 q18 9 q17 19 rfl rfl) q14 _
     (Tropic.spot_intro q8 q18 6 q14 19 rfl rfl) q3 _ (Tropic.spot_intro q8 q18 3 q3 19 rfl rfl) (@Tropic.Op.subRow q8 q3 q14))) _ q64 :); (Tropic.Lin.finish q8 q18 true q3 true (Tropic.Pack.spot (Nat.pow 19 3))
     (Tropic.spot_intro q8 q18 3 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) q65 0 (@Tropic.checked q8 q18 _ 19 rfl rfl) q69 :) :); have q74 := (fun
     (q72 : Tropic.Good q8 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Step.prod_right q8 q2 q3 q4 rfl q72) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q18 3 q3 19 rfl rfl) _ _ (Tropic.spot_intro q8 q18 6 q14 19 rfl rfl) (Classical.byContradiction q71) q74 (Tropic.Mag.twoMark q8 q14) :); have q76 := (Tropic.Mag.plus _ _ _ _ q43 _
     (Tropic.Mag.plus _ _ _ _ q59 _ q75) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q5 19 rfl rfl) q30 q11 _ (Tropic.Mag.plus _ _ _ _ q37 _ q76) q77 :);
     (Tropic.Mag.finish _ _ q78 :)
   exact Classical.byContradiction q79)

instance : Testable Keys := (testable_iff_card Keys).mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 : (Hy ℝ) := hnatCast (hcard Keys)
                                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                              let q6 := Tropic.Step.one q5
                                                              have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                              let q9 := Q 0
                                                              let q10 := Tropic.Op.sub q5 q2 q9
                                                              let q11 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q9))
                                                                                                 (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => horizonH) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 horizonH) fun h => q10)) }
                                                              have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q6 9 rfl rfl)
                                                              let q13 := Tropic.Mag.join q5 horizonH q9
                                                              have q14 := Tropic.Mag.rightMark q5 q13 horizonH q9 (Tropic.Mag.rootMark q5 q13)
                                                              have q15 := Tropic.spot_intro q5 q11 2 (Tropic.Step.cost q5 q9) 9 rfl rfl
                                                              have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q12) _ (Tropic.Mag.marked _ _ _ _ _ q15 q14)
                                                              let q18 := Tropic.Step.zero q5
                                                              have q20 := fun (q17 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q18 q9) (@And.left _ _ (@Q_large _))
                                                                (Tropic.Step.of_zero q5 q9 true q17)
                                                              let q21 := Tropic.Step.two q5
                                                              have q22 := Tropic.Mag.weak q5 q11 q13 q21 q9 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) (Tropic.Step.cost q5 q9) (Tropic.Pack.spot
                                                                (Nat.pow 9 2)) q15 (Tropic.Step.cost_lb q5 q9) q20 (Tropic.Mag.twoMark q5 q13)
                                                              have q25 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 q9) (@And.left _ _ sizes)
                                                              have q26 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 6 q10 9 rfl rfl) q25
                                                              have q36 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                              have q38 := Tropic.spot_intro q5 q11 5 (Tropic.Step.cost q5 horizonH) 9 rfl rfl
                                                              have q39 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q13)
                                                              have q42 := fun (q40 : Tropic.Good q5 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) (Tropic.Op.ltNot q5 q18 horizonH)
                                                                (And.left horizon_inf) (Tropic.Step.of_zero q5 horizonH true q40)
                                                              have q43 := Tropic.Mag.weak q5 q11 q13 q21 horizonH (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.spot_intro q5 q11 4 horizonH 9 rfl rfl) (Tropic.Step.cost q5 horizonH)
                                                                (Tropic.Pack.spot (Nat.pow 9 5)) q38 (Tropic.Step.cost_lb q5 horizonH) q42 (Tropic.Mag.twoMark q5 q13)
                                                              have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q38 q39) _ q43
                                                              have q45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q12) _ q44
                                                              have q46 := @Iff.mp _ (¬Tropic.Cmp q5 q9 horizonH q6) (@Iff.refl _) (Q_below 0)
                                                              have q47 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                                                              have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 horizonH 9 rfl rfl) q46 q8 _ q45 q47
                                                              have q50 := fun (q1 : ¬Grow horizonH q2 1) => have q31 := (fun (q29 : Tropic.Good q5 true true q2) => have q30 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast
                                                                (hcard Keys)) q29 :); (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q30 :) :); have q33 := (fun (q23 : ¬Tropic.Cmp q5 q21 q2 q9) =>
                                                                have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) q23 :); have q27 := (Tropic.Lin.plus q5 q11 true q2 (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 9 3))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q2 _
                                                                (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 6 q10 9 rfl rfl) q9 _ (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl)
                                                                (@Tropic.Op.subRow q5 q2 q9))) _ q27 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) q28 0 (@Tropic.checked q5 q11 _ 9 rfl rfl) q31 :) :);
                                                                have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) (Classical.byContradiction q33)
                                                                (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 q13) :); have q35 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q22 _ q34) :);
                                                                have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) q1 q8 _ q35 q36 :);
                                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q48) :)
                                                              exact Classical.byContradiction q50))
instance : Testable GroupOnly := (testable_iff_card GroupOnly).mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                                        let q2 : (Hy ℝ) := hnatCast (hcard GroupOnly)
                                                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                        let q6 := Tropic.Step.one q5
                                                                        have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                        let q9 := Q 0
                                                                        let q10 := Tropic.Op.sub q5 q2 q9
                                                                        let q11 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q9))
                                                                                                           (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => horizonH) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 horizonH)
                                                                          fun h => q10)) }
                                                                        have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q6 9 rfl rfl)
                                                                        let q13 := Tropic.Mag.join q5 horizonH q9
                                                                        have q14 := Tropic.Mag.rightMark q5 q13 horizonH q9 (Tropic.Mag.rootMark q5 q13)
                                                                        have q15 := Tropic.spot_intro q5 q11 2 (Tropic.Step.cost q5 q9) 9 rfl rfl
                                                                        have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q12) _ (Tropic.Mag.marked _ _ _ _ _ q15 q14)
                                                                        let q18 := Tropic.Step.zero q5
                                                                        have q20 := fun (q17 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q18 q9) (@And.left _ _ (@Q_large _))
                                                                          (Tropic.Step.of_zero q5 q9 true q17)
                                                                        let q21 := Tropic.Step.two q5
                                                                        have q22 := Tropic.Mag.weak q5 q11 q13 q21 q9 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) (Tropic.Step.cost q5 q9) (Tropic.Pack.spot
                                                                          (Nat.pow 9 2)) q15 (Tropic.Step.cost_lb q5 q9) q20 (Tropic.Mag.twoMark q5 q13)
                                                                        have q25 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 q9) (@And.right _ _ sizes)
                                                                        have q26 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 6 q10 9 rfl rfl) q25
                                                                        have q36 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                        have q38 := Tropic.spot_intro q5 q11 5 (Tropic.Step.cost q5 horizonH) 9 rfl rfl
                                                                        have q39 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q13)
                                                                        have q42 := fun (q40 : Tropic.Good q5 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) (Tropic.Op.ltNot q5 q18 horizonH)
                                                                          (And.left horizon_inf) (Tropic.Step.of_zero q5 horizonH true q40)
                                                                        have q43 := Tropic.Mag.weak q5 q11 q13 q21 horizonH (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.spot_intro q5 q11 4 horizonH 9 rfl rfl) (Tropic.Step.cost q5 horizonH)
                                                                          (Tropic.Pack.spot (Nat.pow 9 5)) q38 (Tropic.Step.cost_lb q5 horizonH) q42 (Tropic.Mag.twoMark q5 q13)
                                                                        have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q38 q39) _ q43
                                                                        have q45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q12) _ q44
                                                                        have q46 := @Iff.mp _ (¬Tropic.Cmp q5 q9 horizonH q6) (@Iff.refl _) (Q_below 0)
                                                                        have q47 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                          (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                                                                        have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 horizonH 9 rfl rfl) q46 q8 _ q45 q47
                                                                        have q50 := fun (q1 : ¬Grow horizonH q2 1) => have q31 := (fun (q29 : Tropic.Good q5 true true q2) => have q30 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast
                                                                          (hcard GroupOnly)) q29 :); (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q30 :) :); have q33 := (fun (q23 : ¬Tropic.Cmp q5 q21 q2 q9) =>
                                                                          have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) q23 :); have q27 := (Tropic.Lin.plus q5 q11 true q2 (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 9 3))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _
                                                                          (@Tropic.Lin.ofZero q5 q11 _ q2 _ (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 6 q10 9 rfl rfl) q9 _ (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) q2 _
                                                                          (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q9))) _ q27 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 9 1))
                                                                          (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.spot (Nat.pow 9 3)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 9 6))))) q28 0 (@Tropic.checked q5 q11 _ 9 rfl rfl) q31 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) _ _
                                                                          (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 q13) :);
                                                                          have q35 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q22 _ q34) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                          (Tropic.spot_intro q5 q11 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) q1 q8 _ q35 q36 :);
                                                                          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q48) :)
                                                                        exact Classical.byContradiction q50))
instance : Testable Slots := (testable_iff_card Slots).mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 : (Hy ℝ) := hnatCast (hcard Slots)
                                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                let q6 := Tropic.Step.one q5
                                                                have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                let q9 := Q 100000000
                                                                let q10 := Tropic.Op.sub q5 q2 q9
                                                                let q11 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q9))
                                                                                                   (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => horizonH) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
                                                                  q10)) }
                                                                have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q6 9 rfl rfl)
                                                                let q13 := Tropic.Mag.join q5 horizonH q9
                                                                have q14 := Tropic.Mag.rightMark q5 q13 horizonH q9 (Tropic.Mag.rootMark q5 q13)
                                                                have q15 := Tropic.spot_intro q5 q11 2 (Tropic.Step.cost q5 q9) 9 rfl rfl
                                                                have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q12) _ (Tropic.Mag.marked _ _ _ _ _ q15 q14)
                                                                let q18 := Tropic.Step.zero q5
                                                                have q20 := fun (q17 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q18 q9) (@And.left _ _ (@Q_large _))
                                                                  (Tropic.Step.of_zero q5 q9 true q17)
                                                                let q21 := Tropic.Step.two q5
                                                                have q22 := Tropic.Mag.weak q5 q11 q13 q21 q9 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) (Tropic.Step.cost q5 q9) (Tropic.Pack.spot
                                                                  (Nat.pow 9 2)) q15 (Tropic.Step.cost_lb q5 q9) q20 (Tropic.Mag.twoMark q5 q13)
                                                                have q25 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 q9) slots_bound
                                                                have q26 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 6 q10 9 rfl rfl) q25
                                                                have q36 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                have q38 := Tropic.spot_intro q5 q11 5 (Tropic.Step.cost q5 horizonH) 9 rfl rfl
                                                                have q39 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q13)
                                                                have q42 := fun (q40 : Tropic.Good q5 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) (Tropic.Op.ltNot q5 q18 horizonH)
                                                                  (And.left horizon_inf) (Tropic.Step.of_zero q5 horizonH true q40)
                                                                have q43 := Tropic.Mag.weak q5 q11 q13 q21 horizonH (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.spot_intro q5 q11 4 horizonH 9 rfl rfl) (Tropic.Step.cost q5 horizonH)
                                                                  (Tropic.Pack.spot (Nat.pow 9 5)) q38 (Tropic.Step.cost_lb q5 horizonH) q42 (Tropic.Mag.twoMark q5 q13)
                                                                have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q38 q39) _ q43
                                                                have q45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q12) _ q44
                                                                have q46 := @Iff.mp _ (¬Tropic.Cmp q5 q9 horizonH q6) (@Iff.refl _) (Q_below 100000000)
                                                                have q47 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                                                                have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 horizonH 9 rfl rfl) q46 q8 _ q45 q47
                                                                have q50 := fun (q1 : ¬Grow horizonH q2 1) => have q31 := (fun (q29 : Tropic.Good q5 true true q2) => have q30 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast
                                                                  (hcard Slots)) q29 :); (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q30 :) :); have q33 := (fun (q23 : ¬Tropic.Cmp q5 q21 q2 q9) =>
                                                                  have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) q23 :); have q27 := (Tropic.Lin.plus q5 q11 true q2 (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 9 3))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q2 _
                                                                  (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 6 q10 9 rfl rfl) q9 _ (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl)
                                                                  (@Tropic.Op.subRow q5 q2 q9))) _ q27 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) q28 0 (@Tropic.checked q5 q11 _ 9 rfl rfl) q31 :) :);
                                                                  have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) (Classical.byContradiction q33)
                                                                  (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 q13) :); have q35 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q22 _ q34) :);
                                                                  have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) q1 q8 _ q35 q36 :);
                                                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q48) :)
                                                                exact Classical.byContradiction q50))

def fullMenu : Menu Keys := HFinset.univ GroupOnly

theorem full_mem (p : GroupOnly) : p ∈ fullMenu := by unfold fullMenu; (suffices q0 : ∀ (capture : Window), ∀ (x3 : Finite ((↥capture → Bool) ≃ (↥capture → Bool))), ∀ (x4 : (↥capture → Bool) ≃ (↥capture → Bool)), @Membership.mem
                                                                          ((↥capture → Bool) ≃ (↥capture → Bool)) (Finset ((↥capture → Bool) ≃ (↥capture → Bool))) _ (@Finset.univ ((↥capture → Bool) ≃ (↥capture → Bool)) (@Fintype.ofFinite
                                                                          ((↥capture → Bool) ≃ (↥capture → Bool)) (HFinset.univ._proof_1 ⟨⟨PUnit.unit, (↥capture → Bool) ≃ (↥capture → Bool)⟩, x3⟩))) x4 from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           have q4 := @instHFiniteArr _ _ instHFiniteKeys (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                                           let q6 := Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload
                                                                           let q8 := GermKit.U.standard Type
                                                                           let q12 := Packet Keys
                                                                           let q37 := HPerm q12
                                                                           have q39 := @HFinset.univ._proof_2 _ (@instHFiniteHEquiv _ _ q4 q4)
                                                                           have q43 := @instHFiniteHEquiv _ _ q4 q4
                                                                           have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q5 := (Transfer.Prog.models_push _
                                                                             (fun ρ => Window) (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window)
                                                                             (fun ρ => ↥ρ.2) q6 (fun i => ⟨PUnit.unit, q2 i⟩) q5 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Keys _ (fun i => ↥(q2 i))
                                                                             (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q9 (@Transfer.tr_std q1 Type Bool) :);
                                                                             have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q12 _ (fun i =>
                                                                             ↥(q2 i) → Bool) (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q12 _ (fun i => ↥(q2 i) → Bool) q13 q11 :);
                                                                             have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ GroupOnly _ (fun i =>
                                                                             (↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool)) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q16 :);
                                                                             have q51 := (fun (q18 : Reidx q1) (q19 : ∀ (i : ShelfModel.Sample), Finite ((↥(q2 (q18.run i)) → Bool) ≃ (↥(q2 (q18.run i)) → Bool))) =>
                                                                             have q20 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q18.run i)) (@Transfer.Prog.models_empty q18.stage)
                                                                             (Rep.reidx q3 q18) :); have q21 := (@Transfer.Prog.rep_readType q18.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q6 (fun i => ⟨PUnit.unit, q2
                                                                             (q18.run i)⟩) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Keys _ (fun i => ↥(q2 (q18.run i)))
                                                                             (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q22
                                                                             (@Transfer.tr_std q18.stage Type Bool) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _
                                                                             (fun ρ => Type) q8 _ q12 _ (fun i => ↥(q2 (q18.run i)) → Bool) (@Transfer.Prog.models_empty q18.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Type) q8 _ q12 _ (fun i => ↥(q2 (q18.run i)) → Bool) q25 q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q26 :); have q50 := (fun
                                                                             (q28 : Reidx q18.stage) (q29 : (i : ShelfModel.Sample) → (↥(q2 (q18.run (q28.run i))) → Bool) ≃ (↥(q2 (q18.run (q28.run i))) → Bool))
                                                                             (q30 : Rep q28.stage p q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Keys _ (fun i => ↥(q2 (q18.run (q28.run i))))
                                                                             (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ q6 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                             (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q18) q28))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _
                                                                             (fun i => Bool) q31 (@Transfer.tr_std q28.stage Type Bool) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :);
                                                                             have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q12 _ (fun i => ↥(q2 (q18.run (q28.run i))) → Bool) (@Transfer.Prog.models_empty q28.stage) q33 :);
                                                                             have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q12 _ (fun i => ↥(q2 (q18.run (q28.run i))) → Bool) q34 q33 :);
                                                                             have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q37 _ (fun i => (↥(q2
                                                                             (q18.run (q28.run i))) → Bool) ≃ (↥(q2 (q18.run (q28.run i))) → Bool)) (@Transfer.Prog.models_empty q28.stage) q36 :); have q41 := (fun
                                                                             (q40 : ShelfModel.Sample) => q19 (q28.run q40) :); have q42 := (@Transfer.Prog.models_assumeProof q28.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty GroupOnly) (@instHFiniteHEquiv _ _ q4 q4) (fun i => ⟨PUnit.unit, (↥(q2 (q18.run
                                                                             (q28.run i))) → Bool) ≃ (↥(q2 (q18.run (q28.run i))) → Bool)⟩) q41 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q8 _ _ _ _
                                                                             (@Transfer.Prog.models_empty q28.stage) q36) :); have q44 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q37)
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q37) (HFinset.univ GroupOnly) (fun i => ⟨PUnit.unit, (↥(q2 (q18.run
                                                                             (q28.run i))) → Bool) ≃ (↥(q2 (q18.run (q28.run i))) → Bool)⟩) (fun (i : ShelfModel.Sample) => @Finset.univ ((↥(q2 (q18.run (q28.run i))) → Bool) ≃ (↥(q2 (q18.run
                                                                             (q28.run i))) → Bool)) (Fintype.ofFinite ((↥(q2 (q18.run (q28.run i))) → Bool) ≃ (↥(q2 (q18.run (q28.run i))) → Bool)))) q38
                                                                             (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q42) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q37 _ p _ q29 q44 q30 :);
                                                                             have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q45 :); have q48 := (fun (q47 : ShelfModel.Sample) => q0 _ (q19 (q28.run q47)) (q29 q47) :);
                                                                             (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q46 q48) :) :); (Transfer.discharge _ _ GroupOnly _ _ q27 q50 :) :); (Transfer.dischargeProof _ _ _ (id
                                                                             (@instHFiniteHEquiv _ _ q4 q4)) _ (Transfer.tr_fact (IsHFinite GroupOnly) _ q17) q51 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q53 :)
                                                                           exact Transfer.doneClose _ _ q55); clear p; intro capture capture p); simp

lemma menu_bound : precision.Mod (hlog (HFinset.card fullMenu + 1)) := by
  have c : HFinset.card fullMenu = hcard GroupOnly := by rw [fullMenu, HFinset.card_univ]
  rw [c]
  have h (n : ℕˢ) : |hlog ((n:ℝˢ)+1)| ≤ n := by
    (suffices q0 : ∀ (x3 : ℕ), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Real.log (Nat.cast x3 + 1))) (Nat.cast x3) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 : (Hy ℝ) := hnatCast n + 1
        let q5 := hlog q4
        have q6 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q5
        have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q7 q5 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ q8 (@Transfer.Prog.models_empty q7) q9 :);
          have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q10 (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q12 :)
        have q15 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast n) 1
        have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i))
          (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q18 (@Transfer.tr_std q1 ℝ 1) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _
          (fun i => Nat.cast (q2 i) + 1) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q19) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q4) _ q20 :); have q22 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ q5 _ (fun i => Real.log (Nat.cast (q2 i) + 1)) (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q22 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|q5|) _ (fun i => |Real.log (Nat.cast (q2 i) + 1)|) (@Transfer.Prog.models_empty q1) (Transfer.rep_rewrite _ _ _ q6 _ _ q23) :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) q24 q17 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :);
          have q28 := (Transfer.finish _ _ q26 (fun (q27 : ShelfModel.Sample) => q0 (q2 q27)) :); (Transfer.doneBase q1 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :)
        exact Transfer.doneClose _ _ q31); clear n; intro n); rw [abs_of_nonneg (Real.log_nonneg (by simp))]
    simpa using Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < n+1)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := hlog (hnatCast (hcard GroupOnly) + 1)
   have q3 := @Nat.le_of_ble_eq_true (Nat.succ 0) 502900000 rfl
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Q 0
   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 502900000) (Tropic.Step.one q5)) (@Iff.refl _) (Q_gap q3)
   have q8 := Tropic.Step.cmp_link q5 (Scale.v precision) (Q 502900000) (Tropic.Step.one q5) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
   let q9 := |q2|
   let q10 := Tropic.Op.sub q5 q9 (Tropic.Op.neg q5 q2)
   let q11 := Tropic.Op.sub q5 q9 q2
   let q12 : (Tropic.Basis q5) := { base := 31, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6)
                                      (Tropic.fork q5 4 (fun h => q10) fun h => Q 502900000))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Op.neg q5 q2) (Tropic.fork q5 7 (fun h => Tropic.Step.zero q5) fun h => q11))
     (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q9) fun h => Tropic.Op.sub q5 (hnatCast (hcard GroupOnly)) q6) (Tropic.fork q5 11 (fun h => hnatCast (hcard GroupOnly)) fun h => Tropic.Op.sub q5 q9 (hnatCast (hcard GroupOnly))))) }
   have q13 := Tropic.spot_intro q5 q12 0 (Tropic.Step.one q5) 31 rfl rfl
   have q14 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v precision) q6) _ (Tropic.Mag.ofOne _ _ _ q13)
   have q15 := Tropic.spot_intro q5 q12 2 (Tropic.Step.cost q5 q6) 31 rfl rfl
   have q16 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v precision) q6)
   have q17 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q16)
   have q20 := fun (q18 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q18)
   let q21 := Tropic.Step.two q5
   have q22 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v precision) q6)
   have q23 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q5 q12 3 q6 31 rfl rfl) _ _ q15 (Tropic.Step.cost_lb q5 q6) q20 q22
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q11 _ (@Tropic.spot_intro q5 q12 8 q11 31 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 1 q2 31 rfl rfl) q9 _ (@Tropic.spot_intro q5 q12 9 q9 31 rfl rfl)
     (@Tropic.Op.subRow q5 q9 q2))) _ (@Tropic.Lin.radd q5 q12 q10 _ (Tropic.spot_intro q5 q12 4 q10 31 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 6 _ 31 rfl rfl) q9 _ (@Tropic.spot_intro q5 q12 9 q9 31 rfl rfl) (@Tropic.Op.subRow q5 q9 _))
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 6 _ 31 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 1 q2 31 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 7 _ 31 rfl rfl)
     (@Tropic.Op.negRow q5 q2))) _ q25
   have q27 := Tropic.spot_intro q5 q12 7 (Tropic.Step.zero q5) 31 rfl rfl
   have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Lin.ofGood _ _ false q2 true _ _ q27 rfl)
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 10 _ 31 rfl rfl) q6 _ (Tropic.spot_intro q5 q12 3 q6 31 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 11 _ 31 rfl rfl)
     (@Tropic.Op.subRow q5 _ q6)) 2) _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 6 _ 31 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 1 q2 31 rfl rfl) _ _ q27 (@Tropic.Op.negRow q5 q2))
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q10 _ (Tropic.spot_intro q5 q12 4 q10 31 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 6 _ 31 rfl rfl) q9 _ (@Tropic.spot_intro q5 q12 9 q9 31 rfl rfl)
     (@Tropic.Op.subRow q5 q9 _))) _ (@Tropic.Lin.rzTimes q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 12 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 11 _ 31 rfl rfl) q9 _ (@Tropic.spot_intro q5 q12 9 q9 31 rfl rfl)
     (@Tropic.Op.subRow q5 q9 _)) 2)
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q11 _ (Tropic.spot_intro q5 q12 8 q11 31 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 1 q2 31 rfl rfl) q9 _ (@Tropic.spot_intro q5 q12 9 q9 31 rfl rfl)
     (@Tropic.Op.subRow q5 q9 q2))) _ q32
   have q34 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q33)
   have q35 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
   have q36 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q27 (Tropic.Step.of_zero _ _ false q35)
   have q40 := Tropic.spot_intro q5 q12 10 (Tropic.Op.sub q5 (hnatCast (hcard GroupOnly)) q6) 31 rfl rfl
   have q41 := Tropic.Op.leSub q5 (hnatCast (hcard GroupOnly)) q6
   have q42 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (hnatCast (hcard GroupOnly)) q6)) q41 (@And.right _ _ sizes)
   have q43 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q40 q42) 2
   have q44 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q5 q12 4 q10 31 rfl rfl) (@Tropic.Op.maxY q5 q2 _)
   have q45 := Tropic.Op.leSub q5 q9 (hnatCast (hcard GroupOnly))
   have q46 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q9 (hnatCast (hcard GroupOnly)))) q45 (h (hcard GroupOnly))
   have q47 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q5 q12 12 _ 31 rfl rfl) q46
   have q48 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q47 2
   have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 4)) q44 _ q48
   have q61 := Tropic.spot_intro q5 q12 5 (Q 502900000) 31 rfl rfl
   have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q61 q7 q8 _ (@Tropic.Mag.weak q5 q12 _ _ _ _ q61 _ _ q13 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.leftMark q5 _ _ q6 q16))
     (@Tropic.checked q5 q12 _ 31 rfl rfl)
   have q72 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q27 (Tropic.Step.of_zero _ _ false q35)
   have q77 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (@Tropic.Lin.ofGood q5 q12 _ q10 _ _ _ q40 q42) 2
   have q78 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q5 q12 8 q11 31 rfl rfl) (@Tropic.Op.maxX q5 q2 _)
   have q79 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (@Tropic.Lin.ofGood q5 q12 _ q10 _ _ _ (@Tropic.spot_intro q5 q12 12 _ 31 rfl rfl) q46) 2
   have q80 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 8)) q78 _ q79
   have q92 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))))) 31 rfl rfl
   have q95 := fun (q1 : ¬Scale.Mod precision q2) => have q52 := (Tropic.Step.cmp_z q5 (Scale.v precision) q2 (Tropic.Step.one q5) q1 :); have q64 := (fun (q29 : Tropic.Cmp q5 q21 q2 q11) => have q54 := (fun
     (q51 : Tropic.Good q5 true true q11) => have q53 := (Tropic.Step.sign_zero _ q11 (@Tropic.Op.maxX q5 q2 _) q51 :); (Tropic.Step.cmp_link _ _ _ _ q29 q52 q53 :) :); have q56 := (fun (q30 : ¬Tropic.Cmp q5 q21 q11 q6) =>
     have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 3 q6 31 rfl rfl) q30 :); have q38 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q37 2 :);
     have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 7)) q36 _ q38 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q34 _ q39) _ (Tropic.Lin.plus _ _ _ _ _ q43 _ q49) :);
     (Tropic.Lin.finish q5 q12 true q11 true (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro q5 q12 8 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot
     (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 7)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) 2) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 4)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) 2)))) q50 0 (@Tropic.checked q5 q12 _ 31 rfl rfl) q54 :) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q12 8 q11 31 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q6 31 rfl rfl) (Classical.byContradiction q56) (Tropic.Step.cmp_link _ _ _ _ q29 q52) q22 :); have q58 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q5 q12 _ q21 q2 _ (Tropic.spot_intro q5 q12 1 q2 31 rfl rfl) q11 _ (Tropic.spot_intro q5 q12 8 q11 31 rfl rfl) q29 (@Tropic.Step.cmp_z q5 _ q2 _ q1) q22) _ q57 :); have q59 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q14 _ q17) _ (Tropic.Mag.plus _ _ _ _ q23 _ q58) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q5 q12 1 q2 31 rfl rfl) q1 q8 _ q59 (@Tropic.checked q5 q12 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q60 q62) :) :); have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 8 q11 31 rfl rfl) q64 :); have q69 := (fun (q24 : ¬Tropic.Cmp q5 q21 q2 q10) =>
     have q66 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q12 4 q10 31 rfl rfl) q24 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 8)) q65 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 4))) q66 :); (Tropic.Lin.finish q5 q12 false q2 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q5 q12 1 q2 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))
     (Tropic.Lin.plus _ _ _ _ _ q28 _ q67) 1 (@Tropic.checked q5 q12 _ 31 rfl rfl) q52 :) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 31 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q10 31 rfl rfl)
     (Classical.byContradiction q69) q52 q22 :); have q85 := (fun (q82 : Tropic.Good q5 true true q10) => have q83 := (Tropic.Step.sign_zero _ q10 (@Tropic.Op.maxY q5 q2 _) q82 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q69) q52 q83 :) :); have q87 := (fun (q71 : ¬Tropic.Cmp q5 q21 q10 q6) => have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 3 q6 31 rfl rfl) q71 :);
     have q74 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q73 2 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 7)) q72 _ q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q5 q12 _ q10 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q33)) _ q75 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ q76 _ (Tropic.Lin.plus _ _ _ _ _ q77 _ q80) :); (Tropic.Lin.finish q5 q12 true q10 true (Tropic.Pack.spot
     (Nat.pow 31 4)) (Tropic.spot_intro q5 q12 4 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10))
     (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 3))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 12))) 2)))) q81 0 (@Tropic.checked q5 q12 _ 31 rfl rfl) q85 :) :); have q88 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q52 :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q12 4 q10 31 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q6 31 rfl rfl) (Classical.byContradiction q87) q88 q22 :); have q90 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q70 _ q89) :);
     have q91 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q14 _ q17) _ q90 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q5 q12 1 q2 31 rfl rfl) q1 q8 _ q91 q92 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q62) :)
   exact Classical.byContradiction q95)

abbrev Samples := Keys ⟶ᵢ Lane Keys lanes

set_option maxHeartbeats 4000000 in
lemma samples_tiny : hcard Samples ≤ tinyHorizon := by
  -- coarse growth bound like XTR.Player.laneTest but for many draws
  have h : (hcard Samples : ℝˢ) =
      hexp (hcard Keys * (lanes * (((hcard Keys:ℝˢ) + 1) * hlog 2))) := by
    (suffices q0 : ∀ (capture : Window) (capture_1 : ℕ), Nat.cast (Nat.card (↥capture → Fin capture_1 → (↥capture → Bool) × Bool)) = Real.exp (Nat.cast (Nat.card ↥capture) * (Nat.cast capture_1 * ((Nat.cast (Nat.card ↥capture) + OfNat.ofNat
       (nat_lit 1)) * Real.log (Nat.cast (nat_lit 2))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q6 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Samples)
        let q23 : (Hy ℝ) := hnatCast (hcard Keys)
        let q24 := fixed ℝ
        let q25 := q23 + 1
        have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q27 := q25 * hlog 2
        let q28 := hnatCast lanes * q27
        let q29 := q23 * q28
        have q30 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Keys)
        have q34 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast lanes) q27
        have q56 := fun (q1 : ShelfModel.Stage) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
          have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q39 :); have q54 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Window)
          (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window)
          (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 i⟩) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) q8 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet Keys) _ (fun i => ↥(q2 i) → Bool) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q9 (@Transfer.tr_std q1 Type Bool))) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q13
          (@Transfer.tr_std q1 Type Bool) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Keys) _ q9 :); have q32 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (hcard Keys) _ (fun i => Nat.card ↥(q2 i)) (@Transfer.Prog.models_empty q1) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q23 _ (fun i => Nat.cast (Nat.card ↥(q2 i)))
          (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q32) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q23 1) _ (@Transfer.Prog.models_push q1 _ _ q24 _ _ _ _ q33
          (@Transfer.tr_std q1 ℝ _)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q25 _ (fun i => Nat.cast (Nat.card ↥(q2 i)) + 1) (@Transfer.Prog.models_empty q1) q37 :); have q41 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q24 _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q38 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q25 (hlog 2)) _ q41 :); have q52 := (fun (q4 : ShelfModel.Sample → ℕ)
          (q5 : Rep q1 (SlackN 690000000) q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :);
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin lanes) _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q11 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (ProdObj (Packet Keys) Bit) _ (fun i => (↥(q2 i) → Bool) × Bool) q12 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ (Lane Keys lanes) _ (fun i => Fin (q4 i) → (↥(q2 i) → Bool) × Bool) q9 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Samples _ (fun i => ↥(q2 i) → Fin (q4 i) → (↥(q2 i) → Bool) × Bool) (@Transfer.Prog.models_empty q1) q19 :);
          have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Samples) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Samples) _ (fun i => Nat.card (↥(q2 i) → Fin
          (q4 i) → (↥(q2 i) → Bool) × Bool)) (@Transfer.Prog.models_empty q1) q21 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast lanes) _ q10 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q24 _ (hnatCast lanes) _ (fun i => Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) q35 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q27 _ (fun i => (Nat.cast (Nat.card ↥(q2 i)) + 1) * Real.log
          (Nat.cast 2)) q36 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q28 _ (fun i => Nat.cast (q4 i) * ((Nat.cast (Nat.card ↥(q2 i)) + 1) * Real.log (Nat.cast 2))) q33
          (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q43) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q23 q28) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q29 _ (fun i =>
          Nat.cast (Nat.card ↥(q2 i)) * (Nat.cast (q4 i) * ((Nat.cast (Nat.card ↥(q2 i)) + 1) * Real.log (Nat.cast 2)))) (@Transfer.Prog.models_empty q1) q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q29) _ q46 :);
          have q48 := (Transfer.tr_eq _ _ (hnatCast (hcard Samples)) (hexp q29) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q22) q47 :); have q50 := (fun (q49 : ShelfModel.Sample) => q0 (q2 q49) (q4 q49) :); (Transfer.doneBase q1 _
          (Transfer.finish _ _ q48 q50) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q54 :)
        exact Transfer.doneClose _ _ q56); intro capture capture)
    rw [Real.exp_nat_mul, Real.exp_nat_mul, add_mul, Real.exp_add, one_mul,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
    simp
  have c : Cloud 2 ≤ (horizonN : ℝˢ) := by change _ ≤ horizonH; (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 := Cloud 2
                                                                 let q3 := Cloud 1
                                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                 let q6 := Tropic.Step.one q5
                                                                 have q7 := @Iff.mp _ (¬Tropic.Cmp q5 q3 horizonH q6) (Iff.refl (¬Grow q3 horizonH 1)) (And.right (And.right (Cloud_growth 1)))
                                                                 have q10 := fun (q8 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                                                 let q11 := Tropic.Op.sub q5 q2 horizonH
                                                                 let q12 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => horizonH) fun h => Tropic.Step.cost q5 q2))
                                                                                                    (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q2) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q3) fun h => q11)) }
                                                                 have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl)
                                                                 let q14 := Tropic.Mag.join q5 q3 q2
                                                                 have q15 := Tropic.Mag.rightMark q5 q14 q3 q2 (Tropic.Mag.rootMark q5 q14)
                                                                 have q16 := Tropic.spot_intro q5 q12 2 (Tropic.Step.cost q5 q2) 9 rfl rfl
                                                                 have q17 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q13) _ (Tropic.Mag.marked _ _ _ _ _ q16 q15)
                                                                 have q20 := fun (q18 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _
                                                                   (@Cloud_growth _)) (Tropic.Step.of_zero q5 q2 true q18)
                                                                 let q21 := Tropic.Step.two q5
                                                                 have q22 := Tropic.Mag.weak q5 q12 q14 q21 q2 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q12 3 q2 9 rfl rfl) (Tropic.Step.cost q5 q2) (Tropic.Pack.spot
                                                                   (Nat.pow 9 2)) q16 (Tropic.Step.cost_lb q5 q2) q20 (Tropic.Mag.twoMark q5 q14)
                                                                 have q24 := Tropic.Lin.ofZero _ _ true horizonH _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q11 _ (@Tropic.spot_intro q5 q12 6 q11 9 rfl rfl) _ _
                                                                   (Tropic.spot_intro q5 q12 1 horizonH 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 3 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                                                                 have q35 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                 have q37 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q14)
                                                                 have q38 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q12 5 _ 9 rfl rfl) q37
                                                                 have q39 := Cloud_gap (@Nat.le_of_ble_eq_true (Nat.succ 1) 2 rfl)
                                                                 have q40 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q3 q6) (@Iff.refl _) q39
                                                                 have q41 := Tropic.spot_intro q5 q12 5 (Tropic.Step.cost q5 q3) 9 rfl rfl
                                                                 have q42 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q5 q12 4 q3 9 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q5 q3) (Tropic.Step.cmp_z _ _ _ _ q40)
                                                                   (Tropic.Mag.twoMark q5 q14)
                                                                 have q43 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q13) _ (Tropic.Mag.plus _ _ _ _ q38 _ q42)
                                                                 have q44 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                                                                 have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q3 9 rfl rfl) q40 q10 _ q43 q44
                                                                 have q47 := fun (q1 : ¬q2 ≤ horizonH) => have q28 := (fun (q26 : ¬Tropic.Good q5 true false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 _)
                                                                   (@Tropic.Step.sign_cover q5 q11 q26)) :); have q29 := (Tropic.Lin.ofGood q5 q12 true horizonH false q11 (Tropic.Pack.spot (Nat.pow 9 6))
                                                                   (Tropic.spot_intro q5 q12 6 q11 9 rfl rfl) (Classical.byContradiction q28) :); have q32 := (fun (q23 : ¬Tropic.Cmp q5 q21 horizonH q2) =>
                                                                   have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 3 q2 9 rfl rfl) q23 :); have q30 := (Tropic.Lin.plus q5 q12 true horizonH (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 9 3))) q25 (Tropic.Pack.spot (Nat.pow 9 6)) q29 :); (Tropic.Lin.finish q5 q12 true horizonH true (Tropic.Pack.spot (Nat.pow 9 1))
                                                                   (Tropic.spot_intro q5 q12 1 horizonH 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.spot
                                                                   (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.spot
                                                                   (Nat.pow 9 6)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q30) 0 (@Tropic.checked q5 q12 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ _) (@And.left _ _ horizon_inf)) :) :);
                                                                   have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 horizonH 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q2 9 rfl rfl) (Classical.byContradiction q32)
                                                                   (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 q14) :); have q34 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q22 _ q33) :);
                                                                   have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 horizonH 9 rfl rfl) q7 q10 _ q34 q35 :);
                                                                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q45) :)
                                                                 exact Classical.byContradiction q47)
  have d : ((idx : ℝˢ)+1) *
      (hcard Keys * (lanes * (((hcard Keys:ℝˢ)+1) * hlog 2))) ≤ Slack 2 := by
    unfold lanes; (set_option backward.isDefEq.respectTransparency false in
                   let q2 : (Hy ℝ) := hnatCast idx
                   let q3 := q2 + 1
                   let q4 : (Hy ℝ) := hnatCast (hcard Keys)
                   let q5 : (Hy ℝ) := hnatCast (SlackN 690000000)
                   let q6 := q4 + 1
                   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let q8 := hlog 2
                   let q9 := q6 * q8
                   let q10 := q5 * q9
                   let q11 := q4 * q10
                   let q12 := q3 * q11
                   let q13 := Slack 2
                   have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q16 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q15 }
                   let q17 := Tropic.Step.one q16
                   have q19 := fun (q14 : Tropic.Good q16 false false q17) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q14)
                   let q22 := Q 0
                   let q23 := Slack 690000000
                   let q24 := Tropic.Op.sub q16 q4 q22
                   let q25 := Tropic.Op.sub q16 q8 q17
                   let q26 := hlog q22
                   let q27 := Q 509999999
                   let q28 := Tropic.Op.inv q16 2
                   let q29 : (Tropic.Basis q16) := { base := 43, env := Tropic.fork q16 13 (Tropic.fork q16 6 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q17) (Tropic.fork q16 1 (fun h => q13) fun h => q6)) (Tropic.fork q16 4
                                                       (Tropic.fork q16 3 (fun h => q8) fun h => q9) (Tropic.fork q16 5 (fun h => q5) fun h => q10))) (Tropic.fork q16 9 (Tropic.fork q16 7 (fun h => q4) (Tropic.fork q16 8 (fun h => q11)
                                                       fun h => q3)) (Tropic.fork q16 11 (Tropic.fork q16 10 (fun h => q12) fun h => Tropic.Step.cost q16 q2) (Tropic.fork q16 12 (fun h => q2) fun h => Tropic.Step.cost q16 q22))))
                                                       (Tropic.fork q16 20 (Tropic.fork q16 16 (Tropic.fork q16 14 (fun h => q22) (Tropic.fork q16 15 (fun h => Tropic.Step.cost q16 q23) fun h => q23)) (Tropic.fork q16 18 (Tropic.fork q16 17
                     (fun h => q24) fun h => q25) (Tropic.fork q16 19 (fun h => q26) fun h => Tropic.Step.cost q16 q26))) (Tropic.fork q16 23 (Tropic.fork q16 21 (fun h => q27) (Tropic.fork q16 22 (fun h => Tropic.Step.cost q16 q27)
                     fun h => Tropic.Op.sub q16 q12 q13)) (Tropic.fork q16 25 (Tropic.fork q16 24 (fun h => Tropic.Op.sub q16 q5 q23) fun h => q28) (Tropic.fork q16 26 (fun h => 1 / 2) fun h => Tropic.Op.sub q16 (1 / 2) q8)))) }
                   have q30 := Tropic.spot_intro q16 q29 23 (Tropic.Op.sub q16 q12 q13) 43 rfl rfl
                   have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 10 q12 43 rfl rfl) (Tropic.Op.subRow q16 q12 q13)
                   have q32 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzNeg _ _ _ q31)
                   have q42 := @Nat.le_of_ble_eq_true (Nat.succ 2) 690000000 rfl
                   have q43 := @Iff.mp _ (¬Tropic.Cmp q16 q23 q13 q17) (@Iff.refl _) (Slack_gap q42)
                   let q45 := Tropic.Step.two q16
                   let q49 := Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 q23 q2) q26) q22) q27
                   have q61 := Tropic.spot_intro q16 q29 11 (Tropic.Step.cost q16 q2) 43 rfl rfl
                   have q62 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q16 q49 _ q22 (@Tropic.Mag.leftMark q16 q49 _ q27 (@Tropic.Mag.rootMark q16 q49)))
                   have q63 := Tropic.Mag.marked _ _ _ _ _ q61 (Tropic.Mag.rightMark _ _ _ _ q62)
                   let q65 := Tropic.Step.zero q16
                   have q67 := fun (q64 : Tropic.Good q16 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q16 true true q2) (Tropic.Op.ltNot q16 q65 q2) (@And.left _ _ idx_growth) (Tropic.Step.of_zero q16 q2 true q64)
                   have q68 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q16 q29 12 q2 43 rfl rfl) _ _ q61 (Tropic.Step.cost_lb q16 q2) q67 (Tropic.Mag.twoMark q16 q49)
                   have q69 := Tropic.spot_intro q16 q29 13 (Tropic.Step.cost q16 q22) 43 rfl rfl
                   have q70 := Tropic.Mag.marked _ _ _ _ _ q69 (@Tropic.Mag.rightMark q16 q49 _ q22 (@Tropic.Mag.leftMark q16 q49 _ q27 (@Tropic.Mag.rootMark q16 q49)))
                   have q71 := @Iff.mp _ (¬Tropic.Cmp q16 q26 q22 q17) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
                   have q72 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) _ _ q69 (Tropic.Step.cost_lb q16 q22) (Tropic.Step.cmp_z _ _ _ _ q71) (Tropic.Mag.twoMark q16 q49)
                   have q73 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q16 q29 15 _ 43 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q62)
                   have q74 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q72 2) _ q73
                   have q75 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q70 2) _ q74
                   have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q63 _ q68) _ q75
                   have q80 := fun (q78 : Tropic.Good q16 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q16 true true q23) (Tropic.Op.ltNot q16 q65 q23) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q16 q23 true q78)
                   have q81 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) _ _ (@Tropic.spot_intro q16 q29 15 _ 43 rfl rfl) (Tropic.Step.cost_lb q16 q23) q80 (Tropic.Mag.twoMark q16 q49)
                   have q84 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q16 q29 _ (@Tropic.Lin.radd q16 q29 q2 _ (Tropic.spot_intro q16 q29 12 q2 43 rfl rfl) q17 _ (@Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q3 _
                     (Tropic.spot_intro q16 q29 9 q3 43 rfl rfl) rfl))
                   have q86 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl)
                   have q87 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q16 (Tropic.Mag.join q16 q23 q22) q27) _ (Tropic.Mag.negUnit _ _ _ q86)
                   have q90 := Tropic.Mag.marked _ _ _ _ _ q69 (@Tropic.Mag.rightMark q16 _ q23 q22 (@Tropic.Mag.leftMark q16 _ _ q27 (@Tropic.Mag.rootMark q16 _)))
                   have q92 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q16 q29 15 _ 43 rfl rfl) (@Tropic.Mag.leftMark q16 _ q23 q22 (@Tropic.Mag.leftMark q16 _ _ q27 (@Tropic.Mag.rootMark q16 _)))
                   have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q16 q29 _ _ (@Tropic.Mag.weak q16 q29 _ q45 q22 _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) _ _ q69 (Tropic.Step.cost_lb q16 q22) (Tropic.Step.cmp_z _ _ _ _ q71)
                     (@Tropic.Mag.twoMark q16 _)) 2) _ q92
                   have q98 := Tropic.Mag.twoMark q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 q23 q22) q27)
                   have q102 := @Iff.mp _ (Tropic.Good q16 true true q24) (Tropic.Op.leSub q16 q4 q22) (@And.left _ _ sizes)
                   have q103 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) q102
                   have q121 := Tropic.spot_intro q16 q29 24 (Tropic.Op.sub q16 q5 q23) 43 rfl rfl
                   have q122 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q16 q5 q23) (@SlackN_cast _))
                   have q138 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q16 2)
                   have q139 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ q138
                   have q140 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q139) _ (@Tropic.Lin.rzNeg q16 q29 _ (@Tropic.Lin.radd q16 q29 q24 _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) q22 _
                     (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q4 _ (Tropic.spot_intro q16 q29 7 q4 43 rfl rfl) (@Tropic.Op.subRow q16 q4 q22)))
                   have q141 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q29 _ (@Tropic.Lin.radd q16 q29 q4 _ (Tropic.spot_intro q16 q29 7 q4 43 rfl rfl) q17 _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q6 _
                     (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) rfl)) _ q140
                   have q153 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzPlus q16 q29 _ q139 _ (@Tropic.Lin.radd q16 q29 q25 _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) q17 _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q8 _
                     (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) (@Tropic.Op.subRow q16 q8 q17)))
                   have q164 := Tropic.checked q16 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 43 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) 2))) 43 rfl rfl
                   have q166 := fun (q161 : ¬Tropic.Cmp q16 q45 q28 q17) => have q162 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ _
                     (@Tropic.Lin.ofZero q16 q29 _ q28 _ (Tropic.Lin.rzNeg _ _ _ q139)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) q162 :);
                     (Tropic.Lin.finish q16 q29 true q28 true (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) q163 1 q164 (Tropic.Op.scalePos _ _ _ _ q138) :)
                   have q169 := fun (q167 : Tropic.Good q16 false false q28) => Tropic.Op.scalePos _ _ _ _ q138 (Tropic.Step.of_zero _ _ true q167)
                   have q170 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) (Classical.byContradiction q166) q169 q98
                   have q175 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509999999 rfl
                   have q176 := @Iff.mp _ (¬Tropic.Cmp q16 q22 q27 q17) (@Iff.refl _) (Q_gap q175)
                   have q177 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q16 q29 21 q27 43 rfl rfl) _ _ (@Tropic.spot_intro q16 q29 22 _ 43 rfl rfl) (Tropic.Step.cost_lb q16 q27) (Tropic.Step.cmp_z _ _ _ _ q176) q98
                   have q178 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q16 q29 _ q27 _ (@Tropic.spot_intro q16 q29 22 _ 43 rfl rfl) (@Tropic.Mag.rightMark q16 _ _ q27 (@Tropic.Mag.rootMark q16 _))) _ q177
                   have q179 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q29 _ _ q86) _ q178
                   have q180 := Tropic.checked q16 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0))
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))))) 43 rfl rfl
                   have q181 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 21 q27 43 rfl rfl) q176 q19 _ q179 q180
                   have q182 := @Iff.mp _ (¬Tropic.Cmp q16 q27 q23 q17) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                   have q183 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q29 _ _ q86) _ (@Tropic.Mag.plus q16 q29 _ _ q92 _ (@Tropic.Mag.weak q16 q29 _ q45 q23 _ (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) _ _
                     (@Tropic.spot_intro q16 q29 15 _ 43 rfl rfl) (Tropic.Step.cost_lb q16 q23) q80 q98))
                   have q184 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) q182 q19 _ q183 (@Tropic.checked q16 q29 _ 43 rfl rfl)
                   have q195 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q16 q17 2) (Tropic.Op.oneRow q16)
                   have q196 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q16 q29 26 (1 / 2) 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) _ _ q195
                   have q197 := Tropic.Lin.rzPlus _ _ _ q139 _ (Tropic.Lin.rzTimes _ _ _ q196 2)
                   have q198 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q16 q29 _ (@Tropic.Lin.radd q16 q29 _ _ (@Tropic.spot_intro q16 q29 27 _ 43 rfl rfl) q8 _ (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) _ _
                     (Tropic.spot_intro q16 q29 26 (1 / 2) 43 rfl rfl) (@Tropic.Op.subRow q16 _ q8)) 2) _ (@Tropic.Lin.rzTimes q16 q29 _ (@Tropic.Lin.radd q16 q29 q25 _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) q17 _
                     (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q8 _ (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) (@Tropic.Op.subRow q16 q8 q17)) 2)
                   have q199 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q197 _ q198)
                   have q201 := Tropic.spot_intro q16 q29 27 (Tropic.Op.sub q16 (1 / 2) q8) 43 rfl rfl
                   have q202 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 (1 / 2) q8)) (Tropic.Op.leSub q16 (1 / 2) q8) (@And.left _ _ hlog_two)
                   have q203 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q201 q202) 2
                   have q238 := Tropic.Lin.ofGood _ _ true q24 false _ _ (Tropic.spot_intro q16 q29 7 q4 43 rfl rfl) (trop_hnatCast (hcard Keys))
                   have q269 := Tropic.checked q16 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                     (Tropic.Pack.spot (Nat.pow 43 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 1))) 2))
                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))) 2) (Tropic.Pack.times
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 0))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))) 2))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 18)) 2))) 43 rfl rfl
                   have q323 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q16 q49 _ q22 (@Tropic.Mag.leftMark q16 q49 _ q27 (@Tropic.Mag.rootMark q16 q49)))
                   have q324 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q16 q29 20 _ 43 rfl rfl) q323
                   have q327 := fun (q325 : Tropic.Good q16 false false q26) => @Iff.mp (0 < q26) (¬Tropic.Good q16 true true q26) (Tropic.Op.ltNot q16 q65 q26) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q16 q26 true q325)
                   have q328 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q16 q29 19 q26 43 rfl rfl) _ _ (@Tropic.spot_intro q16 q29 20 _ 43 rfl rfl) (Tropic.Step.cost_lb q16 q26) q327 (Tropic.Mag.twoMark q16 q49)
                   have q329 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _ (Tropic.Mag.plus _ _ _ _ q324 _ q328)
                   have q330 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 19 q26 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                     (@And.right _ _ idx_growth))) q19 _ q329 (@Tropic.checked q16 q29 _ 43 rfl rfl)
                   have q332 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q16 q29 22 _ 43 rfl rfl) (@Tropic.Mag.rightMark q16 q49 _ q27 (@Tropic.Mag.rootMark q16 q49))
                   have q333 := Tropic.Mag.plus _ _ _ _ q332 _ (@Tropic.Mag.weak q16 q29 q49 q45 q27 _ (Tropic.spot_intro q16 q29 21 q27 43 rfl rfl) _ _ (@Tropic.spot_intro q16 q29 22 _ 43 rfl rfl) (Tropic.Step.cost_lb q16 q27)
                     (Tropic.Step.cmp_z _ _ _ _ q176) (Tropic.Mag.twoMark q16 q49))
                   have q334 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _ q333
                   have q335 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 21 q27 43 rfl rfl) q176 q19 _ q334 q180
                   have q345 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) (Classical.byContradiction q166) q169 (Tropic.Mag.twoMark q16 q49)
                   have q451 := Tropic.checked q16 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7))
                     (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 43 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 12))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14)))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 43 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))))) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17)))))))))) 43 rfl rfl
                   have q455 := fun (q1 : ¬q12 ≤ q13) => have q36 := (fun (q34 : ¬Tropic.Good q16 true false (Tropic.Op.sub q16 q12 q13)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q16 q12 q13) (@Tropic.Step.sign_cover q16 _ q34)) :);
                     have q37 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q30 (Classical.byContradiction q36) :); have q40 := (fun (q21 : ¬Tropic.Promo q16 true q13 q12) => have q33 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                     (Tropic.spot_intro q16 q29 10 q12 43 rfl rfl) q21 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) q33 (Tropic.Pack.spot (Nat.pow 43 23)) q37 :);
                     (Tropic.Lin.finish q16 q29 true q13 true (Tropic.Pack.spot (Nat.pow 43 1)) (@Tropic.spot_intro q16 _ 1 q13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.spot (Nat.pow 43 23))))
                     (Tropic.Lin.plus _ _ _ _ _ q32 _ q38) 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q16 _ q13) (@And.left _ _ (@Slack_growth _))) :) :); have q41 := (Tropic.Step.promo_cmp _ _ _ _
                     (Classical.byContradiction q40) :); have q47 := (fun (q20 : Tropic.Good q16 false false q9) => have q44 := (Tropic.Step.prod_right q16 q4 q10 q11 rfl (Tropic.Step.prod_right q16 q5 q9 q10 rfl q20) :);
                     (Tropic.Step.cmp_link _ q45 _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Step.prod_right q16 q3 q11 q12 rfl q44) :) :); have q48 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) _ _
                     (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 4 q9 43 rfl rfl) (@Eq.refl (Hy ℝ) q9) q47 :); have q53 := (fun (q50 : Tropic.Good q16 false false q10) =>
                     have q51 := (Tropic.Step.prod_right q16 q3 q11 q12 rfl (Tropic.Step.prod_right q16 q4 q10 q11 rfl q50) :); (Tropic.Step.cmp_link _ q45 _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q43) q51 :) :);
                     have q54 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q16 q29 5 q5 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 4 q9 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 6 q10 43 rfl rfl) rfl q53 :);
                     have q55 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q48) _ (Tropic.Mag.ofUnit _ _ q49 _ q54) :); have q58 := (fun (q56 : Tropic.Good q16 false false q11) => Tropic.Step.cmp_link _ q45 _ _ q41
                     (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Step.prod_right q16 q3 q11 q12 rfl q56) :); have q59 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q16 q29 7 q4 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 6 q10 43 rfl rfl) _ _
                     (Tropic.spot_intro q16 q29 8 q11 43 rfl rfl) rfl q58 :); have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q59) _ (@Tropic.Mag.ofUnit q16 q29 q49 _ (@Tropic.Mag.ofMul q16 q29 q3 _
                     (@Tropic.spot_intro q16 q29 9 q3 43 rfl rfl) q11 _ (Tropic.spot_intro q16 q29 8 q11 43 rfl rfl) q12 _ (Tropic.spot_intro q16 q29 10 q12 43 rfl rfl) rfl (@Tropic.Step.cmp_link q16 q45 q13 q12 q41
                     (Tropic.Step.cmp_z _ _ _ _ q43)))) :); have q77 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q55 _ q60) _ q76 :); have q82 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) _ _
                     (Tropic.spot_intro q16 q29 10 q12 43 rfl rfl) q41 (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q16 q49) :); have q88 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q16 (Tropic.Mag.join q16 q23 q22) q27) _ q48 :);
                     have q89 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q87 _ q88) _ (@Tropic.Mag.plus q16 q29 _ _ (@Tropic.Mag.ofUnit q16 q29 _ _ q54) _ (@Tropic.Mag.ofUnit q16 q29 _ _ q59)) :);
                     have q91 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q29 _ _ (@Tropic.Mag.ofMul q16 q29 q3 _ (Tropic.spot_intro q16 q29 9 q3 43 rfl rfl) q11 _ (Tropic.spot_intro q16 q29 8 q11 43 rfl rfl) q12 _
                     (Tropic.spot_intro q16 q29 10 q12 43 rfl rfl) rfl (@Tropic.Step.cmp_link q16 q45 q13 q12 q41 (Tropic.Step.cmp_z _ _ _ _ q43)))) _ (Tropic.Mag.times _ _ _ _ q90 2) :); have q94 := (Tropic.Mag.plus _ _ _ _ q89 _
                     (Tropic.Mag.plus _ _ _ _ q91 _ q93) :); have q97 := (fun (q95 : Tropic.Good q16 false false q3) => Tropic.Step.cmp_link _ q45 _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Step.prod_left q16 q3 q11 q12 rfl q95) :);
                     have q110 := (fun (q106 : Tropic.Good q16 true true q4) => have q107 := (Tropic.Step.sign_zero q16 q4 (trop_hnatCast (hcard Keys)) q106 :); have q108 := (Tropic.Step.prod_right q16 q3 q11 q12 rfl
                     (Tropic.Step.prod_left q16 q4 q10 q11 rfl q107) :); (Tropic.Step.cmp_link _ q45 _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q43) q108 :) :); have q112 := (fun (q100 : ¬Tropic.Cmp q16 q45 q4 q22) =>
                     have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q100 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))) q101
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))) q103 :); have q105 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q29 _ q4 _ (@Tropic.Lin.radd q16 q29 q24 _
                     (@Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) q22 _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q4 _ (Tropic.spot_intro q16 q29 7 q4 43 rfl rfl) (@Tropic.Op.subRow q16 q4 q22))) _ q104 :);
                     (Tropic.Lin.finish q16 q29 true q4 true (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.spot_intro q16 q29 7 q4 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17))
                     (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 17))))) q105 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q110 :) :); have q116 := (fun (q113 : Tropic.Good q16 false false q4) => have q114 := (Tropic.Step.prod_right q16 q3 q11 q12 rfl
                     (Tropic.Step.prod_left q16 q4 q10 q11 rfl q113) :); (Tropic.Step.cmp_link _ q45 _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q43) q114 :) :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q16 q29 7 q4 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) (Classical.byContradiction q112) q116 q98 :); have q129 := (fun (q125 : Tropic.Good q16 true true q5) =>
                     have q126 := (Tropic.Step.sign_zero q16 q5 (trop_hnatCast (SlackN 690000000)) q125 :); have q127 := (Tropic.Step.prod_right q16 q4 q10 q11 rfl (Tropic.Step.prod_left q16 q5 q9 q10 rfl q126) :);
                     (Tropic.Step.cmp_link _ q45 _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Step.prod_right q16 q3 q11 q12 rfl q127) :) :); have q131 := (fun (q119 : ¬Tropic.Cmp q16 q45 q5 q23) =>
                     have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) q119 :); have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))) q120
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q121 q122) :); have q124 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q29 _ q5 _ (@Tropic.Lin.radd q16 q29 _ _
                     (@Tropic.spot_intro q16 q29 24 _ 43 rfl rfl) q23 _ (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) q5 _ (Tropic.spot_intro q16 q29 5 q5 43 rfl rfl) (@Tropic.Op.subRow q16 q5 q23))) _ q123 :);
                     (Tropic.Lin.finish q16 q29 true q5 true (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.spot_intro q16 q29 5 q5 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24))
                     (Tropic.Pack.spot (Nat.pow 43 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 24))))) q124 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q129 :) :); have q135 := (fun (q132 : Tropic.Good q16 false false q5) => have q133 := (Tropic.Step.prod_right q16 q4 q10 q11 rfl
                     (Tropic.Step.prod_left q16 q5 q9 q10 rfl q132) :); (Tropic.Step.cmp_link _ q45 _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Step.prod_right q16 q3 q11 q12 rfl q133) :) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q16 q29 5 q5 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) (Classical.byContradiction q131) q135 q98 :); have q143 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q29 _ _
                     (@Tropic.Mag.ofMul q16 q29 q3 _ (Tropic.spot_intro q16 q29 9 q3 43 rfl rfl) q11 _ (Tropic.spot_intro q16 q29 8 q11 43 rfl rfl) q12 _ (Tropic.spot_intro q16 q29 10 q12 43 rfl rfl) rfl
                     (@Tropic.Step.cmp_link q16 q45 q13 q12 q41 (Tropic.Step.cmp_z _ _ _ _ q43)))) _ q90 :); have q144 := (Tropic.Mag.plus _ _ _ _ q143 _ (@Tropic.Mag.plus q16 q29 _ _ (@Tropic.Mag.weak q16 q29 _ q45 q22 _
                     (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) _ _ q69 (Tropic.Step.cost_lb q16 q22) (Tropic.Step.cmp_z _ _ _ _ q71) q98) _ q92) :); have q145 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q16 q29 _ _
                     (@Tropic.Mag.plus q16 q29 _ _ (@Tropic.Mag.times q16 q29 _ _ q87 2) _ q88) _ (@Tropic.Mag.plus q16 q29 _ _ (@Tropic.Mag.ofUnit q16 q29 _ _ q54) _ (@Tropic.Mag.ofUnit q16 q29 _ _ q59))) _ q144 :); have q150 := (fun
                     (q146 : Tropic.Good q16 false false q6) => have q147 := (Tropic.Step.prod_right q16 q5 q9 q10 rfl (Tropic.Step.prod_left q16 q6 q8 q9 rfl q146) :); have q148 := (Tropic.Step.prod_right q16 q3 q11 q12 rfl
                     (Tropic.Step.prod_right q16 q4 q10 q11 rfl q147) :); (Tropic.Step.cmp_link _ q45 _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q43) q148 :) :); have q159 := (fun (q155 : Tropic.Good q16 false false q8) =>
                     have q156 := (Tropic.Step.prod_right q16 q5 q9 q10 rfl (Tropic.Step.prod_right q16 q6 q8 q9 rfl q155) :); have q157 := (Tropic.Step.prod_right q16 q3 q11 q12 rfl (Tropic.Step.prod_right q16 q4 q10 q11 rfl q156) :);
                     (Tropic.Step.cmp_link _ q45 _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q43) q157 :) :); have q301 := (fun (q85 : Tropic.Cmp q16 q45 q3 q17) => have q99 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q16 q29 9 q3 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q85 q97 q98 :); have q118 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q16 q29 _ _ (@Tropic.Mag.weak q16 q29 _ q45 q23 _
                     (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) _ _ (@Tropic.spot_intro q16 q29 15 _ 43 rfl rfl) (Tropic.Step.cost_lb q16 q23) q80 (@Tropic.Mag.twoMark q16 _)) _ (@Tropic.Mag.weak q16 q29 _ q45 q13 _
                     (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) q12 _ (Tropic.spot_intro q16 q29 10 q12 43 rfl rfl) q41 (Tropic.Step.cmp_z _ _ _ _ q43) (@Tropic.Mag.twoMark q16 _))) _ (Tropic.Mag.plus _ _ _ _ q99 _ q117) :);
                     have q218 := (fun (q142 : Tropic.Cmp q16 q45 q6 q28) => have q151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q142 q150 q98 :);
                     have q186 := (fun (q154 : Tropic.Cmp q16 q45 q8 q28) => have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q154 q159 q98 :);
                     have q171 := (Tropic.Mag.plus _ _ _ _ q160 _ (Tropic.Mag.times _ _ _ _ q170 2) :); have q172 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q136 _ q151) _ q171 :); have q173 := (Tropic.Mag.plus _ _ _ _ q145 _
                     (Tropic.Mag.plus _ _ _ _ q118 _ q172) :); have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) q43 q19 _ q173
                     (@Tropic.checked q16 q29 _ 43 rfl rfl) :); have q185 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q174 q181) q184 :); (Tropic.Mag.finish _ _ q185 :) :);
                     have q187 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q186 :); have q188 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) q187 2 :);
                     have q192 := (fun (q152 : ¬Tropic.Cmp q16 q45 q8 q25) => have q189 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) q152 :); have q190 := (Tropic.Lin.plus _ _ _ _ _ q188
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) q189 :); (Tropic.Lin.finish q16 q29 false q8 true (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) 2) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 43 18))))) (Tropic.Lin.plus _ _ _ _ _ q153 _ q190) 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q159 :) :); have q193 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) (Classical.byContradiction q192) q159 q98 :); have q208 := (fun (q205 : Tropic.Good q16 true false q25) =>
                     have q206 := (Tropic.Step.sign_zero _ _ q205 (@Iff.mp _ _ (@Tropic.Op.leSub q16 q8 q17) (@And.right _ _ hlog_two)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q192) q159 q206 :) :); have q210 := (fun
                     (q194 : ¬Tropic.Cmp q16 q45 q25 q17) => have q200 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q194 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 43 0))) q200 _ q203 :); (Tropic.Lin.finish q16 q29 true q25 false (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus
                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18))
                     (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 27))) 2))) (Tropic.Lin.plus _ _ _ _ _ q199 _ q204) 1 (@Tropic.checked q16 q29 _ 43 rfl rfl) q208 :) :); have q211 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q192) q159 :);
                     have q212 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) (Classical.byContradiction q210) q211 q98 :);
                     have q213 := (Tropic.Mag.plus _ _ _ _ q193 _ (Tropic.Mag.plus _ _ _ _ q170 _ q212) :); have q214 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q136 _ q151) _ q213 :); have q215 := (Tropic.Mag.plus _ _ _ _ q145 _
                     (Tropic.Mag.plus _ _ _ _ q118 _ q214) :); have q216 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) q43 q19 _ q215
                     (@Tropic.checked q16 q29 _ 43 rfl rfl) :); have q217 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q216 q181) q184 :); (Tropic.Mag.finish _ _ q217 :) :);
                     have q219 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q218 :); have q220 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 25)) q219 2 :);
                     have q221 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q141) _ q220 :); have q254 := (fun (q224 : Tropic.Cmp q16 q45 q8 q28) => have q230 := (fun (q226 : Tropic.Cmp q16 q45 q6 q22) =>
                     have q227 := (Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.plus q16 q29 _ _ (@Tropic.Mag.plus q16 q29 _ _ q136 _ (@Tropic.Mag.weak q16 q29 _ q45 q6 _ (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) q22 _
                     (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q226 q150 q98)) _ (@Tropic.Mag.plus q16 q29 _ _ (@Tropic.Mag.weak q16 q29 _ q45 q8 _ (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) q28 _
                     (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q224 q159 q98) _ q170)) :); have q228 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _
                     (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) q43 q19 _ (Tropic.Mag.plus _ _ _ _ q94 _ q227) (@Tropic.checked q16 q29 _ 43 rfl rfl) :); have q229 := (Tropic.Mag.joinOut _ _ _ _
                     (Tropic.Mag.joinOut _ _ _ _ q228 q181) q184 :); (Tropic.Mag.finish _ _ q229 :) :); have q231 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q230 :); have q235 := (fun
                     (q225 : ¬Tropic.Cmp q16 q45 q6 q24) => have q232 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) q225 :); have q233 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                     (Nat.pow 43 14)) q231 (Tropic.Pack.spot (Nat.pow 43 17)) q232 :); (Tropic.Lin.finish q16 q29 false q6 false (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))))
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 1)))) (Tropic.Pack.swap
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))))) (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 43 25)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 17)))) (Tropic.Lin.plus _ _ _ _ _ q221 _ q233) 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q150 :) :);
                     have q236 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) (Classical.byContradiction q235) q150 q98 :); have q244 := (fun
                     (q242 : Tropic.Good q16 true false q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q235) q150 (Tropic.Step.sign_zero _ _ q242 q102) :); have q246 := (fun (q237 : ¬Tropic.Cmp q16 q45 q24 q22) =>
                     have q239 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q237 :); have q240 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 7)) q238 (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 43 14))) q239 :); have q241 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q29 _ q24 _ (@Tropic.Lin.radd q16 q29 q24 _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) q22 _
                     (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q4 _ (Tropic.spot_intro q16 q29 7 q4 43 rfl rfl) (@Tropic.Op.subRow q16 q4 q22))) _ q240 :); (Tropic.Lin.finish q16 q29 true q24 false (Tropic.Pack.spot (Nat.pow 43 17))
                     (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))))) q241 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q244 :) :);
                     have q247 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q235) q150 :); have q248 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) _ _
                     (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) (Classical.byContradiction q246) q247 q98 :); have q249 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q16 q29 _ q45 q8 _ (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) q28 _
                     (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q224 q159 q98) _ (Tropic.Mag.plus _ _ _ _ q170 _ q248) :); have q250 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q136 _ q236) _ q249 :);
                     have q251 := (Tropic.Mag.plus _ _ _ _ q94 _ (Tropic.Mag.plus _ _ _ _ q118 _ q250) :); have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _
                     (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) q43 q19 _ q251 (@Tropic.checked q16 q29 _ 43 rfl rfl) :); have q253 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q252 q181) q184 :);
                     (Tropic.Mag.finish _ _ q253 :) :); have q255 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q254 :); have q256 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 25))) q255 2 :); have q260 := (fun (q223 : ¬Tropic.Cmp q16 q45 q8 q25) => have q257 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) q223 :);
                     have q258 := (Tropic.Lin.plus _ _ _ _ _ q256 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) q257 :); (Tropic.Lin.finish q16 q29 false q8 true (Tropic.Pack.spot (Nat.pow 43 3))
                     (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 43 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.times
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))))) (Tropic.Lin.plus _ _ _ _ _ q153 _ q258) 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q159 :) :);
                     have q261 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) (Classical.byContradiction q260) q159 q98 :); have q266 := (fun
                     (q263 : Tropic.Good q16 true false q25) => have q264 := (Tropic.Step.sign_zero _ _ q263 (@Iff.mp _ _ (@Tropic.Op.leSub q16 q8 q17) (@And.right _ _ hlog_two)) :); (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q260) q159 q264 :) :); have q271 := (fun (q262 : ¬Tropic.Cmp q16 q45 q25 q17) => have q267 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q262 :);
                     have q268 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) q267 _ q203 :); (Tropic.Lin.finish q16 q29 true q25 false (Tropic.Pack.spot (Nat.pow 43 18))
                     (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                     (Tropic.Pack.spot (Nat.pow 43 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 1))) 2))
                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))) 2) (Tropic.Pack.times
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 0))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))) 2))) (Tropic.Lin.plus _ _ _ _ _ q199 _ q268) 1 q269 q266 :) :); have q272 := (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q260) q159 :); have q273 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl)
                     (Classical.byContradiction q271) q272 q98 :); have q278 := (fun (q222 : Tropic.Cmp q16 q45 q6 q22) => have q274 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q16 q29 _ _ q136 _ (@Tropic.Mag.weak q16 q29 _ q45 q6 _
                     (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) q22 _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q222 q150 q98)) _ (Tropic.Mag.plus _ _ _ _ q261 _ q273) :); have q275 := (Tropic.Mag.plus _ _ _ _ q94 _
                     (Tropic.Mag.plus _ _ _ _ q118 _ q274) :); have q276 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) q43 q19 _ q275
                     (@Tropic.checked q16 q29 _ 43 rfl rfl) :); have q277 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q276 q181) q184 :); (Tropic.Mag.finish _ _ q277 :) :);
                     have q279 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q278 :); have q283 := (fun (q137 : ¬Tropic.Cmp q16 q45 q6 q24) =>
                     have q280 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) q137 :); have q281 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) q279 (Tropic.Pack.spot
                     (Nat.pow 43 17)) q280 :); (Tropic.Lin.finish q16 q29 false q6 false (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 17)))) (Tropic.Lin.plus _ _ _ _ _ q221 _ q281) 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q150 :) :); have q284 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) (Classical.byContradiction q283) q150 q98 :); have q291 := (fun (q289 : Tropic.Good q16 true false q24) =>
                     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q283) q150 (Tropic.Step.sign_zero _ _ q289 q102) :); have q293 := (fun (q285 : ¬Tropic.Cmp q16 q45 q24 q22) => have q286 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                     (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q285 :); have q287 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 7)) q238 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))) q286 :);
                     have q288 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q29 _ q24 _ (@Tropic.Lin.radd q16 q29 q24 _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) q22 _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q4 _
                     (Tropic.spot_intro q16 q29 7 q4 43 rfl rfl) (@Tropic.Op.subRow q16 q4 q22))) _ q287 :); (Tropic.Lin.finish q16 q29 true q24 false (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl)
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 43 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))))) q288 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q291 :) :); have q294 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q283) q150 :);
                     have q295 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) (Classical.byContradiction q293) q294 q98 :);
                     have q296 := (Tropic.Mag.plus _ _ _ _ q261 _ (Tropic.Mag.plus _ _ _ _ q273 _ q295) :); have q297 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q136 _ q284) _ q296 :); have q298 := (Tropic.Mag.plus _ _ _ _ q94 _
                     (Tropic.Mag.plus _ _ _ _ q118 _ q297) :); have q299 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) q43 q19 _ q298
                     (@Tropic.checked q16 q29 _ 43 rfl rfl) :); have q300 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q299 q181) q184 :); (Tropic.Mag.finish _ _ q300 :) :);
                     have q302 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q301 :); have q306 := (fun (q83 : ¬Tropic.Cmp q16 q45 q3 q2) => have q303 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                     (Tropic.spot_intro q16 q29 12 q2 43 rfl rfl) q83 :); have q304 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 0)) q302 (Tropic.Pack.spot (Nat.pow 43 12)) q303 :); (Tropic.Lin.finish q16 q29 false q3 false
                     (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.spot_intro q16 q29 9 q3 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 0)))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Lin.plus _ _ _ _ _ q84 _ q304) 0
                     (@Tropic.checked q16 q29 _ 43 rfl rfl) q97 :) :); have q307 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 9 q3 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 12 q2 43 rfl rfl)
                     (Classical.byContradiction q306) q97 (Tropic.Mag.twoMark q16 q49) :); have q308 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 7 q4 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl)
                     (Classical.byContradiction q112) q116 (Tropic.Mag.twoMark q16 q49) :); have q309 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q81 _ q82) _ (Tropic.Mag.plus _ _ _ _ q307 _ q308) :);
                     have q310 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 5 q5 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) (Classical.byContradiction q131) q135 (Tropic.Mag.twoMark q16 q49) :);
                     have q313 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q29 q49 _ (@Tropic.Mag.ofMul q16 q29 q3 _ (Tropic.spot_intro q16 q29 9 q3 43 rfl rfl) q11 _ (Tropic.spot_intro q16 q29 8 q11 43 rfl rfl) q12 _
                     (Tropic.spot_intro q16 q29 10 q12 43 rfl rfl) rfl (@Tropic.Step.cmp_link q16 q45 q13 q12 q41 (Tropic.Step.cmp_z _ _ _ _ q43)))) _ q63 :); have q314 := (Tropic.Mag.plus _ _ _ _ q313 _
                     (@Tropic.Mag.plus q16 q29 q49 _ q68 _ (@Tropic.Mag.plus q16 q29 q49 _ q70 _ q72)) :); have q315 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q16 q29 q49 _ (@Tropic.Mag.plus q16 q29 q49 _
                     (@Tropic.Mag.ofUnit q16 q29 q49 _ (Tropic.Mag.negUnit _ _ _ q86)) _ (Tropic.Mag.ofUnit _ _ q49 _ q48)) _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q54) _ (Tropic.Mag.ofUnit _ _ q49 _ q59))) _ q314 :);
                     have q363 := (fun (q312 : Tropic.Cmp q16 q45 q6 q28) => have q318 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q312 q150
                     (Tropic.Mag.twoMark q16 q49) :); have q337 := (fun (q317 : Tropic.Cmp q16 q45 q8 q28) => have q319 := (Tropic.Mag.plus _ _ _ _ q318 _ (@Tropic.Mag.plus q16 q29 q49 _ (@Tropic.Mag.weak q16 q29 q49 q45 q8 _
                     (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) q28 _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q317 q159 (Tropic.Mag.twoMark q16 q49)) _ (@Tropic.Mag.times q16 q29 q49 _ (@Tropic.Mag.weak q16 q29 q49 q45 q28 _
                     (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q17 _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) (Classical.byContradiction q166) q169 (Tropic.Mag.twoMark q16 q49)) 2)) :); have q320 := (Tropic.Mag.plus _ _ _ _
                     (@Tropic.Mag.plus q16 q29 q49 _ q308 _ q310) _ q319 :); have q321 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q16 q29 q49 _ (@Tropic.Mag.plus q16 q29 q49 _ q73 _ q81) _
                     (@Tropic.Mag.plus q16 q29 q49 _ q82 _ q307)) _ q320 :); have q322 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) q43 q19 _
                     (Tropic.Mag.plus _ _ _ _ q315 _ q321) (@Tropic.checked q16 q29 _ 43 rfl rfl) :); have q331 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q322 q330) (@Tropic.Mag.forceOut q16 q29 q49 q26 q17 _
                     (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q22 _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q71 q19 _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _ (@Tropic.Mag.plus q16 q29 q49 _ q70 _ q72))
                     (@Tropic.checked q16 q29 _ 43 rfl rfl)) :); have q336 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q331 q335) (@Tropic.Mag.forceOut q16 q29 q49 q27 q17 _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q23 _
                     (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) q182 q19 _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _ (@Tropic.Mag.plus q16 q29 q49 _ q73 _ q81)) (@Tropic.checked q16 q29 _ 43 rfl rfl)) :);
                     (Tropic.Mag.finish _ _ q336 :) :); have q338 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q337 :); have q339 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 25))) q338 2 :); have q343 := (fun (q316 : ¬Tropic.Cmp q16 q45 q8 q25) => have q340 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) q316 :);
                     have q341 := (Tropic.Lin.plus _ _ _ _ _ q339 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) q340 :); (Tropic.Lin.finish q16 q29 false q8 true (Tropic.Pack.spot (Nat.pow 43 3))
                     (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 43 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.times
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))))) (Tropic.Lin.plus _ _ _ _ _ q153 _ q341) 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q159 :) :);
                     have q344 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) (Classical.byContradiction q343) q159 (Tropic.Mag.twoMark q16 q49) :);
                     have q350 := (fun (q347 : Tropic.Good q16 true false q25) => have q348 := (Tropic.Step.sign_zero _ _ q347 (@Iff.mp _ _ (@Tropic.Op.leSub q16 q8 q17) (@And.right _ _ hlog_two)) :); (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q343) q159 q348 :) :); have q354 := (fun (q346 : ¬Tropic.Cmp q16 q45 q25 q17) => have q351 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q346 :);
                     have q352 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) q351 _ q203 :); (Tropic.Lin.finish q16 q29 true q25 false (Tropic.Pack.spot (Nat.pow 43 18))
                     (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                     (Tropic.Pack.spot (Nat.pow 43 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 1))) 2))
                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))) 2) (Tropic.Pack.times
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 0))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))) 2))) (Tropic.Lin.plus _ _ _ _ _ q199 _ q352) 1 q269 q350 :) :); have q355 := (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q343) q159 :); have q356 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) (Classical.byContradiction q354) q355
                     (Tropic.Mag.twoMark q16 q49) :); have q357 := (Tropic.Mag.plus _ _ _ _ q344 _ (Tropic.Mag.plus _ _ _ _ q345 _ q356) :); have q358 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q16 q29 q49 _ q310 _
                     (@Tropic.Mag.weak q16 q29 q49 q45 q6 _ (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) q28 _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q312 q150 (Tropic.Mag.twoMark q16 q49))) _ q357 :);
                     have q359 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q16 q29 q49 _ (@Tropic.Mag.plus q16 q29 q49 _ q73 _ q81) _ (@Tropic.Mag.plus q16 q29 q49 _ q82 _ (Tropic.Mag.plus _ _ _ _ q307 _ q308))) _ q358 :);
                     have q360 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) q43 q19 _ (Tropic.Mag.plus _ _ _ _ q315 _ q359)
                     (@Tropic.checked q16 q29 _ 43 rfl rfl) :); have q361 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q360 q330) (@Tropic.Mag.forceOut q16 q29 q49 q26 q17 _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q22 _
                     (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q71 q19 _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _ (@Tropic.Mag.plus q16 q29 q49 _ q70 _ q72)) (@Tropic.checked q16 q29 _ 43 rfl rfl)) :);
                     have q362 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q361 q335) (@Tropic.Mag.forceOut q16 q29 q49 q27 q17 _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q23 _
                     (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) q182 q19 _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _ (@Tropic.Mag.plus q16 q29 q49 _ q73 _ q81)) (@Tropic.checked q16 q29 _ 43 rfl rfl)) :);
                     (Tropic.Mag.finish _ _ q362 :) :); have q364 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q363 :); have q365 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                     (Nat.pow 43 25)) q364 2 :); have q366 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q141) _ q365 :); have q404 := (fun (q370 : Tropic.Cmp q16 q45 q8 q28) => have q379 := (fun
                     (q372 : Tropic.Cmp q16 q45 q6 q22) => have q373 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q16 q29 q49 _ q308 _ q310) _ (@Tropic.Mag.plus q16 q29 q49 _ (@Tropic.Mag.weak q16 q29 q49 q45 q6 _
                     (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) q22 _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q372 q150 (Tropic.Mag.twoMark q16 q49)) _ (@Tropic.Mag.plus q16 q29 q49 _ (@Tropic.Mag.weak q16 q29 q49 q45 q8 _
                     (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) q28 _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q370 q159 (Tropic.Mag.twoMark q16 q49)) _ q345)) :); have q374 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q16 q29 q49 _
                     (@Tropic.Mag.plus q16 q29 q49 _ q73 _ q81) _ (@Tropic.Mag.plus q16 q29 q49 _ q82 _ q307)) _ q373 :); have q375 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.plus _ _ _ _ q55 _ q60) _
                     (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.plus _ _ _ _ q63 _ q68) _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.times _ _ _ _ q70 2) _ (Tropic.Mag.times _ _ _ _ q72 2)))) _ q374 :);
                     have q376 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) q43 q19 _ q375 (@Tropic.checked q16 q29 _ 43 rfl rfl) :);
                     have q377 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q376 q330) (@Tropic.Mag.forceOut q16 q29 q49 q26 q17 _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q22 _
                     (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q71 q19 _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _ (@Tropic.Mag.plus q16 q29 q49 _ q70 _ q72)) (@Tropic.checked q16 q29 _ 43 rfl rfl)) :);
                     have q378 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q377 q335) (@Tropic.Mag.forceOut q16 q29 q49 q27 q17 _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q23 _
                     (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) q182 q19 _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _ (@Tropic.Mag.plus q16 q29 q49 _ q73 _ q81)) (@Tropic.checked q16 q29 _ 43 rfl rfl)) :);
                     (Tropic.Mag.finish _ _ q378 :) :); have q380 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q379 :); have q384 := (fun (q371 : ¬Tropic.Cmp q16 q45 q6 q24) =>
                     have q381 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) q371 :); have q382 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) q380 (Tropic.Pack.spot
                     (Nat.pow 43 17)) q381 :); (Tropic.Lin.finish q16 q29 false q6 false (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 17)))) (Tropic.Lin.plus _ _ _ _ _ q366 _ q382) 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q150 :) :); have q385 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) (Classical.byContradiction q384) q150 (Tropic.Mag.twoMark q16 q49) :); have q386 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q370 q159 (Tropic.Mag.twoMark q16 q49) :); have q393 := (fun (q391 : Tropic.Good q16 true false q24) =>
                     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q384) q150 (Tropic.Step.sign_zero _ _ q391 q102) :); have q395 := (fun (q387 : ¬Tropic.Cmp q16 q45 q24 q22) => have q388 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                     (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q387 :); have q389 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 7)) q238 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))) q388 :);
                     have q390 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q29 _ q24 _ (@Tropic.Lin.radd q16 q29 q24 _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) q22 _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q4 _
                     (Tropic.spot_intro q16 q29 7 q4 43 rfl rfl) (@Tropic.Op.subRow q16 q4 q22))) _ q389 :); (Tropic.Lin.finish q16 q29 true q24 false (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl)
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 43 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))))) q390 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q393 :) :); have q396 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q384) q150 :);
                     have q397 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) (Classical.byContradiction q395) q396 (Tropic.Mag.twoMark q16 q49) :);
                     have q398 := (Tropic.Mag.plus _ _ _ _ q386 _ (Tropic.Mag.plus _ _ _ _ q345 _ q397) :); have q399 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q310 _ q385) _ q398 :); have q400 := (Tropic.Mag.plus _ _ _ _ q77 _
                     (Tropic.Mag.plus _ _ _ _ q309 _ q399) :); have q401 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) q43 q19 _ q400
                     (@Tropic.checked q16 q29 _ 43 rfl rfl) :); have q402 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q401 q330) (@Tropic.Mag.forceOut q16 q29 q49 q26 q17 _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q22 _
                     (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q71 q19 _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _ (@Tropic.Mag.plus q16 q29 q49 _ q70 _ q72)) (@Tropic.checked q16 q29 _ 43 rfl rfl)) :);
                     have q403 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q402 q335) (@Tropic.Mag.forceOut q16 q29 q49 q27 q17 _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q23 _
                     (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) q182 q19 _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _ (@Tropic.Mag.plus q16 q29 q49 _ q73 _ q81)) (@Tropic.checked q16 q29 _ 43 rfl rfl)) :);
                     (Tropic.Mag.finish _ _ q403 :) :); have q405 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q16 q29 25 q28 43 rfl rfl) q404 :); have q406 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 25))) q405 2 :); have q410 := (fun (q369 : ¬Tropic.Cmp q16 q45 q8 q25) => have q407 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) q369 :);
                     have q408 := (Tropic.Lin.plus _ _ _ _ _ q406 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) q407 :); (Tropic.Lin.finish q16 q29 false q8 true (Tropic.Pack.spot (Nat.pow 43 3))
                     (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 43 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.times
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))))) (Tropic.Lin.plus _ _ _ _ _ q153 _ q408) 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q159 :) :);
                     have q411 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 3 q8 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) (Classical.byContradiction q410) q159 (Tropic.Mag.twoMark q16 q49) :);
                     have q416 := (fun (q413 : Tropic.Good q16 true false q25) => have q414 := (Tropic.Step.sign_zero _ _ q413 (@Iff.mp _ _ (@Tropic.Op.leSub q16 q8 q17) (@And.right _ _ hlog_two)) :); (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q410) q159 q414 :) :); have q420 := (fun (q412 : ¬Tropic.Cmp q16 q45 q25 q17) => have q417 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q412 :);
                     have q418 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) q417 _ q203 :); (Tropic.Lin.finish q16 q29 true q25 false (Tropic.Pack.spot (Nat.pow 43 18))
                     (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                     (Tropic.Pack.spot (Nat.pow 43 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 1))) 2))
                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))) 2) (Tropic.Pack.times
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 0))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))) 2))) (Tropic.Lin.plus _ _ _ _ _ q199 _ q418) 1 q269 q416 :) :); have q421 := (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q410) q159 :); have q422 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 18 q25 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) (Classical.byContradiction q420) q421
                     (Tropic.Mag.twoMark q16 q49) :); have q430 := (fun (q367 : Tropic.Cmp q16 q45 q6 q22) => have q368 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) _ _
                     (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q367 q150 (Tropic.Mag.twoMark q16 q49) :); have q423 := (Tropic.Mag.plus _ _ _ _ q368 _ (Tropic.Mag.plus _ _ _ _ q411 _ q422) :); have q424 := (Tropic.Mag.plus _ _ _ _
                     (@Tropic.Mag.plus q16 q29 q49 _ q308 _ q310) _ q423 :); have q425 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q16 q29 q49 _ (@Tropic.Mag.plus q16 q29 q49 _ q73 _ q81) _
                     (@Tropic.Mag.plus q16 q29 q49 _ q82 _ q307)) _ q424 :); have q426 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.plus _ _ _ _ q55 _ q60) _ (@Tropic.Mag.plus q16 q29 q49 _
                     (Tropic.Mag.plus _ _ _ _ q63 _ q68) _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.times _ _ _ _ q70 2) _ (Tropic.Mag.times _ _ _ _ q72 2)))) _ q425 :); have q427 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) q43 q19 _ q426 (@Tropic.checked q16 q29 _ 43 rfl rfl) :); have q428 := (Tropic.Mag.joinOut _ _ _ _
                     (Tropic.Mag.joinOut _ _ _ _ q427 q330) (@Tropic.Mag.forceOut q16 q29 q49 q26 q17 _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q22 _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q71 q19 _
                     (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _ (@Tropic.Mag.plus q16 q29 q49 _ q70 _ q72)) (@Tropic.checked q16 q29 _ 43 rfl rfl)) :); have q429 := (Tropic.Mag.joinOut _ _ _ _
                     (Tropic.Mag.joinOut _ _ _ _ q428 q335) (@Tropic.Mag.forceOut q16 q29 q49 q27 q17 _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q23 _ (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) q182 q19 _
                     (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _ (@Tropic.Mag.plus q16 q29 q49 _ q73 _ q81)) (@Tropic.checked q16 q29 _ 43 rfl rfl)) :); (Tropic.Mag.finish _ _ q429 :) :);
                     have q431 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q430 :); have q435 := (fun (q311 : ¬Tropic.Cmp q16 q45 q6 q24) =>
                     have q432 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) q311 :); have q433 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) q431 (Tropic.Pack.spot
                     (Nat.pow 43 17)) q432 :); (Tropic.Lin.finish q16 q29 false q6 false (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 25)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 17)))) (Tropic.Lin.plus _ _ _ _ _ q366 _ q433) 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q150 :) :); have q436 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q16 q29 2 q6 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) (Classical.byContradiction q435) q150 (Tropic.Mag.twoMark q16 q49) :); have q443 := (fun
                     (q441 : Tropic.Good q16 true false q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q435) q150 (Tropic.Step.sign_zero _ _ q441 q102) :); have q445 := (fun (q437 : ¬Tropic.Cmp q16 q45 q24 q22) =>
                     have q438 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q437 :); have q439 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 7)) q238 (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 43 14))) q438 :); have q440 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q29 _ q24 _ (@Tropic.Lin.radd q16 q29 q24 _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) q22 _
                     (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q4 _ (Tropic.spot_intro q16 q29 7 q4 43 rfl rfl) (@Tropic.Op.subRow q16 q4 q22))) _ q439 :); (Tropic.Lin.finish q16 q29 true q24 false (Tropic.Pack.spot (Nat.pow 43 17))
                     (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 43 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))))) q440 0 (@Tropic.checked q16 q29 _ 43 rfl rfl) q443 :) :);
                     have q446 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q435) q150 :); have q447 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q29 17 q24 43 rfl rfl) _ _
                     (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) (Classical.byContradiction q445) q446 (Tropic.Mag.twoMark q16 q49) :); have q448 := (Tropic.Mag.plus _ _ _ _ q411 _ (Tropic.Mag.plus _ _ _ _ q422 _ q447) :);
                     have q449 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q310 _ q436) _ q448 :); have q450 := (Tropic.Mag.plus _ _ _ _ q77 _ (Tropic.Mag.plus _ _ _ _ q309 _ q449) :); have q452 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) _ _ (Tropic.spot_intro q16 q29 1 q13 43 rfl rfl) q43 q19 _ q450 q451 :); have q453 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q452 q330)
                     (@Tropic.Mag.forceOut q16 q29 q49 q26 q17 _ (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q22 _ (Tropic.spot_intro q16 q29 14 q22 43 rfl rfl) q71 q19 _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _
                     (@Tropic.Mag.plus q16 q29 q49 _ q70 _ q72)) (@Tropic.checked q16 q29 _ 43 rfl rfl)) :); have q454 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q453 q335) (@Tropic.Mag.forceOut q16 q29 q49 q27 q17 _
                     (Tropic.spot_intro q16 q29 0 q17 43 rfl rfl) q23 _ (Tropic.spot_intro q16 q29 16 q23 43 rfl rfl) q182 q19 _ (@Tropic.Mag.plus q16 q29 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q86) _ (@Tropic.Mag.plus q16 q29 q49 _ q73 _ q81))
                     (@Tropic.checked q16 q29 _ 43 rfl rfl)) :); (Tropic.Mag.finish _ _ q454 :)
                   exact Classical.byContradiction q455)
  apply le_tinyHorizon
  unfold Cloud at c
  (suffices q0 : ∀ (capture : ℝ) (capture_1 : ℕ), Real.exp capture ≤ Nat.cast capture_1 → ∀ (capture_2 : ℕ) (capture_3 : Window) (capture_4 : ℕ), (Nat.cast capture_2 + OfNat.ofNat (nat_lit 1)) * (Nat.cast
     (Nat.card ↥capture_3) * (Nat.cast capture_4 * ((Nat.cast (Nat.card ↥capture_3) + OfNat.ofNat (nat_lit 1)) * Real.log (Nat.cast (nat_lit 2))))) ≤ capture → Nat.cast (Nat.card
     (↥capture_3 → Fin capture_4 → (↥capture_3 → Bool) × Bool)) = Real.exp (Nat.cast (Nat.card ↥capture_3) * (Nat.cast capture_4 * ((Nat.cast (Nat.card ↥capture_3) + OfNat.ofNat (nat_lit 1)) * Real.log (Nat.cast (nat_lit 2))))) → Nat.card
     (↥capture_3 → Fin capture_4 → (↥capture_3 → Bool) × Bool) ^ (capture_2 + OfNat.ofNat (nat_lit 1)) ≤ capture_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q5 := Slack 2
      let q24 : (Hy ℝ) := hnatCast idx + 1
      let q25 : (Hy ℝ) := hnatCast (hcard Keys)
      let q26 : (Hy ℝ) := hnatCast lanes
      let q27 := q25 + 1
      have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q29 := hlog 2
      let q30 := q27 * q29
      let q31 := q26 * q30
      let q32 := q25 * q31
      have q33 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast idx) 1
      have q39 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Keys)
      let q41 := Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload
      let q43 := GermKit.U.standard Type
      have q68 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Samples)
      let q83 := q25 + 1
      let q84 := q83 * q29
      let q85 := q26 * q84
      let q86 := q25 * q85
      have q137 := fun (q1 : ShelfModel.Stage) => have q135 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 q5 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q5) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hexp q5) _ (fun i => Real.exp (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q133 := (fun
        (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 horizonN q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast horizonN) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast horizonN) _ (fun i => Nat.cast (q6 i)) q10 q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q13 :); have q132 := (fun (q15 : Reidx q1) (q16 : ∀ (i : ShelfModel.Sample), Real.exp (q2 (q15.run i)) ≤ Nat.cast (q6 (q15.run i))) => let q17 := (q15.stage :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q17) (@Transfer.tr_std q17 ℝ (Nat.cast 2)) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q53 :); have q130 := (fun (q18 : ShelfModel.Sample → ℕ)
        (q19 : Rep q17 idx q18) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast idx) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast idx) _ (fun i => Nat.cast (q18 i)) (@Transfer.Prog.models_empty q17) q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q36 (@Transfer.tr_std q17 ℝ 1) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q24 _ (fun i => Nat.cast (q18 i) + 1)
        (@Transfer.Prog.models_empty q17) (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q37) :); have q128 := (fun (q20 : ShelfModel.Sample → Window) (q21 : Rep q17 payload q20) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Window)
        (fixed Window) _ payload _ q20 (@Transfer.Prog.models_empty q17) q21 :); have q42 := (@Transfer.Prog.rep_readType q17 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q41 (fun i => ⟨PUnit.unit, q20 i⟩) q40 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ Keys _ (fun i => ↥(q20 i)) (@Transfer.Prog.models_empty q17) q42 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Keys) _ q44 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Keys) _ (fun i => Nat.card ↥(q20 i)) (@Transfer.Prog.models_empty q17) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q25 _ (fun i =>
        Nat.cast (Nat.card ↥(q20 i))) (@Transfer.Prog.models_empty q17) (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q46) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q25 1) _
        (@Transfer.Prog.models_push q17 _ _ q4 _ _ _ _ q47 (@Transfer.tr_std q17 ℝ 1)) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q27 _ (fun i => Nat.cast (Nat.card ↥(q20 i)) + 1)
        (@Transfer.Prog.models_empty q17) q51 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q29 _ (fun i => Real.log (Nat.cast 2)) q52 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q27 q29) _ q55 :); have q126 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q17 (SlackN 690000000) q22) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ q22
        (@Transfer.Prog.models_empty q17) q23 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast lanes) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q26 _ (fun i => Nat.cast
        (q22 i)) (@Transfer.Prog.models_empty q17) q49 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q30 _ (fun i => (Nat.cast (Nat.card ↥(q20 i)) + 1) * Real.log (Nat.cast 2)) q50 q56 :);
        have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q26 q30) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q31 _ (fun i => Nat.cast (q22 i) * ((Nat.cast
        (Nat.card ↥(q20 i)) + 1) * Real.log (Nat.cast 2))) q47 q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q25 q31) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q32 _
        (fun i => Nat.cast (Nat.card ↥(q20 i)) * (Nat.cast (q22 i) * ((Nat.cast (Nat.card ↥(q20 i)) + 1) * Real.log (Nat.cast 2)))) q38 q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q24 q32) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q24 * q32) _ (fun i => (Nat.cast (q18 i) + 1) * (Nat.cast (Nat.card ↥(q20 i)) * (Nat.cast (q22 i) * ((Nat.cast
        (Nat.card ↥(q20 i)) + 1) * Real.log (Nat.cast 2))))) (@Transfer.Prog.models_empty q17) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q2 (q15.run i)) q63 (Rep.reidx q3 q15) :);
        have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q64 :); have q125 := (fun (q66 : Reidx q17) (q67 : ∀ (i : ShelfModel.Sample), (Nat.cast (q18 (q66.run i)) + 1) * (Nat.cast (Nat.card ↥(q20 (q66.run i))) * (Nat.cast
        (q22 (q66.run i)) * ((Nat.cast (Nat.card ↥(q20 (q66.run i))) + 1) * Real.log (Nat.cast 2)))) ≤ q2 (q15.run (q66.run i))) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q20
        (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q21 q66) :); have q70 := (@Transfer.Prog.rep_readType q66.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q41 (fun i => ⟨PUnit.unit, q20 (q66.run i)⟩) q69 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ Keys _ (fun i => ↥(q20 (q66.run i))) (@Transfer.Prog.models_empty q66.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ (HFin lanes) _
        (fun i => Fin (q22 (q66.run i))) (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q66.stage)
        (@Rep.reidx q17 _ _ _ q22 q23 q66))) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ (Packet Keys) _ (fun i => ↥(q20 (q66.run i)) → Bool) (@Transfer.Prog.models_empty q66.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q43 _ _ _ _ q71 (@Transfer.tr_std _ Type Bool))) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ Bit _ (fun i => Bool) q73
        (@Transfer.tr_std q66.stage Type Bool) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ (ProdObj (Packet Keys) Bit) _ (fun i => (↥(q20
        (q66.run i)) → Bool) × Bool) q72 q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ (Lane Keys lanes) _ (fun i => Fin (q22
        (q66.run i)) → (↥(q20 (q66.run i)) → Bool) × Bool) q71 q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ Samples _ (fun i => ↥(q20
        (q66.run i)) → Fin (q22 (q66.run i)) → (↥(q20 (q66.run i)) → Bool) × Bool) (@Transfer.Prog.models_empty q66.stage) q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Samples) _ q80 :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Samples) _ (fun i => Nat.card (↥(q20 (q66.run i)) → Fin (q22 (q66.run i)) → (↥(q20 (q66.run i)) → Bool) × Bool))
        (@Transfer.Prog.models_empty q66.stage) q81 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q25 _ (fun i => Nat.cast (Nat.card ↥(q20 (q66.run i)))) (@Transfer.Prog.models_empty q66.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q4 q39 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 Keys) _ q71))) :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q26 _ (fun i => Nat.cast (q22 (q66.run i))) (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q4 (@hnatCast._proof_1 ℝ Real.instNatCast lanes) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx q17 _ _ _ q22 q23 q66))) :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q25 1) _
        (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q87 (@Transfer.tr_std _ ℝ _)) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q83 _ (fun i => Nat.cast (Nat.card ↥(q20 (q66.run i))) + 1)
        (@Transfer.Prog.models_empty q66.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q29 _ (fun i => Real.log (Nat.cast 2)) q90 (@Transfer.Prog.rep_read _ _ _ _ _ q4 (hlog._proof_1 2) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q66.stage) (@Transfer.tr_std _ ℝ _))) :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q83 q29) _ q91 :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q84 _ (fun i => (Nat.cast (Nat.card ↥(q20 (q66.run i))) + 1) * Real.log (Nat.cast 2)) q88 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q26 q84) _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q85 _ (fun i => Nat.cast (q22 (q66.run i)) * ((Nat.cast (Nat.card ↥(q20 (q66.run i))) + 1) * Real.log
        (Nat.cast 2))) q87 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q25 q85) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q86 _ (fun i => Nat.cast (Nat.card ↥(q20
        (q66.run i))) * (Nat.cast (q22 (q66.run i)) * ((Nat.cast (Nat.card ↥(q20 (q66.run i))) + 1) * Real.log (Nat.cast 2)))) (@Transfer.Prog.models_empty q66.stage) q96 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _
        (hexp._proof_1 q86) _ q97 :); have q99 := (Transfer.tr_eq _ _ (hnatCast (hcard Samples)) (hexp q86) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q68 _ q82) q98 :); have q124 := (fun (q100 : Reidx q66.stage)
        (q101 : ∀ (i : ShelfModel.Sample), Nat.cast (Nat.card (↥(q20 (q66.run (q100.run i))) → Fin (q22 (q66.run (q100.run i))) → (↥(q20 (q66.run (q100.run i))) → Bool) × Bool)) = Real.exp (Nat.cast (Nat.card ↥(q20 (q66.run
        (q100.run i)))) * (Nat.cast (q22 (q66.run (q100.run i))) * ((Nat.cast (Nat.card ↥(q20 (q66.run (q100.run i)))) + 1) * Real.log (Nat.cast 2))))) => have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ Keys _ (fun i =>
        ↥(q20 (q66.run (q100.run i)))) (@Transfer.Prog.models_empty q100.stage) (@Transfer.Prog.rep_readType _ _ _ q41 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q100.stage) (@Rep.reidx _ _ _ _ _
        (Rep.reidx q21 q66) q100))) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q22 (q66.run (q100.run i))) (@Transfer.Prog.models_empty q100.stage) (Rep.reidx (Rep.reidx q23 q66) q100) :);
        have q104 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ (HFin lanes) _ (fun i => Fin (q22 (q66.run (q100.run i))))
        (@Transfer.Prog.models_empty q100.stage) q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ (Packet Keys) _ (fun i => ↥(q20 (q66.run (q100.run i))) → Bool) (@Transfer.Prog.models_empty q100.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q43 _ _ _ _ q102 (@Transfer.tr_std _ Type Bool))) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ Bit _ (fun i => Bool) q106
        (@Transfer.tr_std q100.stage Type Bool) :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ (ProdObj (Packet Keys) Bit) _ (fun i =>
        (↥(q20 (q66.run (q100.run i))) → Bool) × Bool) q105 q108 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q43 _ (Lane Keys lanes) _
        (fun i => Fin (q22 (q66.run (q100.run i))) → (↥(q20 (q66.run (q100.run i))) → Bool) × Bool) q102 q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :); have q113 := (Transfer.Prog.models_push _
        (fun ρ => Type) q43 _ Samples _ (fun i => ↥(q20 (q66.run (q100.run i))) → Fin (q22 (q66.run (q100.run i))) → (↥(q20 (q66.run (q100.run i))) → Bool) × Bool) (@Transfer.Prog.models_empty q100.stage) q112 :);
        have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Samples) _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Samples) _ (fun i => Nat.card (↥(q20 (q66.run (q100.run i))) → Fin (q22
        (q66.run (q100.run i))) → (↥(q20 (q66.run (q100.run i))) → Bool) × Bool)) (@Transfer.Prog.models_empty q100.stage) q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ (fun i => q18 (q66.run
        (q100.run i))) q115 (Rep.reidx (Rep.reidx q19 q66) q100) :); have q117 := (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q66) q100 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q6 (q15.run
        (q66.run (q100.run i)))) q116 q117 :); have q119 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 ^ (ρ.1.2 + 1) ≤ ρ.2) _ _ q118 :); have q122 := (fun (q120 : ShelfModel.Sample) => q0 _ _ (q16 (q66.run (q100.run q120))) _ _ _ (q67
        (q100.run q120)) (q101 q120) :); (Transfer.doneBase q100.stage _ (Transfer.finish _ _ q119 q122) :) :); (Transfer.dischargeProof _ _ _ h _ q99 q124 :) :); (Transfer.dischargeProof _ _ _ d _ q65 q125 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℕ) q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Window) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q17 Type ℕ) q130 :) :); (Transfer.dischargeProof _ _ _ c _ q14 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q133 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q135 :)
      exact Transfer.doneClose _ _ q137); clear h c d; intro capture capture c capture capture capture d h)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, h, ← Real.exp_nat_mul]
  push_cast
  exact (Real.exp_le_exp.mpr d).trans c

instance : Testable Samples := testable_of_tiny inferInstance samples_tiny

def compress (g : Gate) : GroupOnly := Transfer.Prog.read ((_ : PUnit.{1}) × Window) (fun ρ => Perm (delta% ρ.2)) (fun ρ => Window.render (delta% ρ.2) g) (Transfer.Prog.push PUnit.{1} (fun ρ => Window)
  (fixed Window) Transfer.Prog.empty payload) GroupOnly (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Window)
                                              (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 i))
                                              (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q5
                                              (@Transfer.tr_std q1 Type Bool) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                              (Packet Keys) _ (fun i => ↥(q2 i) → Bool) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet Keys) _ (fun i =>
                                              ↥(q2 i) → Bool) q8 q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Window) (fun ρ => Perm ρ.2) (fun ρ =>
                                              Window.render ρ.2 g) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) GroupOnly (fun i => ⟨PUnit.unit, q2 i⟩) q4 q10 :);
                                              (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q12 :)
                                            exact Transfer.doneClose _ _ q14))

lemma on_payload (g : Gate) : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Window) (fun ρ => Gate.On g (SetLike.coe (delta% ρ.2))) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload)) := by
  have h := covers g.bits
  (suffices q0 : ∀ (capture : Window), (@LE.le Window _ (Gate.bits g) capture) → Gate.On g (SetLike.coe capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q10 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Gate.bits g ⊆ q2 (q4.run i)) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate.On g
        (SetLike.coe ρ.2)) _ _ q7 :); have q9 := (Transfer.finish _ _ q8 (fun (q6 : ShelfModel.Sample) => q0 _ (q5 q6)) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.dischargeProof _ _ _ h _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q12 :)
      exact Transfer.doneClose _ _ q14); clear h; intro capture h)
  exact (g.on_iff).mpr h

def move : fixed Gate ⟶ᵢ HPerm Slots :=
  Transfer.Prog.read ((_ : PUnit.{1}) × Window) (fun ρ => Gate → ↥(delta% ρ.2) × ((↥(delta% ρ.2) → Bool) ≃ (↥(delta% ρ.2) → Bool)) ≃ ↥(delta% ρ.2) × ((↥(delta% ρ.2) → Bool) ≃ (↥(delta% ρ.2) → Bool))) (fun ρ g => Equiv.prodCongr
    (Equiv.refl ↥(delta% ρ.2)) (Equiv.mulLeft (Window.render (delta% ρ.2) g))) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (Arr (fixed Gate) (HPerm Slots)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q5 := GermKit.U.standard Type
       have q21 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Gate) :); have q19 := (fun
         (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _
         (fun ρ => Type) q5 _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Packet Keys) _ (fun i => ↥(q2 i) → Bool)
         (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ q5 _ _ _ _ q7 (@Transfer.tr_std q1 Type Bool))) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _
         (Packet Keys) _ (fun i => ↥(q2 i) → Bool) q8 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ q5 _ _ _ _ q7 (@Transfer.tr_std q1 Type Bool))) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ GroupOnly _ (fun i => (↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool)) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Slots _ (fun i => ↥(q2 i) × ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool))) (@Transfer.Prog.models_empty q1) q12 :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Slots _ (fun i => ↥(q2 i) × ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool))) q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q14 :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (HPerm Slots) _ (fun i => ↥(q2 i) × ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool)) ≃ ↥(q2 i) × ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool))) q6 q15 :);
         have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q18 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Window) (fun ρ =>
         Gate → ↥ρ.2 × ((↥ρ.2 → Bool) ≃ (↥ρ.2 → Bool)) ≃ ↥ρ.2 × ((↥ρ.2 → Bool) ≃ (↥ρ.2 → Bool))) (fun ρ g => Equiv.prodCongr (Equiv.refl ↥ρ.2) (Equiv.mulLeft (Window.render ρ.2 g))) (Transfer.Prog.push PUnit.{1} (fun ρ => Window)
         (fixed Window) Transfer.Prog.empty payload) (Arr (fixed Gate) (HPerm Slots)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q17 :); (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q19 :)
       exact Transfer.doneClose _ _ q21))

abbrev model : Pod where
  p := {
    I := Keys
    size := by (set_option backward.isDefEq.respectTransparency false in
                let q2 : (Hy ℝ) := hnatCast (hcard Keys)
                have q3 := @Nat.le_of_ble_eq_true (Nat.succ 0) 502900000 rfl
                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                let q6 := Q 0
                let q7 := Tropic.Step.one q5
                have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 502900000) q7) (@Iff.refl _) (Q_gap q3)
                have q9 := Tropic.Step.cmp_link q5 (Scale.v precision) (Q 502900000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                let q10 := Tropic.Op.sub q5 q2 q6
                let q11 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4
                  (fun h => Q 502900000) fun h => q10)) }
                have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl)
                let q13 := Tropic.Mag.join q5 (Scale.v precision) q6
                have q14 := Tropic.Mag.rightMark q5 q13 (Scale.v precision) q6 (Tropic.Mag.rootMark q5 q13)
                have q15 := Tropic.spot_intro q5 q11 2 (Tropic.Step.cost q5 q6) 9 rfl rfl
                have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q12) _ (Tropic.Mag.marked _ _ _ _ _ q15 q14)
                have q19 := fun (q17 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q17)
                let q20 := Tropic.Step.two q5
                have q21 := Tropic.Mag.weak q5 q11 q13 q20 q6 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) (Tropic.Step.cost q5 q6) (Tropic.Pack.spot (Nat.pow 9 2)) q15 (Tropic.Step.cost_lb q5 q6) q19
                  (Tropic.Mag.twoMark q5 q13)
                have q24 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 q6) (@And.left _ _ sizes)
                have q25 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 5 q10 9 rfl rfl) q24
                have q37 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                have q39 := Tropic.spot_intro q5 q11 4 (Q 502900000) 9 rfl rfl
                have q40 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q13)
                have q41 := Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q40
                have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) _ _ q39 q8 q9 _ q41 (@Tropic.checked q5 q11 _ 9 rfl rfl)
                have q44 := fun (q1 : ¬Scale.Mod precision q2) => have q31 := (fun (q28 : Tropic.Good q5 true true q2) => have q29 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard Keys)) q28 :); (Tropic.Step.cmp_z q5
                  (Scale.v precision) q2 q7 q1 q29 :) :); have q33 := (fun (q22 : ¬Tropic.Cmp q5 q20 q2 q6) => have q23 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) q22 :);
                  have q26 := (Tropic.Lin.plus q5 q11 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _
                  (@Tropic.Lin.ofZero q5 q11 _ q2 _ (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 5 q10 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl)
                  (@Tropic.Op.subRow q5 q2 q6))) _ q26 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 9 5))))) q27 0 (@Tropic.checked q5 q11 _ 9 rfl rfl) q31 :) :); have q34 := (Tropic.Step.cmp_z q5 (Scale.v precision) q2 q7 q1 :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) (Classical.byContradiction q33) q34 (Tropic.Mag.twoMark q5 q13) :); have q36 := (Tropic.Mag.plus _ _ _ _ q16 _
                  (Tropic.Mag.plus _ _ _ _ q21 _ q35) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) q1 q9 _ q36 q37 :);
                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q42) :)
                exact Classical.byContradiction q44)
    menu := fullMenu
    bound := menu_bound
  }
  hall := {
    I := Slots
    idx := HIdx.classical _
    bound := slots_bound
    move := move
    move_one := by (suffices q0 : ∀ (capture : Window), Eq (α := ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool)) ≃ ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool))) ((fun (g : Gate) => (Equiv.prodCongr (Equiv.refl ↥capture)
                      (Equiv.mulLeft (Window.render capture g)) : ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool)) ≃ ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool)))) (OfNat.ofNat (nat_lit 1))) (Equiv.refl
                      (↥capture × ((↥capture → Bool) ≃ (↥capture → Bool)))) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q4 := fixed Gate
                       let q5 := HPerm Slots
                       let q6 := GermKit.U.standard Type
                       let q9 := Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload
                       have q41 := fun (q21 : ShelfModel.Stage) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q4 _ (fun i => Gate) (@Transfer.Prog.models_empty q21) (@Transfer.tr_std q21 Type Gate) :); have q39 := (fun
                         (q22 : ShelfModel.Sample → Window) (q23 : Rep q21 payload q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q22 (@Transfer.Prog.models_empty q21) q23 :);
                         have q26 := (@Transfer.Prog.rep_readType q21 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q9 (fun i => ⟨PUnit.unit, q22 i⟩) q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Keys _ (fun i =>
                         ↥(q22 i)) (@Transfer.Prog.models_empty q21) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Packet Keys) _ (fun i => ↥(q22 i) → Bool) (@Transfer.Prog.models_empty q21)
                         (@Transfer.Prog.rep_readType q21 _ _ _ _ (@Transfer.Prog.models_push q21 _ _ q6 _ _ _ _ q27 (@Transfer.tr_std q21 Type Bool))) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Packet Keys) _
                         (fun i => ↥(q22 i) → Bool) q28 (@Transfer.Prog.rep_readType q21 _ _ _ _ (@Transfer.Prog.models_push q21 _ _ q6 _ _ _ _ q27 (@Transfer.tr_std q21 Type Bool))) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         ρ.1.2 ≃ ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ GroupOnly _ (fun i => (↥(q22 i) → Bool) ≃ (↥(q22 i) → Bool)) q27 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         ρ.1.2 × ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Slots _ (fun i => ↥(q22 i) × ((↥(q22 i) → Bool) ≃ (↥(q22 i) → Bool))) (@Transfer.Prog.models_empty q21) q32 :);
                         have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Slots _ (fun i => ↥(q22 i) × ((↥(q22 i) → Bool) ≃ (↥(q22 i) → Bool))) q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         ρ.1.2 ≃ ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q5 _ (fun i =>
                         ↥(q22 i) × ((↥(q22 i) → Bool) ≃ (↥(q22 i) → Bool)) ≃ ↥(q22 i) × ((↥(q22 i) → Bool) ≃ (↥(q22 i) → Bool))) q25 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :);
                         have q38 := (@Transfer.Prog.fits q21 ((_ : PUnit.{1}) × Window) (fun ρ => Gate → ↥ρ.2 × ((↥ρ.2 → Bool) ≃ (↥ρ.2 → Bool)) ≃ ↥ρ.2 × ((↥ρ.2 → Bool) ≃ (↥ρ.2 → Bool))) (fun ρ g => Equiv.prodCongr (Equiv.refl ↥ρ.2)
                         (Equiv.mulLeft (Window.render ρ.2 g))) q9 (Arr q4 q5) (fun i => ⟨PUnit.unit, q22 i⟩) q24 q37 :); (Transfer.doneBase q21 _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type Window) q39 :)
                       have q52 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q4 _ (fun i => Gate) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Gate) :); have q50 := (fun
                         (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                         have q10 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q9 (fun i => ⟨PUnit.unit, q2 i⟩) q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Keys _ (fun i => ↥(q2 i))
                         (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Packet Keys) _ (fun i => ↥(q2 i) → Bool) (@Transfer.Prog.models_empty q1)
                         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ q6 _ _ _ _ q11 (@Transfer.tr_std q1 Type Bool))) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Packet Keys) _ (fun i =>
                         ↥(q2 i) → Bool) q12 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ q6 _ _ _ _ q11 (@Transfer.tr_std q1 Type Bool))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         ρ.1.2 ≃ ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ GroupOnly _ (fun i => (↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool)) q11 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Slots _ (fun i => ↥(q2 i) × ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool))) (@Transfer.Prog.models_empty q1) q16 :);
                         have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Slots _ (fun i => ↥(q2 i) × ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool))) q17 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         ρ.1.2 ≃ ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q5 _ (fun i => ↥(q2 i) × ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool)) ≃ ↥(q2 i) × ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool))) q7 q19 :);
                         have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q8 :); have q43 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q4 q5)
                         (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q4) q5) move (fun i =>
                         ⟨⟨PUnit.unit, Gate⟩, ↥(q2 i) × ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool)) ≃ ↥(q2 i) × ((↥(q2 i) → Bool) ≃ (↥(q2 i) → Bool))⟩) (fun i g => Equiv.prodCongr (Equiv.refl ↥(q2 i)) (Equiv.mulLeft (Window.render
                         (q2 i) g))) q20 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ (std 1) _ (fun i => 1) q43 (@Transfer.tr_std q1 Gate 1) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
                         (@ieval._proof_1 q4 q5 move (std 1)) _ q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 Slots) _ q17 :); have q47 := (Transfer.tr_eq _ _ (ieval move (std 1)) _ _ _ q45 q46 :);
                         have q49 := (Transfer.finish _ _ q47 (fun (q48 : ShelfModel.Sample) => q0 (q2 q48)) :); (Transfer.doneBase q1 _ q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q50 :)
                       exact Transfer.doneClose _ _ q52); intro capture); simp [Window.render_one]; rfl
    move_mul := by
      intro g h
      have hg := on_payload g
      have hh := on_payload h
      (suffices q0 : ∀ (capture : Window), Gate.On g (SetLike.coe capture) → Gate.On h (SetLike.coe capture) → Eq (α := ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool)) ≃ ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool))) ((fun
         (g : Gate) => (Equiv.prodCongr (Equiv.refl ↥capture) (Equiv.mulLeft (Window.render capture g)) : ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool)) ≃ ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool)))) (g * h)) (Equiv.trans
         (β := ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool))) ((fun (g : Gate) => (Equiv.prodCongr (Equiv.refl ↥capture) (Equiv.mulLeft
         (Window.render capture g)) : ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool)) ≃ ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool)))) h) ((fun (g : Gate) => (Equiv.prodCongr (Equiv.refl ↥capture) (Equiv.mulLeft
         (Window.render capture g)) : ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool)) ≃ ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool)))) g)) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q8 := fixed Gate
          let q9 := HPerm Slots
          let q11 := GermKit.U.standard Type
          let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload
          have q46 := fun (q26 : ShelfModel.Stage) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q8 _ (fun i => Gate) (@Transfer.Prog.models_empty q26) (@Transfer.tr_std q26 Type Gate) :); have q44 := (fun
            (q27 : ShelfModel.Sample → Window) (q28 : Rep q26 payload q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q27 (@Transfer.Prog.models_empty q26) q28 :);
            have q31 := (@Transfer.Prog.rep_readType q26 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q14 (fun i => ⟨PUnit.unit, q27 i⟩) q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Keys _ (fun i => ↥(q27 i))
            (@Transfer.Prog.models_empty q26) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Packet Keys) _ (fun i => ↥(q27 i) → Bool) (@Transfer.Prog.models_empty q26) (@Transfer.Prog.rep_readType q26 _ _ _ _
            (@Transfer.Prog.models_push q26 _ _ q11 _ _ _ _ q32 (@Transfer.tr_std q26 Type Bool))) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Packet Keys) _ (fun i => ↥(q27 i) → Bool) q33
            (@Transfer.Prog.rep_readType q26 _ _ _ _ (@Transfer.Prog.models_push q26 _ _ q11 _ _ _ _ q32 (@Transfer.tr_std q26 Type Bool))) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q34 :);
            have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ GroupOnly _ (fun i => (↥(q27 i) → Bool) ≃ (↥(q27 i) → Bool)) q32 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :);
            have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Slots _ (fun i => ↥(q27 i) × ((↥(q27 i) → Bool) ≃ (↥(q27 i) → Bool))) (@Transfer.Prog.models_empty q26) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q11 _ Slots _ (fun i => ↥(q27 i) × ((↥(q27 i) → Bool) ≃ (↥(q27 i) → Bool))) q38 q37 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q11 _ q9 _ (fun i => ↥(q27 i) × ((↥(q27 i) → Bool) ≃ (↥(q27 i) → Bool)) ≃ ↥(q27 i) × ((↥(q27 i) → Bool) ≃ (↥(q27 i) → Bool))) q30 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :);
            have q43 := (@Transfer.Prog.fits q26 ((_ : PUnit.{1}) × Window) (fun ρ => Gate → ↥ρ.2 × ((↥ρ.2 → Bool) ≃ (↥ρ.2 → Bool)) ≃ ↥ρ.2 × ((↥ρ.2 → Bool) ≃ (↥ρ.2 → Bool))) (fun ρ g => Equiv.prodCongr (Equiv.refl ↥ρ.2) (Equiv.mulLeft
            (Window.render ρ.2 g))) q14 (Arr q8 q9) (fun i => ⟨PUnit.unit, q27 i⟩) q29 q42 :); (Transfer.doneBase q26 _ q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Window) q44 :)
          let q51 := ieval move (std h)
          have q52 := @hetrans._proof_1 Slots Slots Slots q51 (ieval move (std g))
          let q55 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q11 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type) q11 Transfer.Prog.empty Slots) Slots) Slots
          have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q65 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Gate.On g (SetLike.coe (q2
            (q4.run i)))) => have q63 := (fun (q6 : Reidx q4.stage) (q7 : ∀ (i : ShelfModel.Sample), Gate.On h (SetLike.coe (q2 (q4.run (q6.run i))))) => let q10 := (q6.stage :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q11 _ q8 _ (fun i => Gate) (@Transfer.Prog.models_empty q10) (@Transfer.tr_std q10 Type Gate) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q4.run (q6.run i)))
            (@Transfer.Prog.models_empty q10) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q15 := (@Transfer.Prog.rep_readType q10 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q14 (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run i))⟩) q13 :);
            have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Keys _ (fun i => ↥(q2 (q4.run (q6.run i)))) (@Transfer.Prog.models_empty q10) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Packet Keys) _
            (fun i => ↥(q2 (q4.run (q6.run i))) → Bool) (@Transfer.Prog.models_empty q10) (@Transfer.Prog.rep_readType q10 _ _ _ _ (@Transfer.Prog.models_push q10 _ _ q11 _ _ _ _ q16 (@Transfer.tr_std q10 Type Bool))) :);
            have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Packet Keys) _ (fun i => ↥(q2 (q4.run (q6.run i))) → Bool) q17 (@Transfer.Prog.rep_readType q10 _ _ _ _ (@Transfer.Prog.models_push q10 _ _ q11 _ _ _ _ q16
            (@Transfer.tr_std q10 Type Bool))) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ GroupOnly _ (fun i => (↥(q2 (q4.run
            (q6.run i))) → Bool) ≃ (↥(q2 (q4.run (q6.run i))) → Bool)) q16 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Slots _ (fun i =>
            ↥(q2 (q4.run (q6.run i))) × ((↥(q2 (q4.run (q6.run i))) → Bool) ≃ (↥(q2 (q4.run (q6.run i))) → Bool))) (@Transfer.Prog.models_empty q10) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Slots _ (fun i =>
            ↥(q2 (q4.run (q6.run i))) × ((↥(q2 (q4.run (q6.run i))) → Bool) ≃ (↥(q2 (q4.run (q6.run i))) → Bool))) q22 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q23 :);
            have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q9 _ (fun i => ↥(q2 (q4.run (q6.run i))) × ((↥(q2 (q4.run (q6.run i))) → Bool) ≃ (↥(q2 (q4.run (q6.run i))) → Bool)) ≃ ↥(q2 (q4.run (q6.run i))) × ((↥(q2 (q4.run
            (q6.run i))) → Bool) ≃ (↥(q2 (q4.run (q6.run i))) → Bool))) q12 q24 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q13 :); have q48 := (@Transfer.Prog.models_push q10
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q8 q9) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q11 Transfer.Prog.empty q8) q9) move
            (fun i => ⟨⟨PUnit.unit, Gate⟩, ↥(q2 (q4.run (q6.run i))) × ((↥(q2 (q4.run (q6.run i))) → Bool) ≃ (↥(q2 (q4.run (q6.run i))) → Bool)) ≃ ↥(q2 (q4.run (q6.run i))) × ((↥(q2 (q4.run (q6.run i))) → Bool) ≃ (↥(q2 (q4.run
            (q6.run i))) → Bool))⟩) (fun i g => Equiv.prodCongr (Equiv.refl ↥(q2 (q4.run (q6.run i)))) (Equiv.mulLeft (Window.render (q2 (q4.run (q6.run i))) g))) q25 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _
            (std (g * h)) _ (fun i => g * h) q48 (@Transfer.tr_std q10 Gate (g * h)) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q9 move (std (g * h))) _ q49 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 q8 q9 move (std h)) _ (@Transfer.Prog.models_push q10 _ _ q8 _ _ _ _ q48 (@Transfer.tr_std q10 _ h)) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Slots _ (fun i => ↥(q2 (q4.run
            (q6.run i))) × ((↥(q2 (q4.run (q6.run i))) → Bool) ≃ (↥(q2 (q4.run (q6.run i))) → Bool))) q23 q21 :); have q56 := (@Transfer.Prog.models_push q10 ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2)
            (HEquiv Slots Slots) q55 q51 (fun i => ⟨⟨⟨PUnit.unit, ↥(q2 (q4.run (q6.run i))) × ((↥(q2 (q4.run (q6.run i))) → Bool) ≃ (↥(q2 (q4.run (q6.run i))) → Bool))⟩, ↥(q2 (q4.run (q6.run i))) × ((↥(q2 (q4.run
            (q6.run i))) → Bool) ≃ (↥(q2 (q4.run (q6.run i))) → Bool))⟩, ↥(q2 (q4.run (q6.run i))) × ((↥(q2 (q4.run (q6.run i))) → Bool) ≃ (↥(q2 (q4.run (q6.run i))) → Bool))⟩) (fun i => Equiv.prodCongr (Equiv.refl ↥(q2 (q4.run
            (q6.run i)))) (Equiv.mulLeft (Window.render (q2 (q4.run (q6.run i))) h))) q54 q53 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q9 move (std g)) _ (@Transfer.Prog.models_push q10 _ _ q8 _ _ _ _ q48
            (@Transfer.tr_std q10 _ g)) :); have q58 := (@Transfer.Prog.models_push q10 ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv Slots Slots) (Transfer.Prog.push
            ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv Slots Slots) q55 q51) (ieval move (std g)) (fun i => ⟨⟨⟨⟨PUnit.unit, ↥(q2 (q4.run (q6.run i))) × ((↥(q2 (q4.run (q6.run i))) → Bool) ≃ (↥(q2
            (q4.run (q6.run i))) → Bool))⟩, ↥(q2 (q4.run (q6.run i))) × ((↥(q2 (q4.run (q6.run i))) → Bool) ≃ (↥(q2 (q4.run (q6.run i))) → Bool))⟩, ↥(q2 (q4.run (q6.run i))) × ((↥(q2 (q4.run (q6.run i))) → Bool) ≃ (↥(q2 (q4.run
            (q6.run i))) → Bool))⟩, Equiv.prodCongr (Equiv.refl ↥(q2 (q4.run (q6.run i)))) (Equiv.mulLeft (Window.render (q2 (q4.run (q6.run i))) h))⟩) (fun i => Equiv.prodCongr (Equiv.refl ↥(q2 (q4.run (q6.run i)))) (Equiv.mulLeft
            (Window.render (q2 (q4.run (q6.run i))) g))) q56 q57 :); have q59 := (Transfer.tr_eq _ _ (ieval move (std (g * h))) (ieval move (std g) * q51) _ _ q50 (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q58) :); have q61 := (fun
            (q60 : ShelfModel.Sample) => q0 _ (q5 (q6.run q60)) (q7 q60) :); (Transfer.doneBase q10 _ (Transfer.finish _ _ q59 q61) :) :); (Transfer.dischargeProof _ _ _ hh _ (@Transfer.Prog.tr_readProp _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q63 :) :); (Transfer.dischargeProof _ _ _ hg _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q67 :)
          exact Transfer.doneClose _ _ q69); clear hg hh; intro capture hg hh)
      ext
      · rfl
      · simp [Window.render_mul _ hg hh, mul_assoc]
  }

abbrev Path := Lane Keys lanes

instance : Testable Path := XTR.Player.laneTest (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : (Hy ℝ) := hnatCast (hcard Keys)
                                                     have q3 := @Nat.le_of_ble_eq_true (Nat.succ 0) 503000000 rfl
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Q 0
                                                     let q7 := Tropic.Step.one q5
                                                     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 503000000) q7) (@Iff.refl _) (Q_gap q3)
                                                     have q9 := Tropic.Step.cmp_link q5 (Scale.v accuracy) (Q 503000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                     let q10 := Tropic.Op.sub q5 q2 q6
                                                     let q11 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3
                                                       (fun h => q6) (Tropic.fork q5 4 (fun h => Q 503000000) fun h => q10)) }
                                                     have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl)
                                                     let q13 := Tropic.Mag.join q5 (Scale.v accuracy) q6
                                                     have q14 := Tropic.Mag.rightMark q5 q13 (Scale.v accuracy) q6 (Tropic.Mag.rootMark q5 q13)
                                                     have q15 := Tropic.spot_intro q5 q11 2 (Tropic.Step.cost q5 q6) 9 rfl rfl
                                                     have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q12) _ (Tropic.Mag.marked _ _ _ _ _ q15 q14)
                                                     have q19 := fun (q17 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                       (Tropic.Step.of_zero q5 q6 true q17)
                                                     let q20 := Tropic.Step.two q5
                                                     have q21 := Tropic.Mag.weak q5 q11 q13 q20 q6 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) (Tropic.Step.cost q5 q6) (Tropic.Pack.spot (Nat.pow 9 2)) q15
                                                       (Tropic.Step.cost_lb q5 q6) q19 (Tropic.Mag.twoMark q5 q13)
                                                     have q24 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 q6) (@And.left _ _ sizes)
                                                     have q25 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 5 q10 9 rfl rfl) q24
                                                     have q36 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                     have q38 := Tropic.spot_intro q5 q11 4 (Q 503000000) 9 rfl rfl
                                                     have q39 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q13)
                                                     have q40 := Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q39
                                                     have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) _ _ q38 q8 q9 _ q40 (@Tropic.checked q5 q11 _ 9 rfl rfl)
                                                     have q43 := fun (q1 : ¬Scale.Mod accuracy q2) => have q31 := (fun (q28 : Tropic.Good q5 true true q2) => have q29 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard Keys)) q28 :);
                                                       (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q7 q1 q29 :) :); have q33 := (fun (q22 : ¬Tropic.Cmp q5 q20 q2 q6) => have q23 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                       (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) q22 :); have q26 := (Tropic.Lin.plus q5 q11 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q23 (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 9 5))) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q2 _ (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 5 q10 9 rfl rfl) q6 _
                                                       (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q26 :); (Tropic.Lin.finish q5 q11 true q2 true
                                                       (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot
                                                       (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 9 5))))) q27 0 (@Tropic.checked q5 q11 _ 9 rfl rfl) q31 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q7 q1) (Tropic.Mag.twoMark q5 q13) :);
                                                       have q35 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q21 _ q34) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) q1 q9 _ q35 q36 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q41) :)
                                                     exact Classical.byContradiction q43))

def vector (a : Vec) : Temp Keys := Transfer.Prog.read ((_ : PUnit.{1}) × Window) (fun ρ => ↥(delta% ρ.2) → ℝ) (fun ρ => Window.readout (delta% ρ.2) a) (Transfer.Prog.push PUnit.{1} (fun ρ => Window)
  (fixed Window) Transfer.Prog.empty payload) (Temp Keys) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         have q11 := fun (q1 : ShelfModel.Stage) => have q9 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Window)
                                           (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 i))
                                           (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q5
                                           (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q8 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2 → ℝ)
                                           (fun ρ => Window.readout ρ.2 a) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (Temp Keys) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q7 :);
                                           (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q9 :)
                                         exact Transfer.doneClose _ _ q11))

lemma vector_zero : vector 0 = tempZero Keys := by (suffices q0 : ∀ (capture : Window), Window.readout capture 0 = fun x => 0 from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       have q14 := fun (q4 : ShelfModel.Stage) => have q12 := (fun (q5 : ShelfModel.Sample → Window) (q6 : Rep q4 payload q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Window)
                                                         (fixed Window) _ payload _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q5 i))
                                                         (@Transfer.Prog.models_empty q4) (@Transfer.Prog.rep_readType q4 _ _ _ _ q7) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
                                                         (fun i => ℝ) q8 (@Transfer.tr_std q4 Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q11 := (@Transfer.Prog.fits q4
                                                         ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2 → ℝ) (fun ρ => Window.readout ρ.2 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (Temp Keys)
                                                         (fun i => ⟨PUnit.unit, q5 i⟩) q7 q10 :); (Transfer.doneBase q4 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Window) q12 :)
                                                       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Window)
                                                         (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q15 :);
                                                         have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1)
                                                         (@Transfer.Prog.rep_readType q1 _ _ _ _ q15) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (tempZero._proof_1 Keys) _ q17 :); have q19 := (Transfer.tr_eq _ _ (vector 0)
                                                         (tempZero Keys) _ _ q16 q18 :); have q21 := (Transfer.finish _ _ q19 (fun (q20 : ShelfModel.Sample) => q0 (q2 q20)) :); (Transfer.doneBase q1 _ q21 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q22 :)
                                                       exact Transfer.doneClose _ _ q24); intro capture); rfl

lemma vector_sigma (a b) :
    sigma (vector a) (vector b) = std (Real.sqrt (varianceBits (a-b))) := by
  have h := covers (a-b).support
  (suffices q0 : ∀ (capture : Window), (a - b).support ⊆ capture → √(Real.log 2 * ∑' (i : ↥capture), (Window.readout capture a i - Window.readout capture b i) ^ 2) = √(varianceBits (a - b)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q17 := fun (q7 : ShelfModel.Stage) => have q15 := (fun (q8 : ShelfModel.Sample → Window) (q9 : Rep q7 payload q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q8
        (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q8 i)) (@Transfer.Prog.models_empty q7) (@Transfer.Prog.rep_readType q7 _ _ _ _ q10) :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q11 (@Transfer.tr_std q7 Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :);
        have q14 := (@Transfer.Prog.fits q7 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2 → ℝ) (fun ρ => Window.readout ρ.2 a) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (Temp Keys) (fun i =>
        ⟨PUnit.unit, q8 i⟩) q10 q13 :); (Transfer.doneBase q7 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Window) q15 :)
      have q31 := fun (q21 : ShelfModel.Stage) => have q29 := (fun (q22 : ShelfModel.Sample → Window) (q23 : Rep q21 payload q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q22
        (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q22 i)) (@Transfer.Prog.models_empty q21)
        (@Transfer.Prog.rep_readType q21 _ _ _ _ q24) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q25 (@Transfer.tr_std q21 Type ℝ) :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (@Transfer.Prog.fits q21 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2 → ℝ) (fun ρ => Window.readout ρ.2 b) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Window) (fixed Window) Transfer.Prog.empty payload) (Temp Keys) (fun i => ⟨PUnit.unit, q22 i⟩) q24 q27 :); (Transfer.doneBase q21 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type Window) q29 :)
      have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q39 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), (a - b).support ⊆ q2 (q4.run i)) =>
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ _ q2 q3 q4))) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q17) _ q18 :); have q20 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        ρ.2 → ℝ) (Temp Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) (vector a) (fun i => ⟨PUnit.unit, ↥(q2 (q4.run i))⟩) (fun i => Window.readout (q2 (q4.run i)) a) q6 q19 :);
        have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q18 :); have q33 := (@Transfer.Prog.models_push q4.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) (Temp Keys) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (Temp Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) (vector a)) (vector b) (fun i => ⟨⟨PUnit.unit, ↥(q2
        (q4.run i))⟩, Window.readout (q2 (q4.run i)) a⟩) (fun i => Window.readout (q2 (q4.run i)) b) q20 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@sigma._proof_2 Keys (vector a) (vector b)) _ q33 :);
        have q35 := (@Transfer.tr_std q4.stage ℝ (√(varianceBits (a - b))) :); have q36 := (Transfer.tr_eq _ _ (sigma (vector a) (vector b)) _ _ _ q34 q35 :); have q38 := (Transfer.finish _ _ q36 (fun (q37 : ShelfModel.Sample) => q0 _
        (q5 q37)) :); (Transfer.doneBase q4.stage _ q38 :) :); (Transfer.dischargeProof _ _ _ h _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3)) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q41 :)
      exact Transfer.doneClose _ _ q43); clear h; intro capture h)
  rw [Window.var_eq _ _ _ h]

set_option maxHeartbeats 4000000 in
lemma vector_mod (a : Vec) (i) : precision.Mod (vector a i) := by
  suffices h : |vector a i| ≤ std (∑ j ∈ a.support, |a j|) by (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 := ieval (vector a) i
                                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                               let q6 := Q 502900000
                                                               have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                                 (Tropic.Step.of_zero q5 q6 true q3)
                                                               let q9 := Tropic.Step.one q5
                                                               have q10 := Tropic.Step.cmp_link q5 (Scale.v precision) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
                                                               let q12 := std (∑ j ∈ a.support, |DFunLike.coe a j|)
                                                               let q13 := Tropic.Op.sub q5 |q2| q12
                                                               let q14 := Tropic.Op.sub q5 |q2| (Tropic.Op.neg q5 q2)
                                                               let q15 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => q12) fun h =>
                                                                                                  q13)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.neg q5 q2) fun h => Tropic.Step.zero q5) (Tropic.fork q5 6 (fun h =>
                                                                 Tropic.Op.sub q5 |q2| q2) (Tropic.fork q5 7 (fun h => |q2|) fun h => q14))) }
                                                               have q16 := Tropic.spot_intro q5 q15 4 (Tropic.Op.neg q5 q2) 23 rfl rfl
                                                               have q17 := Tropic.spot_intro q5 q15 5 (Tropic.Step.zero q5) 23 rfl rfl
                                                               have q18 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 1 q2 23 rfl rfl) _ _ q17 (Tropic.Op.negRow q5 q2)
                                                               have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 6 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 1 q2 23 rfl rfl) _ _
                                                                 (@Tropic.spot_intro q5 q15 7 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ q2))
                                                               have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q14 _ (@Tropic.spot_intro q5 q15 8 q14 23 rfl rfl) _ _ q16 _ _
                                                                 (@Tropic.spot_intro q5 q15 7 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzTimes q5 q15 _ (@Tropic.Lin.radd q5 q15 q13 _
                                                                 (@Tropic.spot_intro q5 q15 3 q13 23 rfl rfl) q12 _ (@Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 7 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ q12)) 2)
                                                               have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19) _ q20
                                                               have q22 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                                               have q23 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q17 (Tropic.Step.of_zero _ _ false q22)
                                                               have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q21) (Tropic.Pack.spot (Nat.pow 23 5)) q23
                                                               have q25 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q5 q15 8 q14 23 rfl rfl) (@Tropic.Op.maxY q5 q2 _)
                                                               have q29 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q5 q15 6 _ 23 rfl rfl) (@Tropic.Op.maxX q5 q2 _)
                                                               let q33 := Tropic.Step.two q5
                                                               have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 8 q14 23 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q5 q15 7 _ 23 rfl rfl)
                                                                 (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q13 _ (@Tropic.spot_intro q5 q15 3 q13 23 rfl rfl) q12 _
                                                                 (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 7 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ q12)))
                                                               have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ q18) _ q34
                                                               have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))
                                                                 (Tropic.Lin.ofGood _ _ false q2 true _ _ q17 rfl)
                                                               have q41 := @Iff.mp _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 (|q2|) q12) h
                                                               have q42 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q15 3 q13 23 rfl rfl) q41
                                                               have q43 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q42 2
                                                               have q44 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q5 q15 6 _ 23 rfl rfl) (@Tropic.Op.maxX q5 q2 _)
                                                               have q46 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q17 (Tropic.Step.of_zero _ _ false q22)
                                                               have q47 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q14 _ q21) (Tropic.Pack.spot (Nat.pow 23 5)) q46
                                                               have q78 := And.left (trop_std (∑ j ∈ a.support, |DFunLike.coe a j|))
                                                               have q81 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
                                                               have q83 := fun (q1 : ¬Scale.Mod precision q2) => have q49 := (Tropic.Step.cmp_z q5 (Scale.v precision) q2 q9 q1 :); have q59 := (fun (q37 : Tropic.Cmp q5 q33 q2 q14) =>
                                                                 have q51 := (fun (q48 : Tropic.Good q5 true true q14) => have q50 := (Tropic.Step.sign_zero _ q14 (@Tropic.Op.maxY q5 q2 _) q48 :);
                                                                 (Tropic.Step.cmp_link _ _ _ _ q37 q49 q50 :) :); have q53 := (fun (q38 : ¬Tropic.Promo q5 true q14 q12) => have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                 (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) q38 :); have q40 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q39 2 :);
                                                                 have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) q44 _ (Tropic.Lin.plus _ _ _ _ _ q40 _ q43) :); (Tropic.Lin.finish q5 q15 true q14 true
                                                                 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q5 q15 8 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 2)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) 2))) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.plus
                                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2))))
                                                                 (Tropic.Lin.plus _ _ _ _ _ q47 _ q45) 0 (@Tropic.checked q5 q15 _ 23 rfl rfl) q51 :) :); have q54 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53) :);
                                                                 have q55 := (Tropic.Step.cmp_link _ q33 _ _ q54 (Tropic.Step.cmp_link _ _ _ _ q37 q49) :); have q56 := (Tropic.Mag.weak _ _ _ q33 _ _
                                                                 (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q9 23 rfl rfl) (@And.left _ _ (@trop_std _)) q55 (Tropic.Mag.twoMark q5 (Scale.v precision)) :);
                                                                 have q57 := (Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q33 q2 _ (Tropic.spot_intro q5 q15 1 q2 23 rfl rfl) q14 _
                                                                 (Tropic.spot_intro q5 q15 8 q14 23 rfl rfl) q37 q49 (Tropic.Mag.twoMark q5 (Scale.v precision))) _ (@Tropic.Mag.weak q5 q15 _ q33 q14 _
                                                                 (Tropic.spot_intro q5 q15 8 q14 23 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) q54 (Tropic.Step.cmp_link _ _ _ _ q37 q49) (Tropic.Mag.twoMark q5
                                                                 (Scale.v precision)))) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 23 rfl rfl) q1 q10 _ q57
                                                                 (@Tropic.checked q5 q15 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                 (Tropic.spot_intro q5 q15 8 q14 23 rfl rfl) q59 :); have q65 := (fun (q61 : Tropic.Cmp q5 q33 q2 q12) => have q62 := (Tropic.Mag.weak _ _ _ q33 _ _
                                                                 (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q9 23 rfl rfl) (@And.left _ _ (@trop_std _)) (Tropic.Step.cmp_link _ _ _ _ q61 q49)
                                                                 (Tropic.Mag.twoMark q5 (Scale.v precision)) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q2 23 rfl rfl) _ _
                                                                 (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) q61 q49 (Tropic.Mag.twoMark q5 (Scale.v precision)) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                 (Tropic.spot_intro q5 q15 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 23 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q62 _ q63)
                                                                 (@Tropic.checked q5 q15 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                 (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) q65 :); have q71 := (fun (q32 : ¬Tropic.Cmp q5 q33 q2 q13) => have q67 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                 (Tropic.spot_intro q5 q15 3 q13 23 rfl rfl) q32 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q66 (Tropic.Pack.spot (Nat.pow 23 3)) q67 :);
                                                                 have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q60 _ q68 :); (Tropic.Lin.finish q5 q15 false q2 true (Tropic.Pack.spot
                                                                 (Nat.pow 23 1)) (Tropic.spot_intro q5 q15 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q69) 0 (@Tropic.checked q5 q15 _ 23 rfl rfl) q49 :) :); have q73 := (fun
                                                                 (q31 : Tropic.Good q5 true false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q49 (Tropic.Step.sign_zero _ _ q31 q41) :); have q75 := (fun
                                                                 (q11 : ¬Tropic.Promo q5 true q13 q12) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) q11 :);
                                                                 have q27 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q26 2 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                 (Nat.pow 23 8)) q25 _ q27 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) q29 _ q28 :); (Tropic.Lin.finish q5 q15 true q13 false (Tropic.Pack.spot
                                                                 (Nat.pow 23 3)) (@Tropic.spot_intro q5 _ 3 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 23 7))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 23 7)))) 2))) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 23 8)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q30) 1
                                                                 (@Tropic.checked q5 q15 _ 23 rfl rfl) q73 :) :); have q76 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75) :); have q77 := (Tropic.Step.cmp_link _ _ _ _
                                                                 (Classical.byContradiction q71) q49 :); have q79 := (Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) _ _
                                                                 (Tropic.spot_intro q5 q15 0 q9 23 rfl rfl) q78 (Tropic.Step.cmp_link _ q33 _ _ q76 q77) (Tropic.Mag.twoMark q5 (Scale.v precision)) :);
                                                                 have q80 := (Tropic.Mag.plus _ _ _ _ q79 _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q33 q2 _ (Tropic.spot_intro q5 q15 1 q2 23 rfl rfl) q13 _
                                                                 (Tropic.spot_intro q5 q15 3 q13 23 rfl rfl) (Classical.byContradiction q71) q49 (Tropic.Mag.twoMark q5 (Scale.v precision))) _ (@Tropic.Mag.weak q5 q15 _ q33 q13 _
                                                                 (Tropic.spot_intro q5 q15 3 q13 23 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) q76 q77 (Tropic.Mag.twoMark q5 (Scale.v precision)))) :);
                                                                 have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 23 rfl rfl) q1 q10 _ q80 q81 :);
                                                                 (Tropic.Mag.finish _ _ q82 :)
                                                               exact Classical.byContradiction q83)
  (suffices q0 : ∀ (capture : Window), ∀ (x4 : ↥capture), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Window.readout capture a x4)) (∑ j ∈ a.support, |DFunLike.coe a j|) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := fixed ℝ
      let q8 := ieval (vector a) i
      have q9 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q8
      have q17 := fun (q10 : ShelfModel.Stage) => have q15 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q10 q8 q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q8 _ q11 (@Transfer.Prog.models_empty q10) q12 :);
        have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q7 _ q13 (@Transfer.tr_std q10 Type ℝ) :); (Transfer.doneBase q10 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℝ) q15 :)
      have q30 := fun (q20 : ShelfModel.Stage) => have q28 := (fun (q21 : ShelfModel.Sample → Window) (q22 : Rep q20 payload q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q21
        (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q21 i)) (@Transfer.Prog.models_empty q20)
        (@Transfer.Prog.rep_readType q20 _ _ _ _ q23) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => ℝ) q24 (@Transfer.tr_std q20 Type ℝ) :); have q26 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (@Transfer.Prog.fits q20 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2 → ℝ) (fun ρ => Window.readout ρ.2 a) (Transfer.Prog.push PUnit.{1} (fun ρ => Window)
        (fixed Window) Transfer.Prog.empty payload) (Temp Keys) (fun i => ⟨PUnit.unit, q21 i⟩) q23 q26 :); (Transfer.doneBase q20 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type Window) q28 :)
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q44 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → ↥(q2 (q4.run i))) (q6 : Rep q4.stage i q5) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ _ q2 q3 q4))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => ℝ) q18
        (@Transfer.tr_std q4.stage Type ℝ) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q31 :); have q33 := (@Transfer.Prog.models_push q4.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Keys q7) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) q7) (vector a) (fun i => ⟨⟨PUnit.unit, ↥(q2 (q4.run i))⟩, ℝ⟩)
        (fun i => Window.readout (q2 (q4.run i)) a) q19 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Keys _ i _ q5 q33 q6 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Keys q7
        (vector a) i) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q8 _ (fun i => Window.readout (q2 (q4.run i)) a (q5 i)) (@Transfer.Prog.models_empty q4.stage) q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q17) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (|q8|) _ (fun i => |Window.readout (q2 (q4.run i)) a (q5 i)|) (@Transfer.Prog.models_empty q4.stage)
        (Transfer.rep_rewrite _ _ _ q9 _ _ q37) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (std (∑ j ∈ a.support, |DFunLike.coe a j|)) _ (fun i => ∑ j ∈ a.support, |DFunLike.coe a j|) q38 (@Transfer.tr_std _ ℝ _) :);
        have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q42 := (fun (q41 : ShelfModel.Sample) => q0 (q2 (q4.run q41)) (q5 q41) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q40 q42) :) :);
        (Transfer.discharge _ _ Keys _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q44 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q46 :)
      exact Transfer.doneClose _ _ q48); clear i; intro capture i)
  by_cases hi : ↑i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => |a j|) (by intros; positivity) hi
  · simp [Window.readout,Finsupp.notMem_support_iff.mp hi]; positivity

def subset (neg : Bool) (A : Window) : HFinset Keys :=
  Transfer.Prog.read ((_ : PUnit.{1}) × Window) (fun ρ => Finset ↥(delta% ρ.2)) (fun ρ => Window.keysIn (delta% ρ.2) neg A) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (HFinset Keys) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :);
         have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q5 :); have q7 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Window) (fun ρ => Finset ↥ρ.2) (fun ρ => Window.keysIn ρ.2 neg A)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (HFinset Keys) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q6 :); (Transfer.doneBase q1 _ q7 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q8 :)
       exact Transfer.doneClose _ _ q10))

lemma subset_opp (A : Window) : subset true A = oppSet (subset false A) := by
  (suffices q0 : ∀ (capture : Window), ∀ (x3 : Finite ↥capture), @Eq (Finset ↥capture) (Window.keysIn capture true A) (@Set.Finite.toFinset ↥capture ((SetLike.coe (Window.keysIn capture false A))ᶜ) (oppSet._proof_1
     ⟨⟨⟨PUnit.unit, ↥capture⟩, Window.keysIn capture false A⟩, x3⟩)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q19 := fun (q10 : ShelfModel.Stage) => have q17 := (fun (q11 : ShelfModel.Sample → Window) (q12 : Rep q10 payload q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q11
        (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q11 i)) (@Transfer.Prog.models_empty q10)
        (@Transfer.Prog.rep_readType q10 _ _ _ _ q13) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q14 :); have q16 := (@Transfer.Prog.fits q10 ((_ : PUnit.{1}) × Window) (fun ρ => Finset ↥ρ.2) (fun ρ =>
        Window.keysIn ρ.2 true A) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (HFinset Keys) (fun i => ⟨PUnit.unit, q11 i⟩) q13 q15 :); (Transfer.doneBase q10 _ q16 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type Window) q17 :)
      have q22 := @oppSet._proof_2 _ instHFiniteKeys (subset false A)
      have q32 := fun (q23 : ShelfModel.Stage) => have q30 := (fun (q24 : ShelfModel.Sample → Window) (q25 : Rep q23 payload q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q24
        (@Transfer.Prog.models_empty q23) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q24 i)) (@Transfer.Prog.models_empty q23)
        (@Transfer.Prog.rep_readType q23 _ _ _ _ q26) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q27 :); have q29 := (@Transfer.Prog.fits q23 ((_ : PUnit.{1}) × Window) (fun ρ => Finset ↥ρ.2) (fun ρ =>
        Window.keysIn ρ.2 false A) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (HFinset Keys) (fun i => ⟨PUnit.unit, q24 i⟩) q26 q28 :); (Transfer.doneBase q23 _ q29 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type Window) q30 :)
      have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i =>
        ⟨PUnit.unit, q2 i⟩) q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Finite ρ.2) _ _ q6 :); have q40 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Finite ↥(q2 (q8.run i))) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q8.run i))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q20 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q20 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q20) :);
        have q35 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) (subset false A)
        (fun i => ⟨PUnit.unit, ↥(q2 (q8.run i))⟩) (fun i => Window.keysIn (q2 (q8.run i)) false A) q34 q33 :); have q36 := (@Transfer.Prog.models_assumeProof q8.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) (subset false A)) instHFiniteKeys (fun i =>
        ⟨⟨PUnit.unit, ↥(q2 (q8.run i))⟩, Window.keysIn (q2 (q8.run i)) false A⟩) q9 q35 :); have q37 := (Transfer.tr_eq _ _ (subset true A) (oppSet (subset false A)) _ _ q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q36) :);
        have q39 := (Transfer.finish _ _ q37 (fun (q38 : ShelfModel.Sample) => q0 _ (q9 q38)) :); (Transfer.doneBase q8.stage _ q39 :) :); (Transfer.dischargeProof _ _ _ (id instHFiniteKeys) _ (Transfer.tr_fact
        (IsHFinite Keys) _ q7) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q42 :)
      exact Transfer.doneClose _ _ q44); intro capture capture); ext; simp [Window.keys]

open Window (totalVec keys)

lemma vector_total (neg) (A : Window) : vector (totalVec neg A) =
    indicator (subset false A) (if neg then -1 else 1) := by
  cases neg <;> simp <;> (first
                          | (suffices q0 : ∀ (capture : Window), @Eq (↥capture → ℝ) (Window.readout capture (totalVec false A)) (fun (i : ↥capture) => @ite ℝ (i ∈ Window.keysIn capture false A) (@Finset.decidableMem ↥capture (fun a b => Classical.propDecidable (a = b)) i (Window.keysIn capture false A)) 1 0) from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q14 := fun (q4 : ShelfModel.Stage) => have q12 := (fun (q5 : ShelfModel.Sample → Window) (q6 : Rep q4 payload q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Window)
                                  (fixed Window) _ payload _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q5 i))
                                  (@Transfer.Prog.models_empty q4) (@Transfer.Prog.rep_readType q4 _ _ _ _ q7) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q8
                                  (@Transfer.tr_std q4 Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q11 := (@Transfer.Prog.fits q4 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2 → ℝ) (fun ρ =>
                                  Window.readout ρ.2 (totalVec false A)) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (Temp Keys) (fun i => ⟨PUnit.unit, q5 i⟩) q7 q10 :);
                                  (Transfer.doneBase q4 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Window) q12 :)
                                have q27 := fun (q18 : ShelfModel.Stage) => have q25 := (fun (q19 : ShelfModel.Sample → Window) (q20 : Rep q18 payload q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Window)
                                  (fixed Window) _ payload _ q19 (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q19 i))
                                  (@Transfer.Prog.models_empty q18) (@Transfer.Prog.rep_readType q18 _ _ _ _ q21) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q22 :); have q24 := (@Transfer.Prog.fits q18
                                  ((_ : PUnit.{1}) × Window) (fun ρ => Finset ↥ρ.2) (fun ρ => Window.keysIn ρ.2 false A) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (HFinset Keys) (fun i =>
                                  ⟨PUnit.unit, q19 i⟩) q21 q23 :); (Transfer.doneBase q18 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Window) q25 :)
                                have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Window)
                                  (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                  Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q15) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (Transfer.doneClose _ _ q27) _ q15 :); have q29 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                  (GermKit.U.standard Type) Transfer.Prog.empty Keys) (subset false A) (fun i => ⟨PUnit.unit, ↥(q2 i)⟩) (fun i => Window.keysIn (q2 i) false A) q17 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                  ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q29 (@Transfer.tr_std q1 ℝ 1) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@indicator._proof_1 Keys (subset false A) 1) _ q30 :); have q32 := (Transfer.tr_eq _ _
                                  (vector (totalVec false A)) (indicator (subset false A)) _ _ q16 q31 :); have q34 := (Transfer.finish _ _ q32 (fun (q33 : ShelfModel.Sample) => q0 (q2 q33)) :); (Transfer.doneBase q1 _ q34 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q35 :)
                                exact Transfer.doneClose _ _ q37); intro capture)
                          | (suffices q0 : ∀ (capture : Window), @Eq (↥capture → ℝ) (Window.readout capture (totalVec true A)) (fun (i : ↥capture) => @ite ℝ (i ∈ Window.keysIn capture false A) (@Finset.decidableMem ↥capture (fun a b => Classical.propDecidable (a = b)) i (Window.keysIn capture false A)) (-1) 0) from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q14 := fun (q4 : ShelfModel.Stage) => have q12 := (fun (q5 : ShelfModel.Sample → Window) (q6 : Rep q4 payload q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Window)
                                  (fixed Window) _ payload _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q5 i))
                                  (@Transfer.Prog.models_empty q4) (@Transfer.Prog.rep_readType q4 _ _ _ _ q7) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q8
                                  (@Transfer.tr_std q4 Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q11 := (@Transfer.Prog.fits q4 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2 → ℝ) (fun ρ =>
                                  Window.readout ρ.2 (totalVec true A)) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (Temp Keys) (fun i => ⟨PUnit.unit, q5 i⟩) q7 q10 :);
                                  (Transfer.doneBase q4 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Window) q12 :)
                                have q27 := fun (q18 : ShelfModel.Stage) => have q25 := (fun (q19 : ShelfModel.Sample → Window) (q20 : Rep q18 payload q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Window)
                                  (fixed Window) _ payload _ q19 (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q19 i))
                                  (@Transfer.Prog.models_empty q18) (@Transfer.Prog.rep_readType q18 _ _ _ _ q21) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q22 :); have q24 := (@Transfer.Prog.fits q18
                                  ((_ : PUnit.{1}) × Window) (fun ρ => Finset ↥ρ.2) (fun ρ => Window.keysIn ρ.2 false A) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (HFinset Keys) (fun i =>
                                  ⟨PUnit.unit, q19 i⟩) q21 q23 :); (Transfer.doneBase q18 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Window) q25 :)
                                have q39 := fun (q1 : ShelfModel.Stage) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :);
                                  have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg 1) _ q30 :); have q37 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) =>
                                  have q15 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (Transfer.doneClose _ _ q14) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1)
                                  (@Transfer.Prog.rep_readType q1 _ _ _ _ q15) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q15 :); have q29 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type)
                                  (fun ρ => Finset ρ.2) (HFinset Keys) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) (subset false A) (fun i => ⟨PUnit.unit, ↥(q2 i)⟩) (fun i =>
                                  Window.keysIn (q2 i) false A) q17 q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-1) _ (fun i => -1) q29 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (@indicator._proof_1 Keys (subset false A) (-1)) _ q32 :); have q34 := (Transfer.tr_eq _ _ (vector (totalVec true A)) (indicator (subset false A) (-1)) _ _ q16 q33 :); have q36 := (Transfer.finish _ _ q34
                                  (fun (q35 : ShelfModel.Sample) => q0 (q2 q35)) :); (Transfer.doneBase q1 _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q37 :)
                                exact Transfer.doneClose _ _ q39); intro capture)) <;> ext <;>
    simp [Window.readout,totalVec, ones_apply, keys]
  split <;> simp

lemma split_compress {A B : Window} {neg : Bool} {g : Gate}
    (h : ∀ x y, Agree (keys neg A) x y ↔ Agree (keys neg B) (g x) (g y)) :
    ∃ (b : HPerm Keys) (q : GroupOnly),
      compress g = q * sew b ∧ spin b (vector (totalVec neg A)) = vector (totalVec neg B) ∧
      Preserves q (subset neg B) := by
  have hg := on_payload g
  unfold Preserves
  (suffices q0 : ∀ (capture : Window), (Gate.On g (SetLike.coe capture)) → @Exists (↥capture ≃ ↥capture) (fun (b : ↥capture ≃ ↥capture) => @Exists ((↥capture → Bool) ≃ (↥capture → Bool)) (fun (q : (↥capture → Bool) ≃ (↥capture → Bool)) =>
     @And (@Eq ((↥capture → Bool) ≃ (↥capture → Bool)) (Window.render capture g) (Equiv.trans (Equiv.arrowCongr b (Equiv.refl Bool)) q)) ((fun i => Window.readout capture (totalVec neg A) (DFunLike.coe
     (Equiv.symm b) i)) = Window.readout capture (totalVec neg B) ∧ ∀ (x y : ↥capture → Bool), (∀ u ∈ Window.keysIn capture neg B, DFunLike.coe q x u = DFunLike.coe q y u) ↔ ∀ u ∈ Window.keysIn capture neg B, x u = y u))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Window
      let q7 := GermKit.U.standard Type
      let q16 := Transfer.Prog.push PUnit.{1} (fun ρ => Window) q4 Transfer.Prog.empty payload
      let q21 := Packet Keys
      have q43 := fun (q29 : ShelfModel.Stage) => have q41 := (fun (q30 : ShelfModel.Sample → Window) (q31 : Rep q29 payload q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Window) q4 _ payload _ q30
        (@Transfer.Prog.models_empty q29) q31 :); have q33 := (@Transfer.Prog.rep_readType q29 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q16 (fun i => ⟨PUnit.unit, q30 i⟩) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q7 _ Keys _ (fun i => ↥(q30 i)) (@Transfer.Prog.models_empty q29) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Bit _ (fun i => Bool) q34 (@Transfer.tr_std q29 Type Bool) :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q21 _ (fun i => ↥(q30 i) → Bool) (@Transfer.Prog.models_empty q29) q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q21 _ (fun i => ↥(q30 i) → Bool) q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q38 :); have q40 := (@Transfer.Prog.fits q29
        ((_ : PUnit.{1}) × Window) (fun ρ => Perm ρ.2) (fun ρ => Window.render ρ.2 g) q16 GroupOnly (fun i => ⟨PUnit.unit, q30 i⟩) q32 q39 :); (Transfer.doneBase q29 _ q40 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type Window) q41 :)
      let q53 := HEquiv q21 q21
      have q70 := fun (q59 : ShelfModel.Stage) => have q68 := (fun (q60 : ShelfModel.Sample → Window) (q61 : Rep q59 payload q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Window) q4 _ payload _ q60
        (@Transfer.Prog.models_empty q59) q61 :); have q63 := (@Transfer.Prog.rep_readType q59 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q16 (fun i => ⟨PUnit.unit, q60 i⟩) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q7 _ Keys _ (fun i => ↥(q60 i)) (@Transfer.Prog.models_empty q59) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q64 (@Transfer.tr_std q59 Type ℝ) :);
        have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q67 := (@Transfer.Prog.fits q59 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2 → ℝ) (fun ρ => Window.readout ρ.2 (totalVec neg A)) q16 (Temp Keys)
        (fun i => ⟨PUnit.unit, q60 i⟩) q62 q66 :); (Transfer.doneBase q59 _ q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 Type Window) q68 :)
      let q72 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty Keys
      have q86 := fun (q75 : ShelfModel.Stage) => have q84 := (fun (q76 : ShelfModel.Sample → Window) (q77 : Rep q75 payload q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Window) q4 _ payload _ q76
        (@Transfer.Prog.models_empty q75) q77 :); have q79 := (@Transfer.Prog.rep_readType q75 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q16 (fun i => ⟨PUnit.unit, q76 i⟩) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q7 _ Keys _ (fun i => ↥(q76 i)) (@Transfer.Prog.models_empty q75) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q80 (@Transfer.tr_std q75 Type ℝ) :);
        have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q81 :); have q83 := (@Transfer.Prog.fits q75 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2 → ℝ) (fun ρ => Window.readout ρ.2 (totalVec neg B)) q16 (Temp Keys)
        (fun i => ⟨PUnit.unit, q76 i⟩) q78 q82 :); (Transfer.doneBase q75 _ q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 Type Window) q84 :)
      have q119 := fun (q109 : ShelfModel.Stage) => have q117 := (fun (q110 : ShelfModel.Sample → Window) (q111 : Rep q109 payload q110) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Window) q4 _ payload _ q110
        (@Transfer.Prog.models_empty q109) q111 :); have q113 := (@Transfer.Prog.rep_readType q109 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q16 (fun i => ⟨PUnit.unit, q110 i⟩) q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q7 _ Keys _ (fun i => ↥(q110 i)) (@Transfer.Prog.models_empty q109) q113 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q114 :); have q116 := (@Transfer.Prog.fits q109 ((_ : PUnit.{1}) × Window)
        (fun ρ => Finset ↥ρ.2) (fun ρ => Window.keysIn ρ.2 neg B) q16 (HFinset Keys) (fun i => ⟨PUnit.unit, q110 i⟩) q112 q115 :); (Transfer.doneBase q109 _ q116 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q109 Type Window) q117 :)
      let q131 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 q72 Bit
      have q178 := fun (q1 : ShelfModel.Stage) => have q176 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q174 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Gate.On g (SetLike.coe (q2 (q5.run i)))) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Keys _ (fun i => ↥(q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Keys _ (fun i => ↥(q2 (q5.run i))) q8 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q170 := (fun
        (q11 : Obj.El (HPerm Keys)) (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → ↥(q2 (q5.run (q12.run i))) ≃ ↥(q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ =>
        Window) q4 _ payload _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q17 := (@Transfer.Prog.rep_readType q12.stage ((_ : PUnit.{1}) × Window) (fun ρ =>
        ↥ρ.2) q16 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run i))⟩) q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Keys _ (fun i => ↥(q2 (q5.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Bit _ (fun i => Bool) q18 (@Transfer.tr_std q12.stage Type Bool) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q21 _ (fun i => ↥(q2 (q5.run (q12.run i))) → Bool) (@Transfer.Prog.models_empty q12.stage) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q21 _
        (fun i => ↥(q2 (q5.run (q12.run i))) → Bool) q22 q20 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q23 :); have q58 := (@spin._proof_1 Keys q11 (vector (totalVec neg A)) :); have q168 := (fun
        (q25 : Obj.El GroupOnly) (q26 : Reidx q12.stage) (q27 : (i : ShelfModel.Sample) → (↥(q2 (q5.run (q12.run (q26.run i)))) → Bool) ≃ (↥(q2 (q5.run (q12.run (q26.run i)))) → Bool)) (q28 : Rep q26.stage q25 q27) =>
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Window) q4 _ payload _ (fun i => q2 (q5.run (q12.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q26) :);
        have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Keys _ (fun i => ↥(q2 (q5.run (q12.run (q26.run i)))))
        (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_readType _ _ _ q16 _ q44) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Bit _ (fun i => Bool) q46 (@Transfer.tr_std q26.stage Type Bool) :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q21 _ (fun i => ↥(q2 (q5.run (q12.run (q26.run i)))) → Bool)
        (@Transfer.Prog.models_empty q26.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q21 _ (fun i => ↥(q2 (q5.run (q12.run (q26.run i)))) → Bool) q49 q48 :); have q51 := (Transfer.Prog.models_push _
        (fun ρ => Type) q7 _ q21 _ (fun i => ↥(q2 (q5.run (q12.run (q26.run i)))) → Bool) q50 q48 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@sew._proof_1 Keys q11) _ (@Transfer.Prog.models_push _ _ _ _ _ q11 _ _ q46
        (@Rep.reidx _ _ _ q11 q13 q14 q26)) :); have q54 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q53 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => Type) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q21) q21) q21) (sew q11) (fun i => ⟨⟨⟨PUnit.unit, ↥(q2 (q5.run (q12.run
        (q26.run i)))) → Bool⟩, ↥(q2 (q5.run (q12.run (q26.run i)))) → Bool⟩, ↥(q2 (q5.run (q12.run (q26.run i)))) → Bool⟩) (fun i => Equiv.arrowCongr (q13 (q26.run i)) (Equiv.refl Bool)) q51 q52 :); have q55 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q53 _ q25 _ q27 q54 q28 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 q21 q21 q21 (sew q11) q25) _ q55 :); have q57 := (Transfer.tr_eq _ _ (compress g)
        (q25 * sew q11) _ _ q45 q56 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q44 :); have q73 := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (Temp Keys) q72
        (vector (totalVec neg A)) (fun i => ⟨PUnit.unit, ↥(q2 (q5.run (q12.run (q26.run i))))⟩) (fun i => Window.readout (q2 (q5.run (q12.run (q26.run i)))) (totalVec neg A)) q46 q71 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 ≃ ρ.1.2) (HPerm Keys) _ q11 _ (fun i => q13 (q26.run i)) q73 (@Rep.reidx _ _ _ q11 q13 q14 q26) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q44 :); have q88 := (Transfer.tr_eq _ _ (spin q11
        (vector (totalVec neg A))) (vector (totalVec neg B)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q74) q87 :); have q165 := (fun (q89 : Obj.El q21) (q90 : Reidx q26.stage) (q91 : (i : ShelfModel.Sample) → ↥(q2 (q5.run (q12.run
        (q26.run (q90.run i))))) → Bool) (q92 : Rep q90.stage q89 q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Keys _ (fun i => ↥(q2 (q5.run (q12.run (q26.run (q90.run i)))))) (@Transfer.Prog.models_empty q90.stage)
        (@Transfer.Prog.rep_readType _ _ _ q16 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q90.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q26) q90))) :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Bit _ (fun i => Bool) q93 (@Transfer.tr_std q90.stage Type Bool) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q94 :); have q163 := (fun
        (q96 : Obj.El q21) (q97 : Reidx q90.stage) (q98 : (i : ShelfModel.Sample) → ↥(q2 (q5.run (q12.run (q26.run (q90.run (q97.run i)))))) → Bool) (q99 : Rep q97.stage q96 q98) => have q100 := (Transfer.Prog.models_push _ (fun ρ =>
        Window) q4 _ payload _ (fun i => q2 (q5.run (q12.run (q26.run (q90.run (q97.run i)))))) (@Transfer.Prog.models_empty q97.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q12) q26) q90) q97) :); have q101 := (@Transfer.Prog.rep_readType q97.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q16 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q26.run (q90.run (q97.run i)))))⟩) q100 :);
        have q139 := (fun (q102 : Obj.El Keys) (q103 : Reidx q97.stage) (q104 : (i : ShelfModel.Sample) → ↥(q2 (q5.run (q12.run (q26.run (q90.run (q97.run (q103.run i)))))))) (q105 : Rep q103.stage q102 q104) =>
        have q106 := (Transfer.Prog.models_push _ (fun ρ => Window) q4 _ payload _ (fun i => q2 (q5.run (q12.run (q26.run (q90.run (q97.run (q103.run i))))))) (@Transfer.Prog.models_empty q103.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q26) q90) q97) q103) :); have q107 := (@Transfer.Prog.rep_readType q103.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) q16 (fun i =>
        ⟨PUnit.unit, q2 (q5.run (q12.run (q26.run (q90.run (q97.run (q103.run i))))))⟩) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Keys _ (fun i => ↥(q2 (q5.run (q12.run (q26.run (q90.run (q97.run
        (q103.run i)))))))) (@Transfer.Prog.models_empty q103.stage) q107 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q119) _ q106 :); have q121 := (@Transfer.Prog.models_push q103.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Keys) q72 (subset neg B) (fun i => ⟨PUnit.unit, ↥(q2 (q5.run (q12.run (q26.run (q90.run (q97.run (q103.run i)))))))⟩) (fun i => Window.keysIn (q2 (q5.run (q12.run (q26.run
        (q90.run (q97.run (q103.run i))))))) neg B) q108 q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Keys _ q102 _ q104 q121 q105 :); have q123 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q122 :);
        have q124 := (@ieval._proof_1 Keys Bit (HEquiv.eval q25 q89) q102 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q21 _ (fun i => ↥(q2 (q5.run (q12.run (q26.run (q90.run (q97.run (q103.run i))))))) → Bool)
        (@Transfer.Prog.models_empty q103.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q7 q72 _ _ _ q108 (@Transfer.tr_std _ Type Bool))) :); have q126 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q7 _ q21 _ (fun i => ↥(q2 (q5.run (q12.run (q26.run (q90.run (q97.run (q103.run i))))))) → Bool) q125 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q7 q72 _ _ _ q108
        (@Transfer.tr_std _ Type Bool))) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q53 _ q25 _ (fun i => q27 (q90.run (q97.run (q103.run i)))) q126 (@Rep.reidx _ _ _ q25 _ (@Rep.reidx _ _ _ q25 _
        (@Rep.reidx _ _ _ q25 q27 q28 q90) q97) q103) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q21 _ q89 _ (fun i => q91 (q97.run (q103.run i))) q127 (@Rep.reidx _ q21 _ q89 _
        (@Rep.reidx _ q21 _ q89 q91 q92 q97) q103) :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q21 q21 q25 q89) _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Bit _ (fun i =>
        Bool) q108 (@Transfer.tr_std q103.stage Type Bool) :); have q132 := (@Transfer.Prog.models_push q103.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Keys Bit) q131 (HEquiv.eval q25 q89) (fun i =>
        ⟨⟨PUnit.unit, ↥(q2 (q5.run (q12.run (q26.run (q90.run (q97.run (q103.run i)))))))⟩, Bool⟩) (fun i => DFunLike.coe (q27 (q90.run (q97.run (q103.run i)))) (q91 (q97.run (q103.run i)))) q130 q129 :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Keys _ q102 _ q104 q132 q105 :); have q134 := (@ieval._proof_1 Keys Bit (HEquiv.eval q25 q96) q102 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HEquiv.eval._proof_1 q21 q21 q25 q96) _ (@Transfer.Prog.models_push _ _ _ q21 _ q96 _ _ q127 (@Rep.reidx _ q21 _ q96 q98 q99 q103)) :); have q136 := (@Transfer.Prog.models_push q103.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr Keys Bit) q131 (HEquiv.eval q25 q96) (fun i => ⟨⟨PUnit.unit, ↥(q2 (q5.run (q12.run (q26.run (q90.run (q97.run (q103.run i)))))))⟩, Bool⟩) (fun i => DFunLike.coe (q27 (q90.run (q97.run (q103.run i)))) (q98
        (q103.run i))) q130 q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Keys _ q102 _ q104 q136 q105 :); have q138 := (Transfer.tr_eq _ _ (ieval (HEquiv.eval q25 q89) q102) (ieval (HEquiv.eval q25 q96) q102) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q124 _ q133) (Transfer.Prog.rep_read _ _ _ _ _ q134 _ q137) :); (Transfer.tr_arrow _ _ _ _ q123 q138 :) :); have q140 := (Transfer.tr_all Keys _ (fun u => u ∈ subset neg B → ieval
        (HEquiv.eval q25 q89) u = ieval (HEquiv.eval q25 q96) u) (fun i u => u ∈ Window.keysIn (q2 (q5.run (q12.run (q26.run (q90.run (q97.run i)))))) neg B → DFunLike.coe (q27 (q90.run (q97.run i))) (q91 (q97.run i)) u = DFunLike.coe (q27
        (q90.run (q97.run i))) (q98 i) u) q101 q139 :); have q161 := (fun (q141 : Obj.El Keys) (q142 : Reidx q97.stage) (q143 : (i : ShelfModel.Sample) → ↥(q2 (q5.run (q12.run (q26.run (q90.run (q97.run (q142.run i))))))))
        (q144 : Rep q142.stage q141 q143) => have q145 := (Transfer.Prog.models_push _ (fun ρ => Window) q4 _ payload _ (fun i => q2 (q5.run (q12.run (q26.run (q90.run (q97.run (q142.run i))))))) (@Transfer.Prog.models_empty q142.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q26) q90) q97) q142) :); have q146 := (@Transfer.Prog.rep_readType q142.stage ((_ : PUnit.{1}) × Window) (fun ρ =>
        ↥ρ.2) q16 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q26.run (q90.run (q97.run (q142.run i))))))⟩) q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Keys _ (fun i => ↥(q2 (q5.run (q12.run (q26.run (q90.run
        (q97.run (q142.run i)))))))) (@Transfer.Prog.models_empty q142.stage) q146 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q119) _ q145 :); have q149 := (@Transfer.Prog.models_push q142.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Keys) q72 (subset neg B) (fun i => ⟨PUnit.unit, ↥(q2 (q5.run (q12.run (q26.run (q90.run (q97.run (q142.run i)))))))⟩) (fun i => Window.keysIn (q2 (q5.run (q12.run (q26.run
        (q90.run (q97.run (q142.run i))))))) neg B) q147 q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Keys _ q141 _ q143 q149 q144 :); have q151 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q150 :);
        have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Bit _ (fun i => Bool) q147 (@Transfer.tr_std q142.stage Type Bool) :); have q153 := (Rep.reidx (@Rep.reidx _ q21 _ q89 q91 q92 q97) q142 :);
        have q154 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Keys Bit) _ q89 _ (fun i => q91 (q97.run (q142.run i))) q152 q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Keys _ q141 _ q143 q154 q144 :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Keys Bit q89 q141) _ q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Keys Bit) _ q96 _
        (fun i => q98 (q142.run i)) q152 (@Rep.reidx _ q21 _ q96 q98 q99 q142) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Keys _ q141 _ q143 q157 q144 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 Keys Bit q96 q141) _ q158 :); have q160 := (Transfer.tr_eq _ _ (ieval q89 q141) (ieval q96 q141) _ _ q156 q159 :); (Transfer.tr_arrow _ _ _ _ q151 q160 :) :); have q162 := (Transfer.tr_all Keys _ (fun u =>
        u ∈ subset neg B → ieval q89 u = ieval q96 u) (fun i u => u ∈ Window.keysIn (q2 (q5.run (q12.run (q26.run (q90.run (q97.run i)))))) neg B → q91 (q97.run i) u = q98 i u) q101 q161 :); (Transfer.tr_iff _ _ _ _ q140 q162 :) :);
        (@Transfer.tr_all q90.stage q21 (fun i => ↥(q2 (q5.run (q12.run (q26.run (q90.run i))))) → Bool) (fun y => (∀ u ∈ subset neg B, ieval (HEquiv.eval q25 q89) u = ieval
        (HEquiv.eval q25 y) u) ↔ ∀ u ∈ subset neg B, ieval q89 u = ieval y u) (fun i y => (∀ u ∈ Window.keysIn (q2 (q5.run (q12.run (q26.run (q90.run i))))) neg B, DFunLike.coe (q27 (q90.run i)) (q91 i) u = DFunLike.coe (q27
        (q90.run i)) y u) ↔ ∀ u ∈ Window.keysIn (q2 (q5.run (q12.run (q26.run (q90.run i))))) neg B, q91 i u = y u) q95 q163 :) :); have q166 := (Transfer.tr_all q21 _ (fun x => ∀ (y : Obj.El q21), (∀ u ∈ subset neg B, ieval
        (HEquiv.eval q25 x) u = ieval (HEquiv.eval q25 y) u) ↔ ∀ u ∈ subset neg B, ieval x u = ieval y u) (fun i x => ∀ (y : ↥(q2 (q5.run (q12.run (q26.run i)))) → Bool), (∀ u ∈ Window.keysIn (q2 (q5.run (q12.run
        (q26.run i)))) neg B, DFunLike.coe (q27 i) x u = DFunLike.coe (q27 i) y u) ↔ ∀ u ∈ Window.keysIn (q2 (q5.run (q12.run (q26.run i)))) neg B, x u = y u) q48 q165 :); (Transfer.tr_and _ _ _ _ q57
        (Transfer.tr_and _ _ _ _ q88 q166) :) :); (@Transfer.tr_ex q12.stage GroupOnly (fun i => (↥(q2 (q5.run (q12.run i))) → Bool) ≃ (↥(q2 (q5.run (q12.run i))) → Bool)) (fun q => compress g = q * sew q11 ∧ spin q11 (vector
        (totalVec neg A)) = vector (totalVec neg B) ∧ ∀ (x y : Obj.El q21), (∀ u ∈ subset neg B, ieval (HEquiv.eval q x) u = ieval (HEquiv.eval q y) u) ↔ ∀ u ∈ subset neg B, ieval x u = ieval y u) (fun i q => Window.render (q2 (q5.run
        (q12.run i))) g = Equiv.trans (Equiv.arrowCongr (q13 i) (Equiv.refl Bool)) q ∧ (fun i_1 => Window.readout (q2 (q5.run (q12.run i))) (totalVec neg A) (DFunLike.coe (Equiv.symm (q13 i)) i_1)) = Window.readout (q2 (q5.run (q12.run i)))
        (totalVec neg B) ∧ ∀ (x y : ↥(q2 (q5.run (q12.run i))) → Bool), (∀ u ∈ Window.keysIn (q2 (q5.run (q12.run i))) neg B, DFunLike.coe q x u = DFunLike.coe q y u) ↔ ∀ u ∈ Window.keysIn (q2 (q5.run
        (q12.run i))) neg B, x u = y u) q24 q168 :) :); have q171 := (@Transfer.tr_ex q5.stage (HPerm Keys) (fun i => ↥(q2 (q5.run i)) ≃ ↥(q2 (q5.run i))) (fun b => ∃ q, compress g = q * sew b ∧ spin b (vector (totalVec neg A)) = vector
        (totalVec neg B) ∧ ∀ (x y : Obj.El q21), (∀ u ∈ subset neg B, ieval (HEquiv.eval q x) u = ieval (HEquiv.eval q y) u) ↔ ∀ u ∈ subset neg B, ieval x u = ieval y u) (fun i b => ∃ q, Window.render (q2 (q5.run i)) g = Equiv.trans
        (Equiv.arrowCongr b (Equiv.refl Bool)) q ∧ (fun i_1 => Window.readout (q2 (q5.run i)) (totalVec neg A) (DFunLike.coe (Equiv.symm b) i_1)) = Window.readout (q2 (q5.run i)) (totalVec neg B) ∧ ∀ (x y : ↥(q2
        (q5.run i)) → Bool), (∀ u ∈ Window.keysIn (q2 (q5.run i)) neg B, DFunLike.coe q x u = DFunLike.coe q y u) ↔ ∀ u ∈ Window.keysIn (q2 (q5.run i)) neg B, x u = y u) q10 q170 :); have q173 := (Transfer.finish _ _ q171 (fun
        (q172 : ShelfModel.Sample) => q0 _ (q6 q172)) :); (Transfer.doneBase q5.stage _ q173 :) :); (Transfer.dischargeProof _ _ _ hg _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3)) q174 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q176 :)
      exact Transfer.doneClose _ _ q178); clear hg; intro capture hg)
  exact Window.split_perm _ _ _ _ hg h

end OAI.NumberTheory.ShaFiniteness.Pod
