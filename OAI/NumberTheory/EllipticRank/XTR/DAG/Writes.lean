-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Focus
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Prefix
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Encode
public import OAI.NumberTheory.EllipticRank.XTR.FirstSpec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

open ScaleSeq

theorem iter_mod : ledgerD.Mod iterCap := by unfold ledgerD iterCap; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 : (Hy ℝ) := hnatCast (SlackN 680000000)
                                                                      have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                      let q6 := Q 510000000
                                                                      let q7 := Tropic.Step.one q5
                                                                      have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q6 q7) (@Iff.refl _) (Q_gap q3)
                                                                      let q9 := Scale.v (QS 510000000)
                                                                      have q10 := Tropic.Step.cmp_link q5 q9 q6 q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                      let q11 := Slack 680000000
                                                                      let q12 := Slack 0
                                                                      let q13 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                                         Tropic.Step.cost q5 q11) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h => q6) (Tropic.fork q5 6 (fun h =>
                                                                        Tropic.Op.sub q5 q2 q11) fun h => Tropic.Op.sub q5 q12 q6)) }
                                                                      have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q13 0 q7 9 rfl rfl)
                                                                      have q15 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 q9 q11) _ q14
                                                                      have q16 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q13 2 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ q9 q11 (@Tropic.Mag.rootMark q5 _))
                                                                      have q19 := fun (q17 : Tropic.Good q5 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q11) (@And.left _ _
                                                                        (@Slack_growth _)) (Tropic.Step.of_zero q5 q11 true q17)
                                                                      let q20 := Tropic.Step.two q5
                                                                      have q21 := Tropic.spot_intro q5 q13 2 (Tropic.Step.cost q5 q11) 9 rfl rfl
                                                                      have q22 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q9 q11)
                                                                      have q23 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) _ _ q21 (Tropic.Step.cost_lb q5 q11) q19 q22
                                                                      have q26 := Tropic.spot_intro q5 q13 6 (Tropic.Op.sub q5 q2 q11) 9 rfl rfl
                                                                      have q27 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q11) (@SlackN_cast _))
                                                                      have q37 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                      have q41 := And.right (And.right (And.right (Slack_growth 0)))
                                                                      have q42 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q12 q6)) (Tropic.Op.eqSub q5 q12 q6) q41
                                                                      have q43 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q13 7 _ 9 rfl rfl) (Tropic.Step.of_zero _ _ true q42)
                                                                      have q47 := fun (q39 : ¬Tropic.Cmp q5 q20 q12 q6) => have q40 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 5 q6 9 rfl rfl) q39 :);
                                                                        have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) q43 :);
                                                                        have q45 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q12 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 9 rfl rfl) q6 _
                                                                        (Tropic.spot_intro q5 q13 5 q6 9 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 4 q12 9 rfl rfl) (@Tropic.Op.subRow q5 q12 q6))) _ q44 :);
                                                                        (Tropic.Lin.finish q5 q13 true q12 true (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.spot_intro q5 q13 4 q12 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))))) q45 0 (@Tropic.checked q5 q13 _ 9 rfl rfl) (@Iff.mp _ _
                                                                        (@Tropic.Op.ltNot q5 _ q12) (@And.left _ _ (Slack_growth 0))) :)
                                                                      have q48 := @Nat.le_of_ble_eq_true (Nat.succ 0) 680000000 rfl
                                                                      have q49 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q12 q7) (@Iff.refl _) (Slack_gap q48)
                                                                      have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 4 q12 9 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q6 9 rfl rfl) (Classical.byContradiction q47)
                                                                        (Tropic.Step.cmp_z _ _ _ _ q49) q22
                                                                      have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q13 _ q9 q6 _ (@Tropic.spot_intro q5 q13 5 q6 9 rfl rfl) q7 _ (Tropic.spot_intro q5 q13 0 q7 9 rfl rfl)
                                                                        (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.leftMark q5 _ q9 q11 (@Tropic.Mag.rootMark q5 _))) _ q50
                                                                      have q52 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))))) 9 rfl rfl
                                                                      have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q12 9 rfl rfl) q49 q10 _ q51 q52
                                                                      have q55 := fun (q1 : ¬Scale.Mod (QS 510000000) q2) => have q32 := (fun (q30 : Tropic.Good q5 true true q2) => have q31 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast
                                                                        (SlackN 680000000)) q30 :); (Tropic.Step.cmp_z q5 q9 q2 q7 q1 q31 :) :); have q34 := (fun (q24 : ¬Tropic.Cmp q5 q20 q2 q11) =>
                                                                        have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) q24 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 9 3))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q26 q27) :);
                                                                        have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q2 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 9 rfl rfl) q11 _
                                                                        (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q13 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q11))) _ q28 :);
                                                                        (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q13 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) q29 0 (@Tropic.checked q5 q13 _ 9 rfl rfl) q32 :) :);
                                                                        have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) (Classical.byContradiction q34)
                                                                        (Tropic.Step.cmp_z q5 q9 q2 q7 q1) q22 :); have q36 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q15 _ q16) _ (Tropic.Mag.plus _ _ _ _ q23 _ q35) :);
                                                                        have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 9 rfl rfl) q1 q10 _ q36 q37 :);
                                                                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q53) :)
                                                                      exact Classical.byContradiction q55)

set_option maxHeartbeats 4000000 in
def stamp (n t : ℕˢ) : HFin (n+1) := (@Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% (delta% ρ.1).2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun ρ =>
  ⟨min (delta% ρ.2) (delta% (delta% ρ.1).2), ((fun hpb0 => (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          exact Nat.lt_succ_of_le (Nat.min_le_right hpb0.snd hpb0.fst.snd)))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ), min (delta% ρ.2) (delta% (delta% ρ.1).2) < Nat.succ (delta% (delta% ρ.1).2)) ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) (HFin (n + 1)) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q13 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                                            have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 q6 q3 :);
                                            have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (@instAddHy._proof_1 ℕ instAddNat n 1) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q4 i + 1) (@Transfer.Prog.models_empty q1) q9 :);
                                            have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ =>
                                            ⟨min ρ.2 ρ.1.2, Nat.lt_succ_of_le (Nat.min_le_right ρ.2 ρ.1.2)⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                            (fixed ℕ) Transfer.Prog.empty n) t) (HFin (n + 1)) (fun i => ⟨⟨PUnit.unit, q4 i⟩, q2 i⟩) q7 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                            (@Transfer.tr_std q1 Type ℕ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                                          exact Transfer.doneClose _ _ q17)))
@[simp] theorem stamp_val (n t : ℕˢ) : hval (stamp n t) = min t n := by (suffices q0 : ∀ (n t : ℕ), Fin.val (n := n + OfNat.ofNat (nat_lit 1)) (⟨min t n, stamp._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                                           (ρ : PUnit.{1}) => ℕ) PUnit.unit n) t)⟩ : Fin (n + OfNat.ofNat (nat_lit 1))) = min t n from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            let q6 := n + 1
                                                                            have q25 := fun (q11 : ShelfModel.Stage) => have q23 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q11 t q12) => have q21 := (fun (q14 : ShelfModel.Sample → ℕ)
                                                                              (q15 : Rep q11 n q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q14 (@Transfer.Prog.models_empty q11) q15 :);
                                                                              have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q12 q16 q13 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _
                                                                              (fun i => q14 i + 1) (@Transfer.Prog.models_empty q11) (@Transfer.Prog.rep_read q11 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _
                                                                              (@Transfer.Prog.models_push q11 _ _ _ _ _ _ _ q16 (@Transfer.tr_std q11 ℕ _))) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :);
                                                                              have q20 := (@Transfer.Prog.fits q11 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, stamp._proof_1 ρ⟩) (Transfer.Prog.push
                                                                              ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) (HFin q6) (fun i =>
                                                                              ⟨⟨PUnit.unit, q14 i⟩, q12 i⟩) q17 q19 :); (Transfer.doneBase q11 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q21 :) :);
                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q23 :)
                                                                            have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                              (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q7
                                                                              (@Transfer.tr_std q1 ℕ 1) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q8 :);
                                                                              have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q9 :); have q37 := (fun
                                                                              (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t q4) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q4 q7 q5 :);
                                                                              have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q26 :); have q28 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × ℕ) (fun ρ =>
                                                                              Fin ρ.2) (HFin q6) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q6) (stamp n t) (fun i => ⟨PUnit.unit, q2 i + 1⟩) (fun i => ⟨min
                                                                              (q4 i) (q2 i), stamp._proof_1 ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩⟩) q10 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q6 (stamp n t)) _ q28 :);
                                                                              have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q31 := (Transfer.Prog.models_push _
                                                                              (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q30 q3 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat t n) _ q31 :);
                                                                              have q33 := (Transfer.tr_eq _ _ (hval (stamp n t)) _ _ _ q29 q32 :); have q35 := (fun (q34 : ShelfModel.Sample) => q0 (q2 q34) (q4 q34) :);
                                                                              (Transfer.doneBase q1 _ (Transfer.finish _ _ q33 q35) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q37 :) :);
                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q39 :)
                                                                            exact Transfer.doneClose _ _ q41); clear n t; intro n t); rfl

theorem Equipped.writes {P : Recipient E} (h : Equipped O P) : Writes O := by
  intro W hw I inst l r ld p mr F lF b
  obtain ⟨V,v,idc,_⟩ := h.focus hw
  have ml : G.Mod l := by
    have : 0 ≤ (l : ℝˢ) ∧ (l : ℝˢ) ≤ iterCap :=
      ⟨by (suffices q0 : ∀ (x26 : ℕ), @LE.le ℝ _ 0 (Nat.cast x26) from (by
              set_option backward.isDefEq.respectTransparency false in
              have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q11 := (fun
                (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 l q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                (@hnatCast._proof_1 ℝ Real.instNatCast l) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast l) _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                ρ.1.2 ≤ ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
              exact Transfer.doneClose _ _ q13); clear l ld; intro l); simp, by exact_mod_cast ld⟩
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast l
     have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) (Q 510000000) q6) (@Iff.refl _) (Q_gap q3)
     have q8 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) (Q 510000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
     let q10 := Tropic.Step.two q5
     let q11 := Tropic.Step.cost q5 (Scale.v ledgerD)
     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => q2)) (Tropic.fork q5 5 (Tropic.fork q5 4
       (fun h => hnatCast iterCap) fun h => 2) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 2 (Scale.v ledgerD)) fun h => Tropic.Op.sub q5 q2 (hnatCast iterCap))) }
     have q14 := Tropic.spot_intro q5 q13 4 (hnatCast iterCap) 11 rfl rfl
     have q15 := Tropic.spot_intro q5 q13 7 (Tropic.Op.sub q5 q2 (hnatCast iterCap)) 11 rfl rfl
     have q16 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast iterCap))) (Tropic.Op.leSub q5 q2 (hnatCast iterCap)) (And.right this)
     have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl)
     have q26 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q25)
     have q27 := Tropic.spot_intro q5 q13 2 (Scale.v ledgerD) 11 rfl rfl
     have q29 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.rscale q5 q13 _ _ (@Tropic.spot_intro q5 q13 5 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
       (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 11 rfl rfl) _ _ q27 _ _ (@Tropic.spot_intro q5 q13 5 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q30 := Tropic.spot_intro q5 q13 6 (Tropic.Op.sub q5 2 (Scale.v ledgerD)) 11 rfl rfl
     have q31 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v ledgerD))) (Tropic.Op.leSub q5 2 (Scale.v ledgerD)) (Scale.two_le (QS 510000000))
     have q34 := fun (q28 : ¬Tropic.Promo q5 true q6 (Scale.v ledgerD)) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q27 q28) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q30 q31) :); (Tropic.Lin.finish q5 q13 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 1 (@Tropic.checked q5 q13 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
     have q35 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34)
     have q36 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) (coarse h) (Tropic.Step.cmp_link _ q10 _ _ q35 q8) (Tropic.Mag.rootMark q5 (Scale.v G))
     have q40 := fun (q38 : Tropic.Good q5 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
     have q51 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) 11 rfl rfl
     have q53 := fun (q1 : ¬Scale.Mod G q2) => have q21 := (fun (q19 : Tropic.Good q5 true true q2) => have q20 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast l) q19 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q20 :) :); have q23 := (fun
       (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast iterCap)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q9) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q15 q16) :); have q18 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) _ _
       (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q17 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 11 3))
       (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) q18 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q21 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q23) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 3 q2 11 rfl rfl) _ _ q14 (Classical.byContradiction q23) (Tropic.Step.cmp_z q5
       (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q46 := (fun (q37 : Tropic.Cmp q5 q10 q11 q6) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q11 11 rfl rfl) _ _
       (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) q37 q40 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q11 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q26 _ q41)
       (@Tropic.checked q5 q13 _ 11 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) iter_mod q24 q42 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q2 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) (@Tropic.checked q5 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :);
       have q47 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q13 0 q11 11 rfl rfl) _ _ q27 (Tropic.Step.cost_ub _ _ q46) q40 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q48 := (Tropic.Mag.plus _ _ _ _ q26 _
       (Tropic.Mag.plus _ _ _ _ q36 _ q47) :); have q49 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q11 11 rfl rfl) _ q48 (@Tropic.checked q5 q13 _ 11 rfl rfl) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _
       (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) iter_mod q24 q49 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q2 11 rfl rfl) q1 q8 _
       (Tropic.Mag.plus _ _ _ _ q50 _ q44) q51 :); (Tropic.Mag.finish _ _ q52 :)
     exact Classical.byContradiction q53)
  let a (t : ℕˢ) : ℤˢ := (min t l : ℕˢ) * r
  let n t := a t + a t
  have sz (t) : 0 ≤ a t ∧ a t ≤ l*r := by
    unfold a
    exact ⟨mul_nonneg (by (suffices q0 : ∀ (x30 : ℕ), ∀ (x31 : ℕ), @LE.le ℤ ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.toLE (@OfNat.ofNat ℤ (nat_lit 0) (@Zero.toOfNat0 ℤ Int.instSemiring.toAddZeroClass.toZero))
                             (Nat.cast (min x30 x31)) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              have q21 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℤ 0) :); have q19 := (fun
                                (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q17 := (fun (q4 : ShelfModel.Sample → ℕ)
                                (q5 : Rep q1 l q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat t l) _ q8 :);
                                have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min t l) _ (fun i => min (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@hnatCast._proof_1 ℤ instNatCastInt (min t l)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast (min t l)) _ (fun i => Nat.cast (min (q2 i) (q4 i))) q6 q11 :);
                                have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => q0 (q2 q14) (q4 q14) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q13 q15) :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                              exact Transfer.doneClose _ _ q21); clear l ld ml a n t; intro t l); omega) p,
      mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right t l) p⟩
  have cr : FitsZ G (l*r) :=
    ⟨(sz l).1.trans (sz l).2,by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (Hy ℝ) := hnatCast l * hintCast r
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            let q7 := Tropic.Step.one q5
                                            have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast l) fun h => hintCast r) }) 0 q7 11 rfl rfl
                                            have q11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q10)
                                            have q18 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast l) fun h => hintCast r) }) 1 q2 11 rfl rfl
                                            have q19 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast l) fun h => hintCast r) }) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 11 3))))))) 11 rfl rfl
                                            have q21 := fun (q1 : ¬Scale.Mod G q2) => have q8 := (fun (q3 : Tropic.Good q5 false false (hnatCast l)) => have q6 := (Tropic.Step.prod_left q5 (hnatCast l) (hintCast r) q2 rfl q3 :);
                                              (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1 q6 :) :); have q9 := (Tropic.Step.cmp_link q5 (Scale.v G) (hnatCast l) q7 ml q8 :); have q12 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _
                                              (Scale.v G) _ q11) _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofMul q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q2 _
                                              (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) rfl (@Tropic.Step.cmp_z q5 _ q2 q7 q1))) :); have q15 := (fun (q13 : Tropic.Good q5 false false (hintCast r)) => have q14 := (Tropic.Step.prod_right q5
                                              (hnatCast l) (hintCast r) q2 rfl q13 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1 q14 :) :); have q16 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) _ _ q10 mr q15
                                              (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q17 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) q7 _ q10 ml q8
                                              (@Tropic.Mag.rootMark q5 _)) _ q16 :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q18 q1 q9 _ (Tropic.Mag.plus _ _ _ _ q12 _ q17) q19 :); (Tropic.Mag.finish _ _ q20 :)
                                            exact Classical.byContradiction q21)⟩
  have ct t : FitsZ G (a t) := cr.subsize (sz t).1 (sz t).2
  have ma t : G.Mod ((-a t : ℤˢ) : ℝˢ) := by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : (Hy ℝ) := -hintCast (a t)
                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                         let q6 := Tropic.Step.one q5
                                                         have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                         have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (a t)) fun h =>
                                                           Tropic.Step.zero q5) }) 1 q2 7 rfl rfl
                                                         have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (a t)) fun h =>
                                                           Tropic.Step.zero q5) }) 2 (hintCast (a t)) 7 rfl rfl
                                                         have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (a t)) fun h =>
                                                           Tropic.Step.zero q5) }) 3 (Tropic.Step.zero q5) 7 rfl rfl
                                                         have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.negRow q5 (hintCast (a t)))
                                                         have q14 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                         have q19 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (a t)) fun h =>
                                                           Tropic.Step.zero q5) }) 0 q6 7 rfl rfl
                                                         have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (a t)) fun h =>
                                                           Tropic.Step.zero q5) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 7 1)))))) 7 rfl rfl
                                                         have q24 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hintCast (a t))) => have q15 := (Tropic.Lin.plus q5
                                                           ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (a t)) fun h => Tropic.Step.zero q5) }) false q2
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ false q2 true _ _ q12 rfl) (Tropic.Pack.spot (Nat.pow 7 2))
                                                           (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q15) 0
                                                           (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) (Tropic.Step.cmp_z q5
                                                           (Scale.v G) q2 q6 q1) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q19 (FitsZ.mod (ct t)) q18 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
                                                           have q21 := (Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ q10 _ _ q11 (Classical.byContradiction q17) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1)
                                                           (@Tropic.Mag.twoMark q5 _)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q10 q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                                         exact Classical.byContradiction q24)
  have mn t : FitsZ G (n t) := (ct t).add (ct t)
  have m : FitsZ G (r+r) := FitsZ.add ⟨p,mr⟩ ⟨p,mr⟩
  have az : a 0 = 0 := by unfold a; (suffices q0 : ∀ (x35 : ℕ), ∀ (x36 : ℤ), @Eq ℤ (@HMul.hMul ℤ ℤ ℤ _ (@Nat.cast ℤ _ (@min ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x35)) x36) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q6 := @instMulHy._proof_1 ℤ Int.instMul (hnatCast (min 0 l)) r
                                        have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 l q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat 0 l) _
                                          (@Transfer.Prog.models_push q1 _ _ _ _ l _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
                                          have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min 0 l) _ (fun i => min 0 (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (@hnatCast._proof_1 ℤ instNatCastInt (min 0 l)) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast (min 0 l)) _ (fun i => Nat.cast (min 0 (q2 i)))
                                          (@Transfer.Prog.models_empty q1) q9 :); have q16 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 r q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ r _ q4 q10 q5 :);
                                          have q12 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q11) (@Transfer.tr_std q1 ℤ 0) :); have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2 q13) (q4 q13) :);
                                          (Transfer.doneBase q1 _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q16 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                        exact Transfer.doneClose _ _ q20); clear l r ld p mr b ml a n sz cr ct ma mn m; intro l r); simp
  have nz : n 0 = 0 := by simp [n,az]
  have step (t) (k : t < l) : a (t+1) = r + a t := by
    unfold a; rw [min_eq_left (show t+1 ≤ l by (suffices q0 : ∀ (x39 : ℕ), ∀ (x40 : ℕ), (x39 < x40) → @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x39 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x40 from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                                     (@Transfer.Prog.models_empty q1) q3 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 l q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                     (fixed ℕ) _ l _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q20 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2
                                                     (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                                     have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (@instAddHy._proof_1 ℕ instAddNat t 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i => q2 (q9.run i) + 1)
                                                     (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :);
                                                     have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (fun (q17 : ShelfModel.Sample) => q0 _ _ (q10 q17) :); (Transfer.doneBase q9.stage _
                                                     (Transfer.finish _ _ q16 q18) :) :); (Transfer.dischargeProof _ _ _ k _ q8 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                                   exact Transfer.doneClose _ _ q25); clear l ld ml a n sz cr ct ma mn az nz t k; intro t l k); omega),
      min_eq_left k.le]; push_cast; ring
  have ns (t) (k : t < l) : n (t+1) = r+r + n t := by unfold n; rw [step t k]; ring
  have := Scale.small_hFin (show G.Mod ((l+1:ℕˢ) : ℝˢ) by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 : (Hy ℝ) := hnatCast l + 1
                                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                      let q6 := Tropic.Step.one q5
                                                                      have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                      let q10 := Tropic.Step.two q5
                                                                      have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast l) }) 2 (hnatCast l) 7 rfl rfl
                                                                      have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast l) }) 0 q6 7 rfl rfl
                                                                      have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast l) }) 1 q2 7 rfl rfl
                                                                      have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q2)
                                                                      have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                                      have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast l) }) (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 7 1)))))) 7 rfl rfl
                                                                      have q27 := fun (q1 : ¬Scale.Mod G q2) => have q18 := (fun (q16 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _
                                                                        (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q12 q2 _ q13 q1 q8 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 q6 _ q12 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)
                                                                        (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); have q21 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast l)) => have q19 := (Tropic.Lin.plus _ _ _ _
                                                                        (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q18) (Tropic.Pack.spot (Nat.pow 7 2))
                                                                        (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _
                                                                        (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                                                                        (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 ml q22 (Tropic.Mag.rootMark q5
                                                                        (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5
                                                                        (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q1 q8 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                                      exact Classical.byContradiction q27))
  have := Scale.Small.testable G (HFin (l+1))
  obtain ⟨z,lz,rz⟩ := v.encode (a := -r) m
    (X := fun j : I ×ᵢ HFin (l+1) => F (ifst j) (hval (isnd j))) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (lF J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
                                                                       (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                       Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (HFin (l + 1))) J) a)))
                                                                       (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (l + 1)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) (HFin (l + 1))) J) a)))))
    (fun j => by rw [show -r+(r+r)=r by ring]; exact b ..)
  let x t i := z (ipair i (stamp l t))
  obtain ⟨y,ly,ry,cy,y0,s⟩ := v.accum idc ld ml (cr.add cr) m n (by exact fun I => plot_fun fun J r_1 x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) a_1) (legal_auto l J)))))) (legal_auto r J)))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) a_1) (legal_auto l J)))))) (legal_auto r J)))))
    (fun t => ⟨(mn t).nn,add_le_add (sz t).2 (sz t).2⟩) nz ns (x := x)
    (by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => (Plot.app (lz J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ =>
      (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (HFin (l + 1))) J_1) a_1) (Transfer.Prog.plot_read
      ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, Nat.lt_succ_of_le (Nat.min_le_right ρ.2 ρ.1.2)⟩) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty l) J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :))))) :)) (fun _ _ => (rz _).ready) (fun _ _ => (rz _).clean)
  let X i t := (ry (min t l) i).decode (cy _ (min_le_right ..) i) (mn _) _ (ma (min t l))
  have read i t : v.Reads (y (min t l) i) (n (min t l)) (-a (min t l)) (X i t) :=
    (ry _ i).reads _ _ _ _
  have rd i t (k : t ≤ l) : v.Reads (y t i) (n t) (-a t) (X i t) := by
    simpa only [min_eq_left k] using read i t
  refine ⟨X,by exact fun I_1 => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Vertical.Ready.legal_decode J_1) (Transfer.Prog.plot_read
    ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1)
    (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
    (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read
    ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1)
    (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
    (legal_auto Transfer.Prog.empty J_1) a_2) (legal_auto l J_1)))) (legal_auto l J_1)))))) (legal_auto r J_1)))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
    (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) a_2) (legal_auto l J_1)))) (legal_auto l J_1)))))) (legal_auto r J_1)))))) (Plot.app (Plot.app (ly J_1) (Transfer.Prog.plot_read
    ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) a_2)
    (legal_auto l J_1)))) (Plot.app (Plot.asLegal a_1 J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (plot_proof fun i => ry (min (x_1 i) l) (x (ieval r_2 i)))) (plot_proof fun i => cy (min (x_1 i) l) (min_le_right (x_1 i) l)
    (x (ieval r_2 i)))) (plot_proof fun i => mn (min (x_1 i) l))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fun ρ => -ρ.2)
                 (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
                   ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2)
                   (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                   ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2)
                   (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) a_2) (legal_auto l J_1)))) (legal_auto l J_1))))))
                   (legal_auto r J_1)))))) (plot_proof fun i => ma (min (x_1 i) l)),fun i t => ?_,fun i => ?_,fun i t k => ?_⟩
  · exact (read i t).box.mono (neg_le_neg (sz _).2)
      (by unfold n; linarith only [(sz (min t l)).2])
  · have e := rd i 0 (by (suffices q0 : ∀ (x55 : ℕ), @LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x55 from (by
                             set_option backward.isDefEq.respectTransparency false in
                             have q11 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q9 := (fun
                               (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 l q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :);
                               have q8 := (Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                             exact Transfer.doneClose _ _ q11); rename_i qc0; clear l ld ml a n sz cr ct ma mn az nz step ns qc0 this z lz rz x ry cy s X read rd; intro l); omega)
    rw [y0,nz,az,neg_zero] at e
    exact e.unique v.reads_nil
  · have e := rd i (t+1) (by (suffices q0 : ∀ (x57 : ℕ), ∀ (x58 : ℕ), (x57 < x58) → @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x57 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x58 from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 l q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q4 q6 q5 :);
                                   have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q20 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                                   have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _
                                   (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q12 :);
                                   have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                   (fixed ℕ) _ l _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (fun (q17 : ShelfModel.Sample) => q0 _ _
                                   (q10 q17) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q16 q18) :) :); (Transfer.dischargeProof _ _ _ k _ q8 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                 exact Transfer.doneClose _ _ q25); rename_i qc0; clear l ld ml a n sz cr ct ma mn az nz step ns qc0 this z lz rz x ry cy s X read rd t k; intro t l k); omega)
    rw [s t k, ns t k, step t k, neg_add] at e
    have u : v.Reads (x t i) (r+r) (-r) (F i t) := by
      simpa [x,min_eq_left k.le] using rz (ipair i (stamp l t))
    exact (e.unique (u.merge (rd i t k.le) m)).trans (Flag.plus_comm ..)

end OAI.NumberTheory.RankCircuits.XTR
