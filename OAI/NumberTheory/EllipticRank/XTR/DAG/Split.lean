-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.MergeBill
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Decode
public import OAI.NumberTheory.EllipticRank.XTR.Metric

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {m : ℤˢ} (mx : FitsZ G m)

def roundMerge (x y : ℤˢ → V.Sector) (b k : ℤˢ) := v.merge mx x y (k+k-b)
theorem legal_roundMerge : Legal (@roundMerge G H D κ C κ₂ E V O v) := by
  unfold roundMerge; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app
    (Plot.app (Plot.app (legal_merge v J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5)
    (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
    (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))
    (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
    (legal_auto Transfer.Prog.empty J_5) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
    ℤ) (legal_auto Transfer.Prog.empty J_5) ‹Plot x_5›) ‹Plot x_5›))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))

variable {v} {x y : ℤˢ → V.Sector} {b : ℤˢ}

theorem ready_round (rx : v.Ready m x) (ry : v.Ready m y)
    (h : b = 0 ∨ b = 1) : v.Ready m (v.roundMerge mx x y b) where
  leg := by have lx : Legal x := rx.leg; have ly : Legal y := ry.leg; exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_roundMerge v I) (legal_auto m I)) (plot_proof fun i => mx)) (lx I)) (ly I)) (legal_auto b I)
  anti _ _ e := (ready_merge mx rx ry).anti (by linarith)
  below e := (ready_merge mx rx ry).below (by (suffices q0 : ∀ {x21 : ℤ}, (@Or (@Eq ℤ x21 (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0)) (@Eq ℤ x21 (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1))) → ∀ {x23 : ℤ}, (@LE.le ℤ _ x23 (@OfNat.ofNat ℤ
                                                 (nat_lit 0) Zero.toOfNat0)) → @LE.le ℤ _ (x23 + x23 - x21) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1
                                                  have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 b q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℤ 0) :);
                                                    have q5 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℤ 1) :); have q30 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = 0 ∨ q2 (q6.run i) = 1) =>
                                                    have q28 := (fun (q8 : ShelfModel.Sample → ℤ) (q9 : Rep q6.stage qi1 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qi1 _ q8
                                                    (@Transfer.Prog.models_empty q6.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) q10 (@Transfer.tr_std q6.stage ℤ 0) :);
                                                    have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q27 := (fun (q13 : Reidx q6.stage) (q14 : ∀ (i : ShelfModel.Sample), q8 (q13.run i) ≤ 0) =>
                                                    have q15 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qi1 _ (fun i => q8 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q9 q13) :);
                                                    have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qi1 _ (fun i => q8 (q13.run i)) q15 (Rep.reidx q9 q13) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (@instAddHy._proof_1 ℤ Int.instAdd qi1 qi1) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (qi1 + qi1) _ (fun i => q8 (q13.run i) + q8 (q13.run i))
                                                    (@Transfer.Prog.models_empty q13.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q2 (q6.run (q13.run i))) q18 (Rep.reidx
                                                    (Rep.reidx q3 q6) q13) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℤ Int.instSub (qi1 + qi1) b) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                    (fixed ℤ) _ (qi1 + qi1 - b) _ (fun i => q8 (q13.run i) + q8 (q13.run i) - q2 (q6.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) q20 :); have q22 := (Transfer.Prog.models_push _
                                                    (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) q21 (@Transfer.tr_std q13.stage ℤ 0) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); have q25 := (fun
                                                    (q24 : ShelfModel.Sample) => q0 (q7 (q13.run q24)) (q14 q24) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q23 q25) :) :); (Transfer.dischargeProof _ _ _ e _ q12 q27 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℤ) q28 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_or _ _ _ _ q4 q5) q30 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q32 :)
                                                  exact Transfer.doneClose _ _ q34); rename_i qc0; clear b ready_round h qc0 e; intro b h _ e); omega)
  above e := (ready_merge mx rx ry).above (by (suffices q0 : ∀ {x21 : ℤ}, (@Or (@Eq ℤ x21 (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0)) (@Eq ℤ x21 (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1))) → ∀ {m i : ℤ}, m < i → m + m < i + i - x21 from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1
                                                  have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 b q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℤ 0) :);
                                                    have q5 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℤ 1) :); have q37 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = 0 ∨ q2 (q6.run i) = 1) =>
                                                    have q35 := (fun (q8 : ShelfModel.Sample → ℤ) (q9 : Rep q6.stage m q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ m _ q8
                                                    (@Transfer.Prog.models_empty q6.stage) q9 :); have q33 := (fun (q10 : ShelfModel.Sample → ℤ) (q11 : Rep q6.stage qi1 q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                    (fixed ℤ) _ qi1 _ q10 q12 q11 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q32 := (fun (q15 : Reidx q6.stage) (q16 : ∀ (i : ShelfModel.Sample), q8
                                                    (q15.run i) < q10 (q15.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ m _ (fun i => q8 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                                                    (Rep.reidx q9 q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ m _ (fun i => q8 (q15.run i)) q17 (Rep.reidx q9 q15) :);
                                                    have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd m m) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (m + m) _ (fun i => q8
                                                    (q15.run i) + q8 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qi1 _ (fun i => q10 (q15.run i))
                                                    (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q11 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qi1 _ (fun i => q10 (q15.run i)) q21
                                                    (Rep.reidx q11 q15) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd qi1 qi1) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                    (fixed ℤ) _ (qi1 + qi1) _ (fun i => q10 (q15.run i) + q10 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _
                                                    (fun i => q2 (q6.run (q15.run i))) q24 (Rep.reidx (Rep.reidx q3 q6) q15) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℤ Int.instSub (qi1 + qi1) b) _ q25 :);
                                                    have q27 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (qi1 + qi1 - b) _ (fun i => q10 (q15.run i) + q10 (q15.run i) - q2 (q6.run (q15.run i))) q20 q26 :);
                                                    have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q27 :); have q30 := (fun (q29 : ShelfModel.Sample) => q0 (q7 (q15.run q29)) (q16 q29) :); (Transfer.doneBase q15.stage _
                                                    (Transfer.finish _ _ q28 q30) :) :); (Transfer.dischargeProof _ _ _ e _ q14 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℤ) q33 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℤ) q35 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_or _ _ _ _ q4 q5) q37 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q39 :)
                                                  exact Transfer.doneClose _ _ q41); rename_i qc0; clear m mx b ready_round rx ry h qc0 e; intro b h m _ e); omega)

theorem bill_round (rx : v.Ready m x) (ry : v.Ready m y) (h : b = 0 ∨ b = 1) :
    let cap := mx.add mx
    v.bill cap (v.roundMerge mx x y b) m + v.bill cap (v.roundMerge mx x y (1-b)) m ≤ₐ[H.res G.v]
      v.bill cap x m + v.bill cap y m := by
  have lx : Legal x := rx.leg; have ly : Legal y := ry.leg
  let cap := mx.add mx
  let z := v.merge mx x y
  let r i := v.roundMerge mx x y i
  have lz : Legal z := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_weave v I) (legal_auto m I)) (plot_proof fun i => mx)) (lx I)) (ly I)) (legal_auto m I)
  have lr : Legal r := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_roundMerge v J) (legal_auto m J)) (plot_proof fun i => mx)) (lx J)) (ly J)) ‹Plot x_1›
  have e := descendZ (lf := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_bill v J) (legal_auto (m + m) J))
                                 (plot_proof fun i => cap)) (Plot.app (lr J) (legal_auto b J))) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_bill v J) (legal_auto (m + m) J)) (plot_proof fun i => cap)) (Plot.app (lr J)
                                 (legal_auto (1 - b) J))) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_bill v J) (legal_auto (m + m) J)) (plot_proof fun i => cap)) (lz J)) (Transfer.Prog.plot_read
    ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
    (legal_auto Transfer.Prog.empty J) ‹Plot x›) ‹Plot x›)))) v.fine mx
    (fun j => v.bill cap (r b) j + v.bill cap (r (1-b)) j - v.bill cap z (j+j)) (by
      intro j l u
      have lo : 0 ≤ j+j := add_nonneg l l
      have ju : j < m+m := by linarith
      have hi : j+j+1 < m+m := by (suffices q0 : ∀ (x31 : ℤ), ∀ {x32 : ℤ}, (x31 < x32) → @LT.lt ℤ _ (@HAdd.hAdd ℤ ℤ ℤ _ (x31 + x31) (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1)) (x32 + x32) from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ j _ q2
                                        (@Transfer.Prog.models_empty q1) q3 :); have q26 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 m q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ m _ q4 q6 q5 :);
                                        have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q25 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                                        have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ j _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _
                                        (fun ρ => ℤ) (fixed ℤ) _ j _ (fun i => q2 (q9.run i)) q11 (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd j j) _ q12 :);
                                        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (j + j) _ (fun i => q2 (q9.run i) + q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) q13 :);
                                        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1) q14 (@Transfer.tr_std q9.stage ℤ 1) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                        (@instAddHy._proof_1 ℤ Int.instAdd (j + j) 1) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (j + j + 1) _ (fun i => q2 (q9.run i) + q2 (q9.run i) + 1)
                                        (@Transfer.Prog.models_empty q9.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ m _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                        (Rep.reidx q5 q9) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ m _ (fun i => q4 (q9.run i)) q18 (Rep.reidx q5 q9) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                        (@instAddHy._proof_1 ℤ Int.instAdd m m) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (m + m) _ (fun i => q4 (q9.run i) + q4 (q9.run i)) q17 q20 :);
                                        have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0 _ (q10 q23)) :);
                                        (Transfer.doneBase q9.stage _ q24 :) :); (Transfer.dischargeProof _ _ _ u _ q8 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q26 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q28 :)
                                      exact Transfer.doneClose _ _ q30); clear m mx bill_round rx ry cap z r lz lr j l u lo ju; intro j m u); omega
      rw [v.bill_step cap (by exact fun I => Plot.app (lr I) (legal_auto b I)) l ju, v.bill_step cap (by exact fun I => Plot.app (lr I) (legal_auto (1 - b) I)) l ju,
          show j+1+(j+1) = j+j+1+1 by ring,
          v.bill_step cap lz (by linarith) hi, v.bill_step cap lz lo (by linarith)]
      have rr i : r i (j+1) = z (j+j+1+1-i) := by
        rw [show j+j+1+1 = j+1+(j+1) by ring]; rfl
      rw [rr,rr]
      rcases h with rfl|rfl <;> simp only [sub_zero,sub_self,add_sub_cancel_right] <;> (first
                                                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                                                           let q2 := j + j + 1
                                                                                           let q3 := toll v (z (q2 + 1))
                                                                                           let q4 := bill v cap (r 0) j + q3 + (bill v cap (r 1) j + toll v (z q2)) - (bill v cap z (j + j) + toll v (z q2) + q3)
                                                                                           let q5 := bill v cap (r 0) j + bill v cap (r 1) j - bill v cap z (j + j)
                                                                                           have q6 := @Scale.instIsStrictOrderedRingR H
                                                                                           let q7 : Tropic.Kit := { K := Scale.R H, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
                                                                                           let q8 := q4 - q5
                                                                                           let q9 := max q8 0
                                                                                           let q10 := Tropic.Op.sub q7 q9 (Tropic.Step.zero q7)
                                                                                           let q11 : (Tropic.Basis q7) := { base := 37, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => bill v cap
                                                                                                                              (r 0) j) fun h => q3) (Tropic.fork q7 2 (fun h => bill v cap (r 0) j + q3) fun h => bill v cap (r 1) j))
                                                                                                                              (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => toll v (z q2)) fun h => bill v cap (r 1) j + toll v (z q2))
                                                                                                                              (Tropic.fork q7 6 (fun h => bill v cap (r 0) j + q3 + (bill v cap (r 1) j + toll v (z q2))) (Tropic.fork q7 7
                                                                                                                              (fun h => bill v cap z (j + j)) fun h => bill v cap z (j + j) + toll v (z q2))))) (Tropic.fork q7 12
                                                                                             (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => bill v cap z (j + j) + toll v (z q2) + q3) fun h => q4) (Tropic.fork q7 11 (fun h => bill v cap
                                                                                             (r 0) j + bill v cap (r 1) j) fun h => q5)) (Tropic.fork q7 14 (Tropic.fork q7 13 (fun h => q8) fun h => Tropic.Op.sub q7 q9 q8) (Tropic.fork q7 15
                                                                                             (fun h => q9) (Tropic.fork q7 16 (fun h => q10) fun h => Tropic.Step.zero q7)))) }
                                                                                           have q12 := Tropic.spot_intro q7 q11 7 (bill v cap z (j + j)) 37 rfl rfl
                                                                                           have q13 := Tropic.spot_intro q7 q11 4 (toll v (z q2)) 37 rfl rfl
                                                                                           have q14 := Tropic.spot_intro q7 q11 8 (bill v cap z (j + j) + toll v (z q2)) 37 rfl rfl
                                                                                           have q15 := @Eq.refl (Scale.R H) (bill v cap z (j + j) + toll v (z q2))
                                                                                           have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q15)
                                                                                           have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q11 _ _ q14 q3 _ (@Tropic.spot_intro q7 q11 1 q3 37 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro q7 q11 9 _ 37 rfl rfl) rfl)
                                                                                           have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 37 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro _ _ 6 _ 37 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                                                                           have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 0 _ 37 rfl rfl) q3 _
                                                                                             (@Tropic.spot_intro q7 q11 1 q3 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 2 _ 37 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q11 _ _
                                                                                             (@Tropic.spot_intro q7 q11 3 _ 37 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q7 q11 5 _ 37 rfl rfl) rfl)
                                                                                           have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 0 _ 37 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro q7 q11 3 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 11 _ 37 rfl rfl) rfl)) _ (@Tropic.Lin.radd q7 q11 q5 _
                                                                                             (@Tropic.spot_intro q7 q11 12 q5 37 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q7 q11 11 _ 37 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                                                                                           have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q4 _ (@Tropic.spot_intro q7 q11 10 q4 37 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro q7 q11 9 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 6 _ 37 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ q20
                                                                                           have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 14 _ 37 rfl rfl) q8 _
                                                                                             (@Tropic.spot_intro q7 q11 13 q8 37 rfl rfl) q9 _ (@Tropic.spot_intro q7 q11 15 q9 37 rfl rfl) (@Tropic.Op.subRow q7 q9 q8)) _
                                                                                             (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q10 _ (@Tropic.spot_intro q7 q11 16 q10 37 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro q7 q11 17 _ 37 rfl rfl) q9 _ (@Tropic.spot_intro q7 q11 15 q9 37 rfl rfl) (@Tropic.Op.subRow q7 q9 _)))
                                                                                           have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q8 _ (@Tropic.spot_intro q7 q11 13 q8 37 rfl rfl) q5 _
                                                                                             (@Tropic.spot_intro q7 q11 12 q5 37 rfl rfl) q4 _ (@Tropic.spot_intro q7 q11 10 q4 37 rfl rfl) (@Tropic.Op.subRow q7 q4 q5))) _ q22
                                                                                           have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q18) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
                                                                                           have q25 := Tropic.spot_intro q7 q11 17 (Tropic.Step.zero q7) 37 rfl rfl
                                                                                           have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R H) (Tropic.Step.zero q7))
                                                                                           have q29 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q10 _
                                                                                             (@Tropic.spot_intro q7 q11 16 q10 37 rfl rfl) _ _ q25 q9 _ (Tropic.spot_intro q7 q11 15 q9 37 rfl rfl) (@Tropic.Op.subRow q7 q9 _)))
                                                                                           have q31 := Tropic.Lin.ofGood _ _ false q9 false _ _ q25 rfl
                                                                                           let q34 := Tropic.Step.one q7
                                                                                           have q38 := fun (q36 : Tropic.Good q7 false false q34) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q36)
                                                                                           have q54 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) q4 q5) => have q35 := (fun (q33 : ¬Tropic.Cmp q7 (Scale.res H (Scale.v G)) q34 q9) => q1
                                                                                             (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q38 :); have q41 := (fun
                                                                                             (q28 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q9 q10) => have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                             (Tropic.spot_intro q7 q11 16 q10 37 rfl rfl) q28 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 17)) q31 (Tropic.Pack.spot
                                                                                             (Nat.pow 37 16)) q30 :); (Tropic.Lin.finish q7 q11 false q9 false (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.spot_intro q7 q11 15 q9 37 rfl rfl)
                                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 17)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 16))))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q7 q11 _ 37 rfl rfl) q39 :) :); have q44 := (fun (q27 : ¬Tropic.Good q7 false false
                                                                                             (Tropic.Op.sub q7 q9 q8)) => have q42 := (Tropic.Op.maxComp q7 q8 (Tropic.Step.zero q7) q27 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                             (Classical.byContradiction q41) q39 q42 :) :); have q45 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q44) :);
                                                                                             have q46 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q7 q11 14 _ 37 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _
                                                                                             (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q25 q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) q46 :);
                                                                                             have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q24) _ q47 :); have q52 := (fun (q49 : Tropic.Good q7 true true q10) =>
                                                                                             have q50 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q7 q8 (Tropic.Step.zero q7)) q49 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                             (Classical.byContradiction q41) q39 q50 :) :); (Tropic.Lin.finish q7 q11 true q10 true (Tropic.Pack.spot (Nat.pow 37 16))
                                                                                                                                               (@Tropic.spot_intro _ _ 16 _ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0))
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot
                                                                                                                                               (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))) (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot
                                                                                                                                               (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7))
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))))
                                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8))
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))))))
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 3)))
                                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 12)))
                                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 13)))
                                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 17)))
                                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                               (Nat.pow 37 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) q48 0
                                                                                                                                               (@Tropic.checked q7 q11 _ 37 rfl rfl) q52 :)
                                                                                           exact Classical.byContradiction q54)
                                                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                                                           let q2 := j + j + 1
                                                                                           let q3 := toll v (z (q2 + 1))
                                                                                           let q4 := bill v cap (r 1) j + toll v (z q2) + (bill v cap (r 0) j + q3) - (bill v cap z (j + j) + toll v (z q2) + q3)
                                                                                           let q5 := bill v cap (r 1) j + bill v cap (r 0) j - bill v cap z (j + j)
                                                                                           have q6 := @Scale.instIsStrictOrderedRingR H
                                                                                           let q7 : Tropic.Kit := { K := Scale.R H, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
                                                                                           let q8 := q4 - q5
                                                                                           let q9 := max q8 0
                                                                                           let q10 := Tropic.Op.sub q7 q9 (Tropic.Step.zero q7)
                                                                                           let q11 : (Tropic.Basis q7) := { base := 37, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => bill v cap
                                                                                                                              (r 1) j) fun h => toll v (z q2)) (Tropic.fork q7 2 (fun h => bill v cap (r 1) j + toll v (z q2)) fun h =>
                                                                                                                              bill v cap (r 0) j)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q3) fun h => bill v cap (r 0) j + q3)
                                                                                                                              (Tropic.fork q7 6 (fun h => bill v cap (r 1) j + toll v (z q2) + (bill v cap (r 0) j + q3)) (Tropic.fork q7 7
                                                                                                                              (fun h => bill v cap z (j + j)) fun h => bill v cap z (j + j) + toll v (z q2))))) (Tropic.fork q7 12
                                                                                             (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => bill v cap z (j + j) + toll v (z q2) + q3) fun h => q4) (Tropic.fork q7 11 (fun h => bill v cap
                                                                                             (r 1) j + bill v cap (r 0) j) fun h => q5)) (Tropic.fork q7 14 (Tropic.fork q7 13 (fun h => q8) fun h => Tropic.Op.sub q7 q9 q8) (Tropic.fork q7 15
                                                                                             (fun h => q9) (Tropic.fork q7 16 (fun h => q10) fun h => Tropic.Step.zero q7)))) }
                                                                                           have q12 := Tropic.spot_intro q7 q11 7 (bill v cap z (j + j)) 37 rfl rfl
                                                                                           have q13 := Tropic.spot_intro q7 q11 1 (toll v (z q2)) 37 rfl rfl
                                                                                           have q14 := Tropic.spot_intro q7 q11 8 (bill v cap z (j + j) + toll v (z q2)) 37 rfl rfl
                                                                                           have q15 := @Eq.refl (Scale.R H) (bill v cap z (j + j) + toll v (z q2))
                                                                                           have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q15)
                                                                                           have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q11 _ _ q14 q3 _ (@Tropic.spot_intro q7 q11 4 q3 37 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro q7 q11 9 _ 37 rfl rfl) rfl)
                                                                                           have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 37 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro _ _ 6 _ 37 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                                                                           have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 0 _ 37 rfl rfl) _ _ q13 _ _
                                                                                             (@Tropic.spot_intro q7 q11 2 _ 37 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 3 _ 37 rfl rfl) q3 _
                                                                                             (@Tropic.spot_intro q7 q11 4 q3 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 5 _ 37 rfl rfl) rfl)
                                                                                           have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 0 _ 37 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro q7 q11 3 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 11 _ 37 rfl rfl) rfl)) _ (@Tropic.Lin.radd q7 q11 q5 _
                                                                                             (@Tropic.spot_intro q7 q11 12 q5 37 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q7 q11 11 _ 37 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                                                                                           have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q4 _ (@Tropic.spot_intro q7 q11 10 q4 37 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro q7 q11 9 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 6 _ 37 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ q20
                                                                                           have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 14 _ 37 rfl rfl) q8 _
                                                                                             (@Tropic.spot_intro q7 q11 13 q8 37 rfl rfl) q9 _ (@Tropic.spot_intro q7 q11 15 q9 37 rfl rfl) (@Tropic.Op.subRow q7 q9 q8)) _
                                                                                             (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q10 _ (@Tropic.spot_intro q7 q11 16 q10 37 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro q7 q11 17 _ 37 rfl rfl) q9 _ (@Tropic.spot_intro q7 q11 15 q9 37 rfl rfl) (@Tropic.Op.subRow q7 q9 _)))
                                                                                           have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q8 _ (@Tropic.spot_intro q7 q11 13 q8 37 rfl rfl) q5 _
                                                                                             (@Tropic.spot_intro q7 q11 12 q5 37 rfl rfl) q4 _ (@Tropic.spot_intro q7 q11 10 q4 37 rfl rfl) (@Tropic.Op.subRow q7 q4 q5))) _ q22
                                                                                           have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q18) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
                                                                                           have q25 := Tropic.spot_intro q7 q11 17 (Tropic.Step.zero q7) 37 rfl rfl
                                                                                           have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R H) (Tropic.Step.zero q7))
                                                                                           have q29 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q10 _
                                                                                             (@Tropic.spot_intro q7 q11 16 q10 37 rfl rfl) _ _ q25 q9 _ (Tropic.spot_intro q7 q11 15 q9 37 rfl rfl) (@Tropic.Op.subRow q7 q9 _)))
                                                                                           have q31 := Tropic.Lin.ofGood _ _ false q9 false _ _ q25 rfl
                                                                                           let q34 := Tropic.Step.one q7
                                                                                           have q38 := fun (q36 : Tropic.Good q7 false false q34) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q36)
                                                                                           have q54 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) q4 q5) => have q35 := (fun (q33 : ¬Tropic.Cmp q7 (Scale.res H (Scale.v G)) q34 q9) => q1
                                                                                             (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q38 :); have q41 := (fun
                                                                                             (q28 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q9 q10) => have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                             (Tropic.spot_intro q7 q11 16 q10 37 rfl rfl) q28 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 17)) q31 (Tropic.Pack.spot
                                                                                             (Nat.pow 37 16)) q30 :); (Tropic.Lin.finish q7 q11 false q9 false (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.spot_intro q7 q11 15 q9 37 rfl rfl)
                                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 17)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 16))))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q7 q11 _ 37 rfl rfl) q39 :) :); have q44 := (fun (q27 : ¬Tropic.Good q7 false false
                                                                                             (Tropic.Op.sub q7 q9 q8)) => have q42 := (Tropic.Op.maxComp q7 q8 (Tropic.Step.zero q7) q27 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                             (Classical.byContradiction q41) q39 q42 :) :); have q45 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q44) :);
                                                                                             have q46 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q7 q11 14 _ 37 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _
                                                                                             (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q25 q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) q46 :);
                                                                                             have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q24) _ q47 :); have q52 := (fun (q49 : Tropic.Good q7 true true q10) =>
                                                                                             have q50 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q7 q8 (Tropic.Step.zero q7)) q49 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                             (Classical.byContradiction q41) q39 q50 :) :); (Tropic.Lin.finish q7 q11 true q10 true (Tropic.Pack.spot (Nat.pow 37 16))
                                                                                                                                               (@Tropic.spot_intro _ _ 16 _ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0))
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot
                                                                                                                                               (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))) (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot
                                                                                                                                               (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7))
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))))
                                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8))
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))))))
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 3)))
                                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap
                                                                                                                                               (Tropic.Pack.spot (Nat.pow 37 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 12)))
                                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 13)))
                                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 17)))
                                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                               (Nat.pow 37 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) q48 0
                                                                                                                                               (@Tropic.checked q7 q11 _ 37 rfl rfl) q52 :)
                                                                                           exact Classical.byContradiction q54)))
  rw [v.bill_zero cap (by exact fun I => Plot.app (lr I) (legal_auto b I)),v.bill_zero cap (by exact fun I => Plot.app (lr I) (legal_auto (1 - b) I)),add_zero,add_zero,v.bill_zero cap lz] at e
  change v.bill cap (r b) m + v.bill cap (r (1-b)) m ≤ₐ[_] _
  have u : v.bill cap z (m+m) ≤ₐ[H.res G.v] _ := bill_merge cap mx rx ry mx.nn le_rfl
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := bill v cap (r b) m + bill v cap (r (1 - b)) m
   have q3 := FitsZ.add mx mx
   let q4 := bill v q3 x m + bill v q3 y m
   have q6 := @Scale.instIsStrictOrderedRingR H
   let q7 : Tropic.Kit := { K := Scale.R H, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   let q8 := q2 - q4
   let q9 := max q8 0
   let q10 := Tropic.Op.sub q7 q9 (Tropic.Step.zero q7)
   let q11 : (Tropic.Basis q7) := { base := 35, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (q2 - bill v cap z (m + m) - (0 - 0)) 0) fun h => Tropic.Step.one q7) (Tropic.fork q7 2 (fun h =>
                                      q9) fun h => q10)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q8) fun h => q4) (Tropic.fork q7 6 (fun h => q2) fun h => Tropic.Op.sub q7 q9 q8))) (Tropic.fork q7 11 (Tropic.fork q7 9
     (Tropic.fork q7 8 (fun h => Tropic.Step.zero q7) fun h => bill v cap z (m + m) - (bill v cap x m + bill v cap y m)) (Tropic.fork q7 10 (fun h => bill v cap z (m + m)) fun h => Tropic.Op.sub q7 (max (bill v cap z
     (m + m) - (bill v cap x m + bill v cap y m)) 0) (bill v cap z (m + m) - (bill v cap x m + bill v cap y m)))) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => max (bill v cap z (m + m) - (bill v cap x m + bill v cap y m)) 0) fun h =>
     q2 - bill v cap z (m + m)) (Tropic.fork q7 14 (fun h => 0 - 0) (Tropic.fork q7 15 (fun h => q2 - bill v cap z (m + m) - (0 - 0)) fun h => Tropic.Op.sub q7 (max (q2 - bill v cap z (m + m) - (0 - 0)) 0) (q2 - bill v cap z
     (m + m) - (0 - 0)))))) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 4 q8 35 rfl rfl) _ _ (Tropic.spot_intro q7 q11 5 q4 35 rfl rfl) _ _ (Tropic.spot_intro q7 q11 6 q2 35 rfl rfl) (Tropic.Op.subRow q7 q2 q4)
   have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q11 7 _ 35 rfl rfl) _ _ (Tropic.spot_intro q7 q11 4 q8 35 rfl rfl) _ _ (Tropic.spot_intro q7 q11 2 q9 35 rfl rfl) (Tropic.Op.subRow q7 q9 q8)
   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q10 _ (@Tropic.spot_intro q7 q11 3 q10 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 8 _ 35 rfl rfl) q9 _ (Tropic.spot_intro q7 q11 2 q9 35 rfl rfl)
     (@Tropic.Op.subRow q7 q9 _))) _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 9 _ 35 rfl rfl) q4 _ (Tropic.spot_intro q7 q11 5 q4 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 10 _ 35 rfl rfl) (@Tropic.Op.subRow q7 _ q4))
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 11 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 9 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 12 _ 35 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 13 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 10 _ 35 rfl rfl) q2 _ (Tropic.spot_intro q7 q11 6 q2 35 rfl rfl) (@Tropic.Op.subRow q7 q2 _))
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 14 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 13 _ 35 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _
     (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 16 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 0 _ 35 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 14 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 8 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 8 _ 35 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15) _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
   have q20 := Tropic.spot_intro q7 q11 8 (Tropic.Step.zero q7) 35 rfl rfl
   have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R H) (Tropic.Step.zero q7))
   let q24 := Tropic.Step.two q7
   have q25 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q10 _ (@Tropic.spot_intro q7 q11 3 q10 35 rfl rfl) _ _ q20 q9 _ (Tropic.spot_intro q7 q11 2 q9 35 rfl rfl) (@Tropic.Op.subRow q7 q9 _)))
   have q27 := Tropic.Lin.ofGood _ _ false q9 false _ _ q20 rfl
   have q42 := Tropic.spot_intro q7 q11 1 (Tropic.Step.one q7) 35 rfl rfl
   have q48 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q7 q11 11 _ 35 rfl rfl) (@Tropic.Op.maxX q7 _ _)
   have q51 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q7 q11 16 _ 35 rfl rfl) (@Tropic.Op.maxX q7 _ _)
   have q63 := Tropic.spot_intro q7 q11 0 (max (q2 - bill v cap z (m + m) - (0 - 0)) 0) 35 rfl rfl
   have q64 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.res H (Scale.v G)) (Tropic.Step.one q7) (max (q2 - bill v cap z (m + m) - (0 - 0)) 0)) (@Iff.refl _) e
   have q65 := Tropic.checked q7 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) 35 rfl rfl
   have q67 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) q2 q4) => have q30 := (fun (q29 : ¬Tropic.Cmp q7 (Scale.res H (Scale.v G)) (Tropic.Step.one q7) q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :);
     have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (@Tropic.Step.cmp_z q7 _ _ _ (@Iff.mp _ _ (@Iff.refl _) e)) :); have q33 := (fun (q23 : ¬Tropic.Cmp q7 q24 q9 q10) =>
     have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q11 3 q10 35 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 8)) q27 (Tropic.Pack.spot (Nat.pow 35 3)) q26 :);
     (Tropic.Lin.finish q7 q11 false q9 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q7 q11 2 q9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
     (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0
     (@Tropic.checked q7 q11 _ 35 rfl rfl) q31 :) :); have q36 := (fun (q22 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q9 q8)) => have q34 := (Tropic.Op.maxComp q7 q8 (Tropic.Step.zero q7) q22 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q33) q31 q34 :) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q7 q11 7 _ 35 rfl rfl) q37 :);
     have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q20 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q10 _ q19) _ q39 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q7 q11 2 q9 35 rfl rfl) (Classical.byContradiction q30) (@Tropic.Step.cmp_z q7 _ _ _ (@Iff.mp _ _ (@Iff.refl _) e))
     (Tropic.Mag.rootMark q7 (Scale.res H (Scale.v G))) :); have q46 := (fun (q41 : Tropic.Promo q7 true q10 (max (bill v cap z (m + m) - (bill v cap x m + bill v cap y m)) 0)) => have q44 := (Tropic.Mag.plus _ _ _ _ q43 _
     (@Tropic.Mag.plus q7 q11 _ _ (@Tropic.Mag.weak q7 q11 _ q24 q9 _ (Tropic.spot_intro q7 q11 2 q9 35 rfl rfl) q10 _ (Tropic.spot_intro q7 q11 3 q10 35 rfl rfl) (Classical.byContradiction q33) q31 (@Tropic.Mag.twoMark q7 _)) _
     (@Tropic.Mag.weak q7 q11 _ q24 q10 _ (Tropic.spot_intro q7 q11 3 q10 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 12 _ 35 rfl rfl) (@Tropic.Step.promo_cmp q7 q10 _ _ q41) (@Tropic.Step.cmp_link q7 q24 q9 q10
     (Classical.byContradiction q33) q31) (@Tropic.Mag.twoMark q7 _))) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q11 12 _ 35 rfl rfl) _ _ q42 (@Iff.mp _ _ (@Iff.refl _) u) (@Tropic.Step.cmp_link q7 q24 q10 _
     (@Tropic.Step.promo_cmp q7 q10 _ _ q41) (@Tropic.Step.cmp_link q7 q24 q9 q10 (Classical.byContradiction q33) q31)) _ q44 (@Tropic.checked q7 q11 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :);
     have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q11 12 _ 35 rfl rfl) q46 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) q47 (Tropic.Pack.spot
     (Nat.pow 35 11)) q48 :); have q57 := (fun (q54 : Tropic.Good q7 true true q10) => have q55 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q7 q8 (Tropic.Step.zero q7)) q54 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q33) q31 q55 :) :); have q59 := (fun (q5 : ¬Tropic.Promo q7 true q10 (max (q2 - bill v cap z (m + m) - (0 - 0)) 0)) => have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q7 q11 0 _ 35 rfl rfl) q5 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q50 (Tropic.Pack.spot (Nat.pow 35 16)) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ q40 _
     (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) :); (Tropic.Lin.finish q7 q11 true q10 true (Tropic.Pack.spot (Nat.pow 35 3)) (@Tropic.spot_intro q7 _ 3 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
     (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15))
     (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 0))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 12))) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot (Nat.pow 35 16))))) q53 0 (@Tropic.checked q7 q11 _ 35 rfl rfl) q57 :) :);
     have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 :); have q62 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.plus q7 q11 _ _
     (@Tropic.Mag.weak q7 q11 _ q24 q9 _ (Tropic.spot_intro q7 q11 2 q9 35 rfl rfl) q10 _ (Tropic.spot_intro q7 q11 3 q10 35 rfl rfl) (Classical.byContradiction q33) q31 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q11 _ q24 q10 _
     (Tropic.spot_intro q7 q11 3 q10 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 0 _ 35 rfl rfl) q60 q61 (@Tropic.Mag.twoMark q7 _))) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q42 q64
     (Tropic.Step.cmp_link _ q24 _ _ q60 q61) _ q62 q65 :); (Tropic.Mag.finish _ _ q66 :)
   exact Classical.byContradiction q67)

theorem near_round {a} {X Y Z : O.Flag}
    (rx : v.Reads x m a X) (ry : v.Reads y m a Y) (h : b = 0 ∨ b = 1)
    (rz : v.Reads (v.roundMerge mx x y b) m a Z) :
    Z.d (X.mid Y) ≤ O.dim.sqrt := by
  let c : ℝˢ := b/2
  have p : 0 ≤ c ∧ c ≤ 1 := by unfold c; rcases h with rfl|rfl <;> norm_num
  have mc : G.Mod c := by (set_option backward.isDefEq.respectTransparency false in
                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                           let q5 := Tropic.Step.one q4
                           have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                           have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => c) fun h => Tropic.Op.sub q4 c q5) }) 0 q5 7 rfl rfl
                           have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => c) fun h => Tropic.Op.sub q4 c q5) }) 2 (Tropic.Op.sub q4 c q5) 7 rfl rfl
                           have q11 := @Iff.mp (c ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 c q5)) (Tropic.Op.leSub q4 c q5) (And.right p)
                           have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => c) fun h => Tropic.Op.sub q4 c q5) }) 1 c 7 rfl rfl
                           have q21 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => c) fun h => Tropic.Op.sub q4 c q5) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                           have q23 := fun (q1 : ¬Scale.Mod G c) => have q16 := (fun (q14 : Tropic.Good q4 true true c) => Tropic.Step.cmp_z q4 (Scale.v G) c q5 q1 (Tropic.Step.sign_zero q4 c (And.left p) q14) :); have q18 := (fun
                             (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) c q5) => have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q8) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ c _ _ _ q10 q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ c _ (@Tropic.Lin.radd q4 _ _ _
                             (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) c _ (@Tropic.spot_intro q4 _ 1 c 7 rfl rfl) (@Tropic.Op.subRow q4 c q5))) _ q12 :); (Tropic.Lin.finish q4
                             ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => c) fun h => Tropic.Op.sub q4 c q5) }) true c true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 c 7 rfl rfl)
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q13 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q16 :) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q9
                             (Classical.byContradiction q18) (Tropic.Step.cmp_z q4 (Scale.v G) c q5 q1) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q19 q1 q7 _ q20 q21 :);
                             (Tropic.Mag.finish _ _ q22 :)
                           exact Classical.byContradiction q23)
  let M := X.mid Y
  have eq : Z = (M.shift c mc).zfloor := by
    refine rz.box.integral.ext (Flag.integral_zfloor _) (fun t => ?_)
    obtain ⟨i,rfl⟩ : ∃ i, t = a+i := ⟨t-a,by ring⟩
    rw [←rz.cut, roundMerge,(rx.merge ry mx).cut,Flag.cut_zfloor,hceil_coe,Flag.cut_shift]
    unfold M Flag.mid c; rw [Flag.cut_scale (by norm_num)]
    push_cast
    congr 1; ring
  rw [eq]
  obtain ⟨F,x,_⟩ := M.ordered_frame
  have bd i : |(x.shift c mc).zfloor.val i - x.val i| ≤ 1 := by
    simp
    generalize x.val i = t; generalize c = u at *
    (suffices q0 : ∀ (x38 : ℝ), (0 ≤ x38 ∧ x38 ≤ 1) → ∀ (x40 : ℝ), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Int.cast ⌊x40 + x38⌋ - x40)) 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        let q15 : (Hy ℝ) := hintCast (hfloor (t + u))
        let q16 := q15 - t
        have q17 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q16
        have q25 := fun (q18 : ShelfModel.Stage) => have q23 := (fun (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q18 q16 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q16 _ q19 (@Transfer.Prog.models_empty q18) q20 :);
          have q22 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q21 (@Transfer.tr_std q18 Type ℝ) :); (Transfer.doneBase q18 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℝ) q23 :)
        have q26 := @hintCast._proof_1 ℝ Real.instIntCast (hfloor (t + u))
        have q50 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q48 := (fun (q2 : ShelfModel.Sample → ℝ)
          (q3 : Rep q1 u q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ u _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ u _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q8 (@Transfer.tr_std q1 ℝ 1) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q9 :); have q46 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q11.run i) ∧ q2 (q11.run i) ≤ 1) => have q44 := (fun (q13 : ShelfModel.Sample → ℝ) (q14 : Rep q11.stage t q13) =>
          have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q13 (@Transfer.Prog.models_empty q11.stage) q14 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ u _ (fun i => q2 (q11.run i)) q27 (Rep.reidx q3 q11) :);
          have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd t u) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (t + u) _ (fun i => q13 i + q2 (q11.run i))
          (@Transfer.Prog.models_empty q11.stage) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 (t + u)) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor (t + u)) _ (fun i =>
          ⌊q13 i + q2 (q11.run i)⌋) (@Transfer.Prog.models_empty q11.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q15 _ (fun i => Int.cast ⌊q13 i + q2 (q11.run i)⌋) (@Transfer.Prog.models_empty q11.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q32) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q13 q33 q14 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q15 t) _ q34 :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q16 _ (fun i => Int.cast ⌊q13 i + q2 (q11.run i)⌋ - q13 i) (@Transfer.Prog.models_empty q11.stage) q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q25) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q16|) _ (fun i => |Int.cast ⌊q13 i + q2 (q11.run i)⌋ - q13 i|) (@Transfer.Prog.models_empty q11.stage)
          (Transfer.rep_rewrite _ _ _ q17 _ _ q37) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q38 (@Transfer.tr_std q11.stage ℝ 1) :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q39 :); have q42 := (fun (q41 : ShelfModel.Sample) => q0 _ (q12 q41) (q13 q41) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q40 q42) :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q11.stage Type ℝ) q44 :) :); (Transfer.dischargeProof _ _ _ p _ (Transfer.tr_and _ _ _ _ q7 q10) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q48 :)
        exact Transfer.doneClose _ _ q50); clear t u p mc eq; intro u p t); rw [abs_le]
    constructor <;> linarith only [p,Int.floor_le (t+u),Int.lt_floor_add_one (t+u)]
  have e := (x.shift c mc).zfloor.d_sq_bound x 1 G.mod_one bd
  change _ ≤ O.dim.sqrt
  apply le_of_sq_le_sq _ (O.dim.sqrt_props.1)
  rw [O.dim.sqrt_props.2]
  exact le_trans (by simpa using e) (le_max_left ..)

end OAI.NumberTheory.RankCircuits.XTR.Vertical
