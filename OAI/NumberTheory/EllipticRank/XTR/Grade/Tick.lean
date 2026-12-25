-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Bins

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Bins
variable (g : Bins G)

/- Geometry of cells. -/

theorem legal_line2 : Legal (fun (p : g.Shift) (i : g.Row) => g.line p (hval i)) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_line g J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                                                         (legal_ieval_const r J_1) (plot_id J_1)))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (g.n + 1)) J_1) ‹Plot x_1›))

def mark (p j : ℕˢ) : ℝˢ :=
  if j < g.n then g.a + j*g.h + p*g.error else g.b

theorem legal_mark : Legal g.mark := by unfold mark; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push
                                          ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) ‹Plot x_1›) (legal_auto g.n J_1))) (Transfer.Prog.plot_read
                                          ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                          (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                          (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty g.a) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2)
                                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ)
                                          (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) ‹Plot x_1›))) (legal_auto g.h J_1)))))) (Transfer.Prog.plot_read
                                          ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                          (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1)
                                          (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (legal_auto (error g) J_1))))) (legal_auto (b g) J_1)

private theorem mark_cast (p : g.Shift) (j : ℕˢ) :
    g.mark (hval p) j = if j < g.n then g.line p j else g.b := rfl

private theorem mark_step (p j : ℕˢ) (h : j < g.n) :
    g.mark (p+1) j = g.mark p j + g.error := by
  simp only [mark,h,↓reduceIte]
  push_cast; ring

private theorem mark_next (j : ℕˢ) : g.mark g.k j = g.mark 0 (j+1) := by
  have e : (g.k : ℝˢ)*g.error = g.h := mul_div_cancel₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                              have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) (hnatCast g.k)) (Tropic.fork q4 1 (fun h => hnatCast g.k)
                                                                fun h => Tropic.Step.one q4) }) 1 (hnatCast g.k) 7 rfl rfl
                                                              have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) (hnatCast g.k)) (Tropic.fork q4 1 (fun h => hnatCast g.k)
                                                                fun h => Tropic.Step.one q4) }) 0 (Tropic.Op.sub q4 (Tropic.Step.one q4) (hnatCast g.k)) 7 rfl rfl
                                                              have q10 := Tropic.Op.leSub q4 (Tropic.Step.one q4) (hnatCast g.k)
                                                              have q11 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hnatCast g.k)) (Tropic.Good q4 true true (Tropic.Op.sub q4 (Tropic.Step.one q4) (hnatCast g.k))) q10 (@k_ge G g)
                                                              have q12 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q4) _ _ _ q9 q11
                                                              have q16 := fun (q1 : @Not (@Ne (Hy ℝ) (hnatCast g.k) 0)) => have q5 := (fun (q2 : ¬Tropic.Good q4 false false (hnatCast g.k)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :);
                                                                have q6 := (Tropic.Step.of_zero q4 (hnatCast g.k) true (Classical.byContradiction q5) :); have q8 := (Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q4) _ _ _ q7 q6 :);
                                                                have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q12 :);
                                                                have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                                                                (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q13 :);
                                                                (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q14 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                              exact Classical.byContradiction q16))
  unfold mark
  by_cases h : j < g.n
  · rw [if_pos h,e]
    split
    · push_cast; ring
    · rename_i d
      have l : j+1=g.n := by (suffices q0 : ∀ (x7 : ℕ), ∀ (capture : ℕ), (x7 < capture) → (@Not (@LT.lt ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x7 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) capture)) → @Eq ℕ (@HAdd.hAdd ℕ ℕ ℕ _ x7 (@OfNat.ofNat ℕ
                                (nat_lit 1) One.toOfNat1)) capture from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q27 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 g.n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.n _ q4 q6 q5 :);
                                   have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q26 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                                   have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _
                                   (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat j 1) _ q12 :);
                                   have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                   (fixed ℕ) _ g.n _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q24 := (fun (q17 : Reidx q9.stage)
                                   (q18 : ∀ (i : ShelfModel.Sample), ¬q2 (q9.run (q17.run i)) + 1 < q4 (q9.run (q17.run i))) => have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat j 1) _
                                   (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ j _ (Rep.reidx q3 q9) q17)) (@Transfer.tr_std _ ℕ _)) :);
                                   have q20 := (Transfer.tr_eq _ _ _ _ _ _ q19 (Rep.reidx (Rep.reidx q5 q9) q17) :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 _ _ (q10 (q17.run q21)) (q18 q21) :); (Transfer.doneBase q17.stage _
                                   (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeProof _ _ _ d _ (Transfer.tr_not _ _ q16) q24 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q1 Type ℕ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :)
                                 exact Transfer.doneClose _ _ q31); clear j h d; intro j capture h d); omega
      unfold b; rw [←l]; push_cast; ring
  · rw [if_neg h,if_neg (by (suffices q0 : ∀ (x6 : ℕ), ∀ (capture : ℕ), (¬x6 < capture) → @Not (@LT.lt ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x6 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) capture) from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q22 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 g.n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.n _ q4 q6 q5 :);
                                  have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q20 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), ¬q2 (q9.run i) < q4 (q9.run i)) =>
                                  have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                  ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat j 1) _ q12 :);
                                  have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                  (fixed ℕ) _ g.n _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q18 := (fun (q17 : ShelfModel.Sample) => q0 _ _
                                  (q10 q17) :); have q19 := (Transfer.finish _ _ (Transfer.tr_not _ _ q16) q18 :); (Transfer.doneBase q9.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q8) q20 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
                                exact Transfer.doneClose _ _ q26); clear j h; intro j capture h); omega)]

private theorem telescope (F : ℝˢ → G.R) (l : Legal F) :
    Scale.sum (fun p : g.Shift => Scale.sum (fun i : g.Row =>
      F (g.mark (hval p + 1) (hval i)) - F (g.mark (hval p) (hval i)))) =
      F g.b - F g.a := by
  have a : g.mark 0 0 = g.a := by
    unfold mark
    split
    · simp
    · rename_i h; have : g.n = 0 := by (suffices q0 : ∀ (capture : ℕ), (@Not (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture)) → @Eq ℕ capture (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q16 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                             have q14 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _
                                             (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q12 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), ¬0 < q2 (q7.run i)) => have q9 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q7)
                                             (@Transfer.tr_std q7.stage ℕ 0) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q8 q10)) :); (Transfer.doneBase q7.stage _ q11 :) :);
                                             (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q6) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
                                           exact Transfer.doneClose _ _ q16); clear h; intro capture h); omega
      simp [b,this]
  have b : g.mark 0 (g.n+1) = g.b := by rw [mark,if_neg (by (suffices q0 : ∀ (capture : ℕ), @Not (@LT.lt ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) capture) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.n q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@instAddHy._proof_1 ℕ instAddNat g.n 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
                                                                  (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (g.n + 1) _ (fun i => q2 i + 1)
                                                                  (@Transfer.Prog.models_empty q1) q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.n _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                  ρ.1.2 < ρ.2) _ _ q6 :); have q9 := (Transfer.finish _ _ (Transfer.tr_not _ _ q7) (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                                                exact Transfer.doneClose _ _ q12); intro capture); omega)]
  rw [← a, ← b]
  have d : Legal (fun j => F (g.mark 0 j)) := by exact fun I => plot_fun fun J r x a => Plot.app (l J) (Plot.app (Plot.app (legal_mark g J) (legal_auto 0 J)) ‹Plot x›)
  rw [← d.sum_step]
  (suffices q0 : ∀ (i : NSA.Obj.El (Row g)), (Scale.sum fun (i_1 : NSA.Obj.El (Shift g)) => F (mark g (hval i_1 + OfNat.ofNat (nat_lit 1)) (hval i)) - F (mark g (hval i_1) (hval i))) = F (mark g (OfNat.ofNat (nat_lit 0))
     (hval i + OfNat.ofNat (nat_lit 1))) - F (mark g (OfNat.ofNat (nat_lit 0)) (hval i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q5 : (Space.{1}) := internalSpace Dyn
      let q8 := g.n + 1
      have q10 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
      let q11 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q8
      let q18 := Space.witness q5
      have q20 := @instSmallRow G g
      have q21 := @Scale.small_hFinite _ _ q20
      let q22 := HMeasure.count (HFinset.univ (Row g))
      have q23 := @testable_sub _ (HFinset.pred (HFinset.univ (Row g))) (@Scale.Small.testable _ _ q20)
      have q24 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q23
      have q25 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q20)
      have q27 := fun (q1 : NSA.Obj.El (Shift g)) => have q17 := (fun (q2 : Probe) (q3 : NSA.Obj.El q2.obj → NSA.Obj.El (Row g)) (q4 : Plot q3) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval q1 + 1) q2 :);
        have q9 := (fun (q7 : NSA.Obj.El q2.obj) => @hval._proof_1 q8 (q3 q7) :); have q12 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ q10 q11 q2) q4 :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_mark G g q2) q6) (fun i => hval (q3 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); have q14 := (Plot.app (@Scale.legal_sub G q2) (Plot.app (l q2) q13) :); have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ))
        (hval q1) q2 :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mark G g q2) q15) (fun i => hval (q3 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); (Plot.app q14 (Plot.app (l q2) q16) :) :); have q19 := (@legal_fun
        (NSA.Obj.El (Row g)) (fun x => Scale.R G) q5 q18 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => F (mark g (hval q1 + 1) (hval i)) - F (mark g (hval q1) (hval i))) q17 :);
        (@Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval q22) (fun i => F (mark g (hval q1 + 1) (hval i)) - F (mark g (hval q1) (hval i))) q19 :)
      have q56 := fun (q28 : Probe) (q29 : NSA.Obj.El q28.obj → NSA.Obj.El (Shift g)) (q30 : Plot q29) => have q54 := (fun (q31 : Probe) (q32 : NSA.Obj.El (Arr q31.obj q28.obj)) (q33 : NSA.Obj.El q31.obj → NSA.Obj.El (Row g))
        (q34 : Plot q33) => have q37 := (fun (q35 : NSA.Obj.El q31.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q29 (ieval q32 q35))) 1 :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
        (Option Unit))) Transfer.Prog.empty q31 :); have q40 := (fun (q39 : NSA.Obj.El q31.obj) => @hval._proof_1 g.k (q29 (ieval q32 q39)) :); have q41 := (@legal_auto _ _ _ q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty g.k) q31 :); have q42 := (Plot.app (@legal_ieval_const q31.obj q28.obj q32 q31) (plot_id q31) :); have q43 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q41 (Plot.app (Plot.asLegal q30 q31) q42) :);
        have q44 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q29 (ieval q32 i))) q38 (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q43) :); have q45 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q31 :);
        have q46 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q44 q45) :); have q48 := (fun (q47 : NSA.Obj.El q31.obj) => @hval._proof_1 q8 (q33 q47) :); have q49 := (Transfer.Prog.plot_push _
        (fun ρ => Fin ρ.2) (@legal_auto _ _ _ q10 q11 q31) q34 :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mark G g q31) q46) (fun i => hval (q33 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q49) :); have q51 := (Plot.app
        (@Scale.legal_sub G q31) (Plot.app (l q31) q50) :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_mark G g q31) (fun i => hval (q29 (ieval q32 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q43) :);
        have q53 := (@Plot.app _ _ _ _ _ _ _ _ q52 (fun i => hval (q33 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q49) :); (Plot.app q51 (Plot.app (l q31) q53) :) :);
        (@plot_fun q28 (fun i => NSA.Obj.El (Row g)) (fun i x => Scale.R G) q5 q18 (fun i => instLawElInternalSpaceDyn (Row g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => F (mark g (hval (q29 i) + 1) (hval i_1)) - F
           (mark g (hval (q29 i)) (hval i_1))) q54 :)
      have q57 := @legal_fun (NSA.Obj.El (Shift g)) (fun x => NSA.Obj.El (Row g) → Scale.R G) q5 (Space.hom q5 q18) (instLawElInternalSpaceDyn (Shift g)) (fun x => instLawForallHom) (fun i i_1 => F (mark g (hval i + 1) (hval i_1)) - F
        (mark g (hval i) (hval i_1))) q56
      have q58 := @instSmallShift G g
      have q59 := @Scale.small_hFinite _ _ q58
      have q60 := @testable_sub _ (HFinset.pred (HFinset.univ (Shift g))) (@Scale.Small.testable _ _ q58)
      have q61 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q60
      have q62 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q58)
      have q63 := @Sums.exchange _ _ _ _ _ _ Scale.sum (instExchangeRElRevalOfSlimSupport q22 (HMeasure.count (HFinset.univ (Shift g)))) _ _ q27 q57
      have q79 := fun (q64 : Probe) (q65 : NSA.Obj.El q64.obj → NSA.Obj.El (Row g)) (q66 : Plot q65) => have q69 := (fun (q67 : NSA.Obj.El q64.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q65 q67)) 1 :); have q70 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q64 :); have q72 := (fun (q71 : NSA.Obj.El q64.obj) => @hval._proof_1 q8 (q65 q71) :); have q73 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2)
        (@legal_auto _ _ _ q10 q11 q64) q66 :); have q74 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q65 i)) q70 (@Transfer.Prog.plot_read _ _ _ _ _ _ q72 q73) :); have q75 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) 1 q64 :); have q76 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q69 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q74 q75) :); have q77 := (Plot.app (@Scale.legal_sub G q64) (Plot.app (d q64) q76) :);
        have q78 := (@Plot.app _ _ _ _ _ _ _ _ (d q64) (fun i => hval (q65 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q72 q73) :); (Plot.app q77 q78 :)
      have q80 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) q5 q18 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => F (mark g 0 (hval i + 1)) - F (mark g 0 (hval i))) q79
      have q81 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval q22) (fun i => F (mark g 0 (hval i + 1)) - F (mark g 0 (hval i))) q80
      have q82 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q24 q25 _ (@instSupportCount (Row g) (HFinset.univ (Row g)))
      have q83 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q63 q81 True.intro q0))
  intro i
  rw [← g.mark_next]
  exact (show Legal (fun p => F (g.mark p (hval i))) by exact fun I => plot_fun fun J r x a => Plot.app (l J) (Plot.app (Plot.app (legal_mark g J) ‹Plot x›) (legal_auto (hval i) J))).sum_step g.k

theorem fee (f : g.Shift → G.R) (l : Legal f) :
    g.ht * ravg f = Scale.sum (fun p => g.err * f p) := by
  have c : hcard g.Shift = g.k := by (suffices q0 : ∀ (capture : ℕ), Nat.card (Fin capture) = capture from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.k _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                           (Shift g) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Shift g)) _ q6 :); have q9 := (Transfer.finish _ _
                                           (Transfer.tr_eq _ _ (hcard (Shift g)) _ _ _ q7 q3) (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                         exact Transfer.doneClose _ _ q12); intro capture); simp
  have d : g.ht / G.res (hcard g.Shift) = g.err := by
    rw [c]
    unfold ht err error
    exact (Scale.res_div g.mh g.mk' (by (set_option backward.isDefEq.respectTransparency false in
                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                         let q6 := Tropic.Step.one q5
                                         have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => hnatCast g.k) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Op.sub q5 q6 (hnatCast g.k)) }) 0
                                           (hnatCast g.k) 7 rfl rfl
                                         have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => hnatCast g.k) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Op.sub q5 q6 (hnatCast g.k)) }) 2 (Tropic.Op.sub q5 q6
                                           (hnatCast g.k)) 7 rfl rfl
                                         have q11 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hnatCast g.k)) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 (hnatCast g.k))) (Tropic.Op.leSub q5 q6 (hnatCast g.k)) (@k_ge G g)
                                         have q15 := fun (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q6 (hnatCast g.k)) => have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                           (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q10 q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _
                                           (@Tropic.Lin.ofZero q5 _ _ q6 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 1 q6 7 rfl rfl)
                                           (@Tropic.Op.subRow q5 q6 _))) _ q12 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q6 7 rfl rfl) _ q13 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.pos_one q5) :)
                                         have q17 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => hnatCast g.k) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Op.sub q5 q6 (hnatCast g.k)) }) 1 q6 7 rfl rfl
                                         have q19 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => hnatCast g.k) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Op.sub q5 q6 (hnatCast g.k)) }) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 7 1))))) 7 rfl rfl
                                         have q21 := fun (q1 : ¬¬Scale.Tiny G (hnatCast g.k)) => have q3 := (fun (q2 : ¬¬Grow (Scale.v G) 1 (hnatCast g.k)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q7 := (@Iff.mp _ (¬Tropic.Cmp q5
                                           (Scale.v G) q6 (hnatCast g.k)) (@Iff.refl _) (Classical.byContradiction q3) :); have q16 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q7) :);
                                           have q18 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q9 (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                           have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q17 q7 q16 _ q18 q19 :); (Tropic.Mag.finish _ _ q20 :)
                                         exact Classical.byContradiction q21))).symm
  rw [ravg, rexpect_unif l, ← mul_div_assoc,mul_div_right_comm,d]
  (suffices q0 : ∀ (i : NSA.Obj.El (Shift g)), err g * f i = err g * f i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := Shift g
      have q5 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => Plot.app (l q1) q4
      have q6 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) q5
      have q7 := @instSmallShift G g
      have q8 := @Scale.small_hFinite _ _ q7
      let q9 := HFinset.univ q3
      have q10 := @testable_sub _ (HFinset.pred q9) (@Scale.Small.testable _ _ q7)
      have q11 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q10
      have q12 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q7)
      have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q9)) (fun i => f i) q6
      have q19 := fun (q14 : Probe) (q15 : NSA.Obj.El q14.obj → NSA.Obj.El q3) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (err g) q14 :); (Plot.app (Plot.app (@Scale.legal_mul G q14) q17) (Plot.app
        (l q14) q16) :)
      have q20 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => err g * f i) q19
      have q21 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q9)) (fun i => err g * f i) q20
      have q22 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q12 _ (@instSupportCount q3 q9)
      have q23 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.mul_left _ (err g) q13) q21 True.intro q0)); intro; rfl

set_option maxHeartbeats 4000000 in
/-- Discrete quadrature with a BV error bound. -/
theorem quadrature (F P : ℝˢ → G.R) (r : g.Shift → g.Row → G.R)
    (h : ∀ p i, hval i < g.n →
      ∀ t, t = g.line p (hval i) → g.a ≤ t → t + g.error ≤ g.b →
        |g.err * r p i - (F (t+g.error)-F t)| ≤ P t - P (t+g.error))
    (stop : ∀ p i, ¬ hval i < g.n → r p i = 0)
    (l : Legal F) (m : Legal P) (n : Legal r) :
    |g.ht * ravg (fun p => Scale.sum (r p)) - (F g.b - F g.a)| ≤ P g.a - P g.b := by
  rw [g.fee (l := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J) (legal_auto (Row g) J)) (plot_proof fun i => instSmallRow g)) (Plot.app (n J) ‹Plot x›)) (fun p => Scale.sum
    (r p)), ← g.telescope F l,
    ← neg_sub (P g.b), ← g.telescope P m]
  suffices s : ∀ p i, |g.err * r p i - (F (g.mark (hval p+1) (hval i)) -
      F (g.mark (hval p) (hval i)))| ≤ -(P (g.mark (hval p+1) (hval i)) -
      P (g.mark (hval p) (hval i))) by
    rw [abs_le]
    constructor <;> (first
                     | (suffices qqq0 : ∀ (i : NSA.Obj.El (Shift g)), (- -Scale.sum fun (i_1 : NSA.Obj.El (Row g)) => P (mark g (hval i + OfNat.ofNat (nat_lit 1)) (hval i_1)) - P (mark g (hval i) (hval i_1))) ≤ err g * Scale.sum (r i) - Scale.sum fun (i_1 : NSA.Obj.El (Row g)) => F (mark g (hval i + OfNat.ofNat (nat_lit 1)) (hval i_1)) - F (mark g (hval i) (hval i_1)) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           let qq3 := Shift g
                           let qq5 : (Space.{1}) := internalSpace Dyn
                           have qq20 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                           let qq29 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (g.n + 1)
                           let qq36 := Space.witness qq5
                           have qq38 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El qq3) (qq4 : Plot qq2) => have qq6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) qq1 :); have qq8 := (fun
                             (qq7 : NSA.Obj.El qq1.obj) => @instSmallRow G g :); have qq9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G qq1) qq6) qq8 (plot_proof qq8) :); have qq35 := (fun (qq10 : Probe) (qq11 : NSA.Obj.El
                             (Arr qq10.obj qq1.obj)) (qq12 : NSA.Obj.El qq10.obj → NSA.Obj.El (Row g)) (qq13 : Plot qq12) => have qq16 := (fun (qq14 : NSA.Obj.El qq10.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (qq2
                             (ieval qq11 qq14))) 1 :); have qq17 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty qq10 :); have qq19 := (fun (qq18 : NSA.Obj.El qq10.obj) => @hval._proof_1 g.k (qq2
                             (ieval qq11 qq18)) :); have qq21 := (@legal_auto _ _ _ qq20 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.k) qq10 :); have qq22 := (Plot.app
                             (@legal_ieval_const qq10.obj qq1.obj qq11 qq10) (plot_id qq10) :); have qq23 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) qq21 (Plot.app (Plot.asLegal qq4 qq10) qq22) :);
                             have qq24 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (qq2 (ieval qq11 i))) qq17 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq19 qq23) :); have qq25 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                             (fixed ℕ)) 1 qq10 :); have qq26 := (@Transfer.Prog.plot_read _ _ _ _ _ _ qq16 (Transfer.Prog.plot_push _ (fun ρ => ℕ) qq24 qq25) :); have qq28 := (fun (qq27 : NSA.Obj.El qq10.obj) => @hval._proof_1 (g.n + 1)
                             (qq12 qq27) :); have qq30 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ qq20 qq29 qq10) qq13 :); have qq31 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mark G g qq10) qq26) (fun i =>
                             hval (qq12 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq28 qq30) :); have qq32 := (Plot.app (@Scale.legal_sub G qq10) (Plot.app (m qq10) qq31) :); have qq33 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_mark G g qq10)
                             (fun i => hval (qq2 (ieval qq11 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq19 qq23) :); have qq34 := (@Plot.app _ _ _ _ _ _ _ _ qq33 (fun i => hval (qq12 i))
                             (@Transfer.Prog.plot_read _ _ _ _ _ _ qq28 qq30) :); (Plot.app qq32 (Plot.app (m qq10) qq34) :) :); have qq37 := (@plot_fun qq1 (fun i => NSA.Obj.El (Row g)) (fun i x => Scale.R G) qq5 qq36 (fun i =>
                             instLawElInternalSpaceDyn (Row g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => P (mark g (hval (qq2 i) + 1) (hval i_1)) - P (mark g (hval (qq2 i)) (hval i_1))) qq35 :);
                             (Plot.app qq9 qq37 :)
                           have qq39 := @instSmallRow G g
                           have qq40 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) qq5 qq36 (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El qq3) => Scale.sum fun
                             (i_1 : NSA.Obj.El (Row g)) => P (mark g (hval i + OfNat.ofNat (nat_lit 1)) (hval i_1)) - P (mark g (hval i) (hval i_1))) qq38
                           have qq41 := @instSmallShift G g
                           have qq42 := @Scale.small_hFinite _ _ qq41
                           let qq43 := HMeasure.count (HFinset.univ qq3)
                           have qq44 := @testable_sub _ (HFinset.pred (HFinset.univ qq3)) (@Scale.Small.testable _ _ qq41)
                           have qq45 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq44
                           have qq46 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qq41)
                           have qq47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) Scale.sum (instSummatorRElReval qq43) (fun (i : NSA.Obj.El qq3) => Scale.sum fun (i_1 : NSA.Obj.El (Row g)) => P (mark g (hval i + OfNat.ofNat
                             (nat_lit 1)) (hval i_1)) - P (mark g (hval i) (hval i_1))) qq40
                           have qq57 := fun (qq48 : Probe) (qq49 : NSA.Obj.El qq48.obj → NSA.Obj.El qq3) (qq50 : Plot qq49) => have qq51 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (err g) qq48 :); have qq52 := (@legal_auto _ _ _
                             (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) qq48 :); have qq54 := (plot_proof (fun (qq53 : NSA.Obj.El qq48.obj) => qq39) :); have qq55 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                             (@Scale.legal_sum.{0} G qq48) qq52) (fun (qq53 : NSA.Obj.El qq48.obj) => qq39) qq54 :); (Plot.app (Plot.app (@Scale.legal_mul G qq48) qq51) (Plot.app qq55 (Plot.app (n qq48) qq50)) :)
                           have qq58 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) qq5 qq36 (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => err g * Scale.sum (r i)) qq57
                           have qq59 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) Scale.sum (instSummatorRElReval qq43) (fun i => err g * Scale.sum (r i)) qq58
                           have qq92 := fun (qq60 : Probe) (qq61 : NSA.Obj.El qq60.obj → NSA.Obj.El qq3) (qq62 : Plot qq61) => have qq63 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) qq60 :);
                             have qq65 := (plot_proof (fun (qq64 : NSA.Obj.El qq60.obj) => qq39) :); have qq66 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G qq60) qq63) (fun (qq64 : NSA.Obj.El qq60.obj) => qq39) qq65 :);
                             have qq90 := (fun (qq67 : Probe) (qq68 : NSA.Obj.El (Arr qq67.obj qq60.obj)) (qq69 : NSA.Obj.El qq67.obj → NSA.Obj.El (Row g)) (qq70 : Plot qq69) => have qq73 := (fun (qq71 : NSA.Obj.El qq67.obj) =>
                             @instAddHy._proof_1 ℕ instAddNat (hval (qq61 (ieval qq68 qq71))) 1 :); have qq74 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty qq67 :); have qq76 := (fun
                             (qq75 : NSA.Obj.El qq67.obj) => @hval._proof_1 g.k (qq61 (ieval qq68 qq75)) :); have qq77 := (@legal_auto _ _ _ qq20 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.k) qq67 :);
                             have qq78 := (Plot.app (@legal_ieval_const qq67.obj qq60.obj qq68 qq67) (plot_id qq67) :); have qq79 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) qq77 (Plot.app (Plot.asLegal qq62 qq67) qq78) :);
                             have qq80 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (qq61 (ieval qq68 i))) qq74 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq76 qq79) :); have qq81 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                             (fixed ℕ)) 1 qq67 :); have qq82 := (@Transfer.Prog.plot_read _ _ _ _ _ _ qq73 (Transfer.Prog.plot_push _ (fun ρ => ℕ) qq80 qq81) :); have qq84 := (fun (qq83 : NSA.Obj.El qq67.obj) => @hval._proof_1 (g.n + 1)
                             (qq69 qq83) :); have qq85 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ qq20 qq29 qq67) qq70 :); have qq86 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mark G g qq67) qq82) (fun i =>
                             hval (qq69 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq84 qq85) :); have qq87 := (Plot.app (@Scale.legal_sub G qq67) (Plot.app (l qq67) qq86) :); have qq88 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_mark G g qq67)
                             (fun i => hval (qq61 (ieval qq68 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq76 qq79) :); have qq89 := (@Plot.app _ _ _ _ _ _ _ _ qq88 (fun i => hval (qq69 i))
                             (@Transfer.Prog.plot_read _ _ _ _ _ _ qq84 qq85) :); (Plot.app qq87 (Plot.app (l qq67) qq89) :) :); have qq91 := (@plot_fun qq60 (fun i => NSA.Obj.El (Row g)) (fun i x => Scale.R G) qq5 qq36 (fun i =>
                             instLawElInternalSpaceDyn (Row g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => F (mark g (hval (qq61 i) + 1) (hval i_1)) - F (mark g (hval (qq61 i)) (hval i_1))) qq90 :);
                             (Plot.app qq66 qq91 :)
                           have qq93 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) qq5 qq36 (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El qq3) => Scale.sum fun
                             (i_1 : NSA.Obj.El (Row g)) => F (mark g (hval i + OfNat.ofNat (nat_lit 1)) (hval i_1)) - F (mark g (hval i) (hval i_1))) qq92
                           have qq94 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) Scale.sum (instSummatorRElReval qq43) (fun (i : NSA.Obj.El qq3) => Scale.sum fun (i_1 : NSA.Obj.El (Row g)) => F (mark g (hval i + OfNat.ofNat
                             (nat_lit 1)) (hval i_1)) - F (mark g (hval i) (hval i_1))) qq93
                           have qq95 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq45 qq46 _ (@instSupportCount qq3 (HFinset.univ qq3))
                           have qq96 := @Scale.instIsStrictOrderedRingR G
                           exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ (Sums.neg _ (Sums.neg _ qq47)) (Sums.sub _ qq59 qq94) True.intro qqq0))
                     | (suffices qqq0 : ∀ (i : NSA.Obj.El (Shift g)), (err g * Scale.sum (r i) - Scale.sum fun (i_1 : NSA.Obj.El (Row g)) => F (mark g (hval i + OfNat.ofNat (nat_lit 1)) (hval i_1)) - F (mark g (hval i) (hval i_1))) ≤ -Scale.sum fun (i_1 : NSA.Obj.El (Row g)) => P (mark g (hval i + OfNat.ofNat (nat_lit 1)) (hval i_1)) - P (mark g (hval i) (hval i_1)) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           let qq3 := Shift g
                           let qq5 : (Space.{1}) := internalSpace Dyn
                           have qq12 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El qq3) (qq4 : Plot qq2) => have qq6 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (err g) qq1 :); have qq7 := (@legal_auto _ _ _
                             (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) qq1 :); have qq9 := (fun (qq8 : NSA.Obj.El qq1.obj) => @instSmallRow G g :); have qq10 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                             (@Scale.legal_sum.{0} G qq1) qq7) qq9 (plot_proof qq9) :); (Plot.app (Plot.app (@Scale.legal_mul G qq1) qq6) (Plot.app qq10 (Plot.app (n qq1) qq4)) :)
                           let qq13 := Space.witness qq5
                           have qq14 := @instSmallRow G g
                           have qq15 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) qq5 qq13 (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => err g * Scale.sum (r i)) qq12
                           have qq16 := @instSmallShift G g
                           have qq17 := @Scale.small_hFinite _ _ qq16
                           let qq18 := HMeasure.count (HFinset.univ qq3)
                           have qq19 := @testable_sub _ (HFinset.pred (HFinset.univ qq3)) (@Scale.Small.testable _ _ qq16)
                           have qq20 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq19
                           have qq21 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qq16)
                           have qq22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) Scale.sum (instSummatorRElReval qq18) (fun i => err g * Scale.sum (r i)) qq15
                           have qq40 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                           let qq49 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (g.n + 1)
                           have qq57 := fun (qq23 : Probe) (qq24 : NSA.Obj.El qq23.obj → NSA.Obj.El qq3) (qq25 : Plot qq24) => have qq26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) qq23 :);
                             have qq28 := (plot_proof (fun (qq27 : NSA.Obj.El qq23.obj) => qq14) :); have qq29 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G qq23) qq26) (fun (qq27 : NSA.Obj.El qq23.obj) => qq14) qq28 :);
                             have qq55 := (fun (qq30 : Probe) (qq31 : NSA.Obj.El (Arr qq30.obj qq23.obj)) (qq32 : NSA.Obj.El qq30.obj → NSA.Obj.El (Row g)) (qq33 : Plot qq32) => have qq36 := (fun (qq34 : NSA.Obj.El qq30.obj) =>
                             @instAddHy._proof_1 ℕ instAddNat (hval (qq24 (ieval qq31 qq34))) 1 :); have qq37 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty qq30 :); have qq39 := (fun
                             (qq38 : NSA.Obj.El qq30.obj) => @hval._proof_1 g.k (qq24 (ieval qq31 qq38)) :); have qq41 := (@legal_auto _ _ _ qq40 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.k) qq30 :);
                             have qq42 := (Plot.app (@legal_ieval_const qq30.obj qq23.obj qq31 qq30) (plot_id qq30) :); have qq43 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) qq41 (Plot.app (Plot.asLegal qq25 qq30) qq42) :);
                             have qq44 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (qq24 (ieval qq31 i))) qq37 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq39 qq43) :); have qq45 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                             (fixed ℕ)) 1 qq30 :); have qq46 := (@Transfer.Prog.plot_read _ _ _ _ _ _ qq36 (Transfer.Prog.plot_push _ (fun ρ => ℕ) qq44 qq45) :); have qq48 := (fun (qq47 : NSA.Obj.El qq30.obj) => @hval._proof_1 (g.n + 1)
                             (qq32 qq47) :); have qq50 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ qq40 qq49 qq30) qq33 :); have qq51 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mark G g qq30) qq46) (fun i =>
                             hval (qq32 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq48 qq50) :); have qq52 := (Plot.app (@Scale.legal_sub G qq30) (Plot.app (l qq30) qq51) :); have qq53 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_mark G g qq30)
                             (fun i => hval (qq24 (ieval qq31 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq39 qq43) :); have qq54 := (@Plot.app _ _ _ _ _ _ _ _ qq53 (fun i => hval (qq32 i))
                             (@Transfer.Prog.plot_read _ _ _ _ _ _ qq48 qq50) :); (Plot.app qq52 (Plot.app (l qq30) qq54) :) :); have qq56 := (@plot_fun qq23 (fun i => NSA.Obj.El (Row g)) (fun i x => Scale.R G) qq5 qq13 (fun i =>
                             instLawElInternalSpaceDyn (Row g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => F (mark g (hval (qq24 i) + 1) (hval i_1)) - F (mark g (hval (qq24 i)) (hval i_1))) qq55 :);
                             (Plot.app qq29 qq56 :)
                           have qq58 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) qq5 qq13 (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El qq3) => Scale.sum fun
                             (i_1 : NSA.Obj.El (Row g)) => F (mark g (hval i + OfNat.ofNat (nat_lit 1)) (hval i_1)) - F (mark g (hval i) (hval i_1))) qq57
                           have qq59 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) Scale.sum (instSummatorRElReval qq18) (fun (i : NSA.Obj.El qq3) => Scale.sum fun (i_1 : NSA.Obj.El (Row g)) => F (mark g (hval i + OfNat.ofNat
                             (nat_lit 1)) (hval i_1)) - F (mark g (hval i) (hval i_1))) qq58
                           have qq92 := fun (qq60 : Probe) (qq61 : NSA.Obj.El qq60.obj → NSA.Obj.El qq3) (qq62 : Plot qq61) => have qq63 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) qq60 :);
                             have qq65 := (plot_proof (fun (qq64 : NSA.Obj.El qq60.obj) => qq14) :); have qq66 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G qq60) qq63) (fun (qq64 : NSA.Obj.El qq60.obj) => qq14) qq65 :);
                             have qq90 := (fun (qq67 : Probe) (qq68 : NSA.Obj.El (Arr qq67.obj qq60.obj)) (qq69 : NSA.Obj.El qq67.obj → NSA.Obj.El (Row g)) (qq70 : Plot qq69) => have qq73 := (fun (qq71 : NSA.Obj.El qq67.obj) =>
                             @instAddHy._proof_1 ℕ instAddNat (hval (qq61 (ieval qq68 qq71))) 1 :); have qq74 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty qq67 :); have qq76 := (fun
                             (qq75 : NSA.Obj.El qq67.obj) => @hval._proof_1 g.k (qq61 (ieval qq68 qq75)) :); have qq77 := (@legal_auto _ _ _ qq40 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.k) qq67 :);
                             have qq78 := (Plot.app (@legal_ieval_const qq67.obj qq60.obj qq68 qq67) (plot_id qq67) :); have qq79 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) qq77 (Plot.app (Plot.asLegal qq62 qq67) qq78) :);
                             have qq80 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (qq61 (ieval qq68 i))) qq74 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq76 qq79) :); have qq81 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                             (fixed ℕ)) 1 qq67 :); have qq82 := (@Transfer.Prog.plot_read _ _ _ _ _ _ qq73 (Transfer.Prog.plot_push _ (fun ρ => ℕ) qq80 qq81) :); have qq84 := (fun (qq83 : NSA.Obj.El qq67.obj) => @hval._proof_1 (g.n + 1)
                             (qq69 qq83) :); have qq85 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ qq40 qq49 qq67) qq70 :); have qq86 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mark G g qq67) qq82) (fun i =>
                             hval (qq69 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq84 qq85) :); have qq87 := (Plot.app (@Scale.legal_sub G qq67) (Plot.app (m qq67) qq86) :); have qq88 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_mark G g qq67)
                             (fun i => hval (qq61 (ieval qq68 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq76 qq79) :); have qq89 := (@Plot.app _ _ _ _ _ _ _ _ qq88 (fun i => hval (qq69 i))
                             (@Transfer.Prog.plot_read _ _ _ _ _ _ qq84 qq85) :); (Plot.app qq87 (Plot.app (m qq67) qq89) :) :); have qq91 := (@plot_fun qq60 (fun i => NSA.Obj.El (Row g)) (fun i x => Scale.R G) qq5 qq13 (fun i =>
                             instLawElInternalSpaceDyn (Row g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => P (mark g (hval (qq61 i) + 1) (hval i_1)) - P (mark g (hval (qq61 i)) (hval i_1))) qq90 :);
                             (Plot.app qq66 qq91 :)
                           have qq93 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) qq5 qq13 (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El qq3) => Scale.sum fun
                             (i_1 : NSA.Obj.El (Row g)) => P (mark g (hval i + OfNat.ofNat (nat_lit 1)) (hval i_1)) - P (mark g (hval i) (hval i_1))) qq92
                           have qq94 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) Scale.sum (instSummatorRElReval qq18) (fun (i : NSA.Obj.El qq3) => Scale.sum fun (i_1 : NSA.Obj.El (Row g)) => P (mark g (hval i + OfNat.ofNat
                             (nat_lit 1)) (hval i_1)) - P (mark g (hval i) (hval i_1))) qq93
                           have qq95 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq20 qq21 _ (@instSupportCount qq3 (HFinset.univ qq3))
                           have qq96 := @Scale.instIsStrictOrderedRingR G
                           exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ (Sums.sub _ qq22 qq59) (Sums.neg _ qq94) True.intro qqq0))) <;>
                                  intro p <;> (first
                                               | (suffices qqq0 : ∀ (i : NSA.Obj.El (Row g)), - -(P (mark g (hval p + 1) (hval i)) - P (mark g (hval p) (hval i))) ≤ err g * r p i - (F (mark g (hval p + 1) (hval i)) - F (mark g (hval p) (hval i))) from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have qq7 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                     let qq8 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (g.n + 1)
                                                     have qq14 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El (Row g)) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval p + 1) qq1 :);
                                                       have qq6 := (fun (qq5 : NSA.Obj.El qq1.obj) => @hval._proof_1 (g.n + 1) (qq2 qq5) :); have qq9 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ qq7 qq8 qq1) qq3 :);
                                                       have qq10 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mark G g qq1) qq4) (fun i => hval (qq2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq6 qq9) :); have qq11 := (Plot.app
                                                       (@Scale.legal_sub G qq1) (Plot.app (m qq1) qq10) :); have qq12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval p) qq1 :); have qq13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                       (@legal_mark G g qq1) qq12) (fun i => hval (qq2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq6 qq9) :); (Plot.app qq11 (Plot.app (m qq1) qq13) :)
                                                     let qq15 : (Space.{1}) := Space.witness (internalSpace Dyn)
                                                     have qq16 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) (internalSpace Dyn) qq15 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                                                       P (mark g (hval p + 1) (hval i)) - P (mark g (hval p) (hval i))) qq14
                                                     have qq17 := @instSmallRow G g
                                                     have qq18 := @Scale.small_hFinite _ _ qq17
                                                     let qq19 := HMeasure.count (HFinset.univ (Row g))
                                                     have qq20 := @testable_sub _ (HFinset.pred (HFinset.univ (Row g))) (@Scale.Small.testable _ _ qq17)
                                                     have qq21 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq20
                                                     have qq22 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qq17)
                                                     have qq23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval qq19) (fun i => P (mark g (hval p + 1) (hval i)) - P (mark g (hval p)
                                                       (hval i))) qq16
                                                     have qq28 := fun (qq24 : Probe) (qq25 : NSA.Obj.El qq24.obj → NSA.Obj.El (Row g)) (qq26 : Plot qq25) => have qq27 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Shift g)) p qq24 :);
                                                       (Plot.app (Plot.app (n qq24) qq27) qq26 :)
                                                     have qq29 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) (internalSpace Dyn) qq15 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                                                       r p i) qq28
                                                     have qq30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval qq19) (fun i => r p i) qq29
                                                     have qq42 := fun (qq31 : Probe) (qq32 : NSA.Obj.El qq31.obj → NSA.Obj.El (Row g)) (qq33 : Plot qq32) => have qq34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ))
                                                       (hval p + 1) qq31 :); have qq36 := (fun (qq35 : NSA.Obj.El qq31.obj) => @hval._proof_1 (g.n + 1) (qq32 qq35) :); have qq37 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2)
                                                       (@legal_auto _ _ _ qq7 qq8 qq31) qq33 :); have qq38 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mark G g qq31) qq34) (fun i => hval (qq32 i))
                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ qq36 qq37) :); have qq39 := (Plot.app (@Scale.legal_sub G qq31) (Plot.app (l qq31) qq38) :); have qq40 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                       (fixed ℕ)) (hval p) qq31 :); have qq41 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mark G g qq31) qq40) (fun i => hval (qq32 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq36 qq37) :);
                                                       (Plot.app qq39 (Plot.app (l qq31) qq41) :)
                                                     have qq43 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) (internalSpace Dyn) qq15 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                                                       F (mark g (hval p + 1) (hval i)) - F (mark g (hval p) (hval i))) qq42
                                                     have qq44 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval qq19) (fun i => F (mark g (hval p + 1) (hval i)) - F (mark g (hval p)
                                                       (hval i))) qq43
                                                     have qq45 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq21 qq22 _ (@instSupportCount (Row g) (HFinset.univ (Row g)))
                                                     have qq46 := @Scale.instIsStrictOrderedRingR G
                                                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ (Sums.neg _ (Sums.neg _ qq23)) (Sums.sub _ (Sums.mul_left _ (err g) qq30) qq44) True.intro qqq0))
                                               | (suffices qqq0 : ∀ (i : NSA.Obj.El (Row g)), err g * r p i - (F (mark g (hval p + 1) (hval i)) - F (mark g (hval p) (hval i))) ≤ -(P (mark g (hval p + 1) (hval i)) - P (mark g (hval p) (hval i))) from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have qq5 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El (Row g)) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Shift g)) p qq1 :);
                                                       (Plot.app (Plot.app (n qq1) qq4) qq3 :)
                                                     let qq6 : (Space.{1}) := Space.witness (internalSpace Dyn)
                                                     have qq7 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) (internalSpace Dyn) qq6 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                                                       r p i) qq5
                                                     have qq8 := @instSmallRow G g
                                                     have qq9 := @Scale.small_hFinite _ _ qq8
                                                     let qq10 := HMeasure.count (HFinset.univ (Row g))
                                                     have qq11 := @testable_sub _ (HFinset.pred (HFinset.univ (Row g))) (@Scale.Small.testable _ _ qq8)
                                                     have qq12 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq11
                                                     have qq13 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qq8)
                                                     have qq14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval qq10) (fun i => r p i) qq7
                                                     have qq21 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                     let qq22 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (g.n + 1)
                                                     have qq28 := fun (qq15 : Probe) (qq16 : NSA.Obj.El qq15.obj → NSA.Obj.El (Row g)) (qq17 : Plot qq16) => have qq18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ))
                                                       (hval p + 1) qq15 :); have qq20 := (fun (qq19 : NSA.Obj.El qq15.obj) => @hval._proof_1 (g.n + 1) (qq16 qq19) :); have qq23 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2)
                                                       (@legal_auto _ _ _ qq21 qq22 qq15) qq17 :); have qq24 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mark G g qq15) qq18) (fun i => hval (qq16 i))
                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ qq20 qq23) :); have qq25 := (Plot.app (@Scale.legal_sub G qq15) (Plot.app (l qq15) qq24) :); have qq26 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                       (fixed ℕ)) (hval p) qq15 :); have qq27 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mark G g qq15) qq26) (fun i => hval (qq16 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq20 qq23) :);
                                                       (Plot.app qq25 (Plot.app (l qq15) qq27) :)
                                                     have qq29 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) (internalSpace Dyn) qq6 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                                                       F (mark g (hval p + 1) (hval i)) - F (mark g (hval p) (hval i))) qq28
                                                     have qq30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval qq10) (fun i => F (mark g (hval p + 1) (hval i)) - F (mark g (hval p)
                                                       (hval i))) qq29
                                                     have qq42 := fun (qq31 : Probe) (qq32 : NSA.Obj.El qq31.obj → NSA.Obj.El (Row g)) (qq33 : Plot qq32) => have qq34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ))
                                                       (hval p + 1) qq31 :); have qq36 := (fun (qq35 : NSA.Obj.El qq31.obj) => @hval._proof_1 (g.n + 1) (qq32 qq35) :); have qq37 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2)
                                                       (@legal_auto _ _ _ qq21 qq22 qq31) qq33 :); have qq38 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mark G g qq31) qq34) (fun i => hval (qq32 i))
                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ qq36 qq37) :); have qq39 := (Plot.app (@Scale.legal_sub G qq31) (Plot.app (m qq31) qq38) :); have qq40 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                       (fixed ℕ)) (hval p) qq31 :); have qq41 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mark G g qq31) qq40) (fun i => hval (qq32 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq36 qq37) :);
                                                       (Plot.app qq39 (Plot.app (m qq31) qq41) :)
                                                     have qq43 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) (internalSpace Dyn) qq6 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                                                       P (mark g (hval p + 1) (hval i)) - P (mark g (hval p) (hval i))) qq42
                                                     have qq44 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval qq10) (fun i => P (mark g (hval p + 1) (hval i)) - P (mark g (hval p)
                                                       (hval i))) qq43
                                                     have qq45 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq12 qq13 _ (@instSupportCount (Row g) (HFinset.univ (Row g)))
                                                     have qq46 := @Scale.instIsStrictOrderedRingR G
                                                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ (Sums.sub _ (Sums.mul_left _ (err g) qq14) qq30) (Sums.neg _ qq44) True.intro qqq0))) <;> intro i
    · exact (abs_le.mp (s p i)).1
    · exact (abs_le.mp (s p i)).2
  intro p i
  by_cases ok : hval i < g.n
  · rw [g.mark_step _ _ ok,neg_sub,g.mark_cast,if_pos ok]
    refine h p i ok _ rfl ?_ ?_
    · unfold line; (set_option backward.isDefEq.respectTransparency false in
                    let qq2 := g.a + hnatCast (hval i) * g.h + hnatCast (hval p) * error g
                    have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                    let qq5 := Tropic.Op.sub qq4 g.a qq2
                    have qq6 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => g.a) (Tropic.fork qq4 1 (fun h => hnatCast (hval i) * g.h) fun h => g.a + hnatCast (hval i) * g.h))
                                                           (Tropic.fork qq4 3 (fun h => hnatCast (hval p) * error g) (Tropic.fork qq4 4 (fun h => qq2) fun h => qq5)) }) 2 (g.a + hnatCast (hval i) * g.h) 13 rfl rfl
                    have qq7 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => g.a) (Tropic.fork qq4 1 (fun h => hnatCast (hval i) * g.h) fun h => g.a + hnatCast (hval i) * g.h))
                                                           (Tropic.fork qq4 3 (fun h => hnatCast (hval p) * error g) (Tropic.fork qq4 4 (fun h => qq2) fun h => qq5)) }) 3 (hnatCast (hval p) * error g) 13 rfl rfl
                    have qq8 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => g.a) (Tropic.fork qq4 1 (fun h => hnatCast (hval i) * g.h) fun h => g.a + hnatCast (hval i) * g.h))
                                                           (Tropic.fork qq4 3 (fun h => hnatCast (hval p) * error g) (Tropic.fork qq4 4 (fun h => qq2) fun h => qq5)) }) 4 qq2 13 rfl rfl
                    have qq9 := Tropic.Lin.radd _ _ _ _ qq6 _ _ qq7 _ _ qq8 (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq2)
                    have qq10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq4 _ qq5 _ (@Tropic.spot_intro qq4 _ 5 qq5 13 rfl rfl) qq2 _ qq8 _ _ (@Tropic.spot_intro qq4 _ 0 _ 13 rfl rfl) (@Tropic.Op.subRow qq4 _ qq2))
                    have qq11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq9) _ qq10
                    have qq12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) _ _
                      (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) rfl)) _ qq11
                    have qq13 := Tropic.Step.prod_sign qq4 (hnatCast (hval i)) g.h (hnatCast (hval i) * g.h) rfl false false (trop_hnatCast (hval i)) (@nn G g)
                    have qq14 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => g.a) (Tropic.fork qq4 1 (fun h => hnatCast (hval i) * g.h) fun h => g.a + hnatCast (hval i) * g.h))
                                                            (Tropic.fork qq4 3 (fun h => hnatCast (hval p) * error g) (Tropic.fork qq4 4 (fun h => qq2) fun h => qq5)) }) 1 (hnatCast (hval i) * g.h) 13 rfl rfl
                    have qq15 := Tropic.Lin.ofGood _ _ true qq5 false _ _ qq7 (@And.left _ _ (@error_range G g p))
                    have qq16 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Lin.ofGood _ _ _ qq5 false _ _ qq14 qq13) (Tropic.Pack.spot (Nat.pow 13 3)) qq15
                    have qq17 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq5 _ qq12) _ qq16
                    have qq22 := fun (qq1 : ¬g.a ≤ qq2) => have qq20 := (fun (qq18 : Tropic.Good qq4 true true qq5) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq4 _ qq2) qq18) :);
                      (Tropic.Lin.finish qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => g.a) (Tropic.fork qq4 1 (fun h => hnatCast (hval i) * g.h) fun h => g.a + hnatCast (hval i) * g.h)) (Tropic.fork qq4 3
                         (fun h => hnatCast (hval p) * error g) (Tropic.fork qq4 4 (fun h => qq2) fun h => qq5)) }) true qq5 true (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro _ _ 5 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot
                         (Nat.pow 13 3)))) qq17 0 (@Tropic.checked qq4 _ _ 13 rfl rfl) qq20 :)
                    exact Classical.byContradiction qq22)
    · have u : (hval p : ℝˢ)+1 ≤ g.k := by (suffices qqq0 : ∀ (capture : ℕ), ∀ (x15 : Fin capture), @LE.le ℝ _ (Nat.cast x15.val + 1) (Nat.cast capture) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have qq7 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (hval p)) 1
                                               have qq26 := fun (qq1 : ShelfModel.Stage) => have qq24 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 g.k qq2) => have qq22 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Fin
                                                 (qq2 (qq4.run i))) (qq6 : Rep qq4.stage p qq5) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.k _ (fun i => qq2 (qq4.run i)) (@Transfer.Prog.models_empty qq4.stage)
                                                 (Rep.reidx qq3 qq4) :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin g.k) _ p _ qq5 qq8 qq6 :); have qq10 := (Transfer.Prog.rep_read _ _ _ _ _
                                                 (@hval._proof_1 g.k p) _ qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval p) _ (fun i => (qq5 i).val) (@Transfer.Prog.models_empty qq4.stage) qq10 :);
                                                 have qq12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval p)) _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
                                                 (hval p)) _ (fun i => Nat.cast (qq5 i).val) (@Transfer.Prog.models_empty qq4.stage) qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) qq13
                                                 (@Transfer.tr_std qq4.stage ℝ 1) :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval p) + 1) _ (fun i => Nat.cast (qq5 i).val + 1)
                                                 (@Transfer.Prog.models_empty qq4.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq7 _ qq14) :); have qq16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast g.k) _ qq8 :);
                                                 have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast g.k) _ (fun i => Nat.cast (qq2 (qq4.run i))) qq15 qq16 :); have qq18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                 ρ.1.2 ≤ ρ.2) _ _ qq17 :); have qq20 := (fun (qq19 : ShelfModel.Sample) => qqq0 (qq2 (qq4.run qq19)) (qq5 qq19) :); (Transfer.doneBase qq4.stage _ (Transfer.finish _ _ qq18 qq20) :) :);
                                                 (Transfer.discharge _ _ (Shift g) _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq22 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq24 :)
                                               exact Transfer.doneClose _ _ qq26); clear p; intro capture p); exact_mod_cast p.isLt
      have v : (hval i : ℝˢ)+1 ≤ g.n := by (suffices qqq0 : ∀ (capture : ℕ), ∀ (x16 : @Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))), (x16.val < capture) → @LE.le ℝ _ (Nat.cast x16.val + 1)
                                              (Nat.cast capture) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               let qq5 := g.n + 1
                                               have qq20 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (hval i)) 1
                                               have qq41 := fun (qq1 : ShelfModel.Stage) => have qq39 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 g.n qq2) => have qq4 := (Transfer.Prog.rep_read _ _ _ _ _
                                                 (@instAddHy._proof_1 ℕ instAddNat g.n 1) _ (@Transfer.Prog.models_push qq1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2 (@Transfer.Prog.models_empty qq1) qq3)
                                                 (@Transfer.tr_std qq1 ℕ _)) :); have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq5 _ (fun i => qq2 i + 1) (@Transfer.Prog.models_empty qq1) qq4 :);
                                                 have qq7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq6 :); have qq38 := (fun (qq8 : Reidx qq1) (qq9 : (i : ShelfModel.Sample) → Fin (qq2 (qq8.run i) + 1))
                                                 (qq10 : Rep qq8.stage i qq9) => have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat g.n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq8.stage) (@Rep.reidx qq1 _ _ g.n qq2 qq3 qq8)) (@Transfer.tr_std _ ℕ _)) :);
                                                 have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq5 _ (fun i => qq2 (qq8.run i) + 1) (@Transfer.Prog.models_empty qq8.stage) qq11 :);
                                                 have qq13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin qq5) _ i _ qq9 qq12 qq10 :); have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq5 i) _ qq13 :);
                                                 have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq9 i).val) (@Transfer.Prog.models_empty qq8.stage) qq14 :); have qq16 := (Transfer.Prog.models_push _
                                                 (fun ρ => ℕ) (fixed ℕ) _ g.n _ (fun i => qq2 (qq8.run i)) qq15 (Rep.reidx qq3 qq8) :); have qq17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq16 :); have qq37 := (fun
                                                 (qq18 : Reidx qq8.stage) (qq19 : ∀ (i : ShelfModel.Sample), (qq9 (qq18.run i)).val < qq2 (qq8.run (qq18.run i))) => have qq21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                 (@instAddHy._proof_1 ℕ instAddNat g.n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq18.stage)
                                                 (@Rep.reidx _ _ _ g.n _ (Rep.reidx qq3 qq8) qq18)) (@Transfer.tr_std _ ℕ _)) :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq5 _ (fun i => qq2 (qq8.run
                                                 (qq18.run i)) + 1) (@Transfer.Prog.models_empty qq18.stage) qq21 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin qq5) _ i _ (fun i => qq9 (qq18.run i)) qq22
                                                 (Rep.reidx qq10 qq18) :); have qq24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq5 i) _ qq23 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _
                                                 (fun i => (qq9 (qq18.run i)).val) (@Transfer.Prog.models_empty qq18.stage) qq24 :); have qq26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval i)) _ qq25 :);
                                                 have qq27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval i)) _ (fun i => Nat.cast (qq9 (qq18.run i)).val) (@Transfer.Prog.models_empty qq18.stage) qq26 :);
                                                 have qq28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) qq27 (@Transfer.tr_std qq18.stage ℝ 1) :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                 (fixed ℝ) _ (hnatCast (hval i) + 1) _ (fun i => Nat.cast (qq9 (qq18.run i)).val + 1) (@Transfer.Prog.models_empty qq18.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq20 _ qq28) :);
                                                 have qq30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.n _ (fun i => qq2 (qq8.run (qq18.run i))) (@Transfer.Prog.models_empty qq18.stage) (Rep.reidx
                                                 (Rep.reidx qq3 qq8) qq18) :); have qq31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast g.n) _ qq30 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                 (fixed ℝ) _ (hnatCast g.n) _ (fun i => Nat.cast (qq2 (qq8.run (qq18.run i)))) qq29 qq31 :); have qq33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq32 :); have qq35 := (fun
                                                 (qq34 : ShelfModel.Sample) => qqq0 _ _ (qq19 qq34) :); (Transfer.doneBase qq18.stage _ (Transfer.finish _ _ qq33 qq35) :) :); (Transfer.dischargeProof _ _ _ ok _ qq17 qq37 :) :);
                                                 (Transfer.discharge _ _ (Row g) _ _ qq7 qq38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq39 :)
                                               exact Transfer.doneClose _ _ qq41); clear i ok; intro capture i ok); exact_mod_cast ok
      have k : (g.k : ℝˢ)*g.error = g.h := mul_div_cancel₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                  have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                                  have qq7 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (Tropic.Step.one qq4) (hnatCast g.k)) (Tropic.fork qq4 1 (fun h =>
                                                                    hnatCast g.k) fun h => Tropic.Step.one qq4) }) 1 (hnatCast g.k) 7 rfl rfl
                                                                  have qq9 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (Tropic.Step.one qq4) (hnatCast g.k)) (Tropic.fork qq4 1 (fun h =>
                                                                    hnatCast g.k) fun h => Tropic.Step.one qq4) }) 0 (Tropic.Op.sub qq4 (Tropic.Step.one qq4) (hnatCast g.k)) 7 rfl rfl
                                                                  have qq10 := Tropic.Op.leSub qq4 (Tropic.Step.one qq4) (hnatCast g.k)
                                                                  have qq11 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hnatCast g.k)) (Tropic.Good qq4 true true (Tropic.Op.sub qq4 (Tropic.Step.one qq4) (hnatCast g.k))) qq10 (@k_ge G g)
                                                                  have qq12 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one qq4) _ _ _ qq9 qq11
                                                                  have qq16 := fun (qq1 : @Not (@Ne (Hy ℝ) (hnatCast g.k) 0)) => have qq5 := (fun (qq2 : ¬Tropic.Good qq4 false false (hnatCast g.k)) => qq1 (@Iff.mpr _ _
                                                                    (@Iff.refl _) qq2) :); have qq6 := (Tropic.Step.of_zero qq4 (hnatCast g.k) true (Classical.byContradiction qq5) :); have qq8 := (Tropic.Lin.ofGood _ _ _
                                                                    (Tropic.Step.one qq4) _ _ _ qq7 qq6 :); have qq13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq8 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 7 0))) qq12 :); have qq14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                                                                    (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ qq13 :);
                                                                    (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ qq14 0 (@Tropic.checked qq4 _ _ 7 rfl rfl) (Tropic.Step.pos_one qq4) :)
                                                                  exact Classical.byContradiction qq16))
      have e : 0 ≤ g.error := by unfold error; (set_option backward.isDefEq.respectTransparency false in
                                                have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                have qq3 := Tropic.Op.divRow ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) g.h (hnatCast g.k)
                                                have qq4 := Tropic.Step.inv_good ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) (hnatCast g.k)
                                                  (Tropic.Op.inv { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (hnatCast g.k)) rfl true false
                                                have qq5 := Tropic.Step.prod_sign ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) g.h
                                                  (Tropic.Op.inv { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (hnatCast g.k)) (g.h / hnatCast g.k) qq3 false false (@nn G g) (Iff.mpr qq4
                                                  (trop_hnatCast g.k))
                                                exact Classical.byContradiction (fun (qq1 : ¬0 ≤ g.h / hnatCast g.k) => qq1 qq5))
      unfold line b
      linarith only [k,mul_le_mul_of_nonneg_right u e,mul_le_mul_of_nonneg_right v g.nn]
  · simp [mark,ok,stop p i ok]

end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
