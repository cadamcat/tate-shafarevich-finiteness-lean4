-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Overlap
public import OAI.NumberTheory.EllipticRank.SAM.Walls

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Mask IPred Flag
variable {A I : NSA.Obj.{0}}

/-- Sliding telescoping with endpoints. -/
theorem slide_sum (f : ℕˢ → G.R) (n k : ℕˢ) [G.Small (HFin n)] [G.Small (HFin k)]
    (hf : ∀ i, i+k > n → f i = 0)
    (l : Legal f) :
    Scale.sum (fun i : HFin n => f (hval i+1-k) - f (hval i+1)) =
      G.res k * f 0 := by
  calc
    _ = Scale.sum (fun i : HFin n => Scale.sum (fun j : HFin k =>
        f (hval i-hval j) - f (hval i+1-hval j))) := by
      (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), f (hval i + OfNat.ofNat (nat_lit 1) - k) - f (hval i + OfNat.ofNat (nat_lit 1)) = Scale.sum fun (j : NSA.Obj.El (HFin k)) => f (hval i - hval j) - f (hval i + OfNat.ofNat
         (nat_lit 1) - hval j) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2
          have q13 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
          have q23 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q6 := (fun (q4 : NSA.Obj.El q1.obj) => @instSubHy._proof_1 ℕ instSubNat (hval (q2 q4) + 1) k :); have q7 := (@legal_auto _ _ _
            (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q10 := (fun (q8 : NSA.Obj.El q1.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q2 q8)) 1 :); have q12 := (fun (q11 : NSA.Obj.El q1.obj) =>
            @hval._proof_1 n (q2 q11) :); have q14 := (@legal_auto _ _ _ q13 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q1 :); have q15 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q14 q3 :);
            have q16 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q2 i)) q7 (@Transfer.Prog.plot_read _ _ _ _ _ _ q12 q15) :); have q17 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q1 :);
            have q18 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q16 q17) :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) k q1 :); have q20 := (Transfer.Prog.plot_push _ (fun ρ =>
            ℕ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q7 q18) q19 :); have q21 := (Plot.app (l q1) (@Transfer.Prog.plot_read _ _ _ _ _ _ q6 q20) :); (Plot.app (Plot.app (@Scale.legal_sub G q1) q21) (Plot.app (l q1) q18) :)
          let q24 : (Space.{1}) := Space.witness (internalSpace Dyn)
          have q25 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) q24 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f (hval i + 1 - k) - f (hval i + 1)) q23
          have q26 := @Scale.small_hFinite _ _ qi1
          have q27 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
          have q28 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q27
          have q29 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
          have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => f (hval i + 1 - k) - f (hval i + 1)) q25
          have q71 := fun (q31 : Probe) (q32 : NSA.Obj.El q31.obj → NSA.Obj.El (HFin n)) (q33 : Plot q32) => have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (HFin k) q31 :); have q36 := (plot_proof (fun
            (q35 : NSA.Obj.El q31.obj) => qi2) :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q31) q34) (fun (q35 : NSA.Obj.El q31.obj) => qi2) q36 :); have q69 := (fun (q38 : Probe) (q39 : NSA.Obj.El
            (Arr q38.obj q31.obj)) (q40 : NSA.Obj.El q38.obj → NSA.Obj.El (HFin k)) (q41 : Plot q40) => have q44 := (fun (q42 : NSA.Obj.El q38.obj) => @instSubHy._proof_1 ℕ instSubNat (hval (q32 (ieval q39 q42))) (hval (q40 q42)) :);
            have q45 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q38 :); have q47 := (fun (q46 : NSA.Obj.El q38.obj) => @hval._proof_1 n (q32 (ieval q39 q46)) :); have q48 := (@legal_auto _ _ _ q13
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q38 :); have q49 := (Plot.app (@legal_ieval_const q38.obj q31.obj q39 q38) (plot_id q38) :); have q50 := (Transfer.Prog.plot_push _ (fun ρ =>
            Fin ρ.2) q48 (Plot.app (Plot.asLegal q33 q38) q49) :); have q51 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q32 (ieval q39 i))) q45 (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q50) :); have q53 := (fun
            (q52 : NSA.Obj.El q38.obj) => @hval._proof_1 k (q40 q52) :); have q54 := (@legal_auto _ _ _ q13 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q38 :); have q55 := (Transfer.Prog.plot_push _ (fun ρ =>
            Fin ρ.2) q54 q41 :); have q56 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q40 i)) q51 (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 q55) :); have q57 := (Plot.app (l q38)
            (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q56) :); have q60 := (fun (q58 : NSA.Obj.El q38.obj) => @instSubHy._proof_1 ℕ instSubNat (hval (q32 (ieval q39 q58)) + 1) (hval (q40 q58)) :); have q63 := (fun
            (q61 : NSA.Obj.El q38.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q32 (ieval q39 q61))) 1 :); have q64 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q38 :); have q65 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q63
            (Transfer.Prog.plot_push _ (fun ρ => ℕ) q51 q64) :); have q66 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q40 i)) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q45 q65)
            (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 q55) :); have q67 := (Plot.app (l q38) (@Transfer.Prog.plot_read _ _ _ _ _ _ q60 q66) :); (Plot.app (Plot.app (@Scale.legal_sub G q38) q57) q67 :) :); have q70 := (@plot_fun q31
            (fun i => NSA.Obj.El (HFin k)) (fun i x => Scale.R G) (internalSpace Dyn) q24 (fun i => instLawElInternalSpaceDyn (HFin k)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => f (hval (q32 i) - hval j) - f (hval
            (q32 i) + 1 - hval j)) q69 :); (Plot.app q37 q70 :)
          have q72 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) q24 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El (HFin n)) => Scale.sum fun
            (j : NSA.Obj.El (HFin k)) => f (hval i - hval j) - f (hval i + OfNat.ofNat (nat_lit 1) - hval j)) q71
          have q73 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun (i : NSA.Obj.El (HFin n)) => Scale.sum fun (j : NSA.Obj.El (HFin k)) => f
            (hval i - hval j) - f (hval i + OfNat.ofNat (nat_lit 1) - hval j)) q72
          have q74 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
          have q75 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q28 q29 _ q74
          have q76 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q30 q73 True.intro q0)); intro i
      have h := (show Legal (fun j => f (hval i+1-j)) by exact fun I => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push
        ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (hval i + 1)) J) ‹Plot x›))).sum_step k
      simp only [show hval i+1-0 = hval i+1 by (suffices q0 : ∀ (n : ℕ) (i : Fin n), i.val + 1 - 0 = i.val + 1 from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q21 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                                     (q6.run i))) (q8 : NSA.Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                                     (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q10 :);
                                                     have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.models_push _
                                                     (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q12 (@Transfer.tr_std q6.stage ℕ 1) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q13 :);
                                                     have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i => (q7 i).val + 1) (@Transfer.Prog.models_empty q6.stage) q14 :);
                                                     have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q15 (@Transfer.tr_std q6.stage ℕ 0) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (@instSubHy._proof_1 ℕ instSubNat (hval i + 1) 0) _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 (q6.run q18)) (q7 q18) :); have q20 := (Transfer.finish _ _
                                                     (Transfer.tr_eq _ _ _ _ _ _ q17 q14) q19 :); (Transfer.doneBase q6.stage _ q20 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q21 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                                   exact Transfer.doneClose _ _ q24); rename_i qc1 _; clear n qc1 hf i h; intro n i); omega] at h
      rw [←h]; (suffices q0 : ∀ (i_1 : NSA.Obj.El (HFin k)), f (hval i + 1 - (hval i_1 + 1)) - f (hval i + 1 - hval i_1) = f (hval i - hval i_1) - f (hval i + 1 - hval i_1) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   let q5 := hval i + 1
                   have q8 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                   let q9 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q5
                   have q28 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin k)) (q3 : Plot q2) => have q7 := (fun (q4 : NSA.Obj.El q1.obj) => @instSubHy._proof_1 ℕ instSubNat q5 (hval (q2 q4) + 1) :); have q12 := (fun
                     (q10 : NSA.Obj.El q1.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q2 q10)) 1 :); have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q15 := (fun
                     (q14 : NSA.Obj.El q1.obj) => @hval._proof_1 k (q2 q14) :); have q16 := (@legal_auto _ _ _ q8 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q1 :); have q17 := (Transfer.Prog.plot_push _
                     (fun ρ => Fin ρ.2) q16 q3 :); have q18 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q2 i)) q13 (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q17) :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                     (fixed ℕ)) 1 q1 :); have q20 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q12 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q18 q19) :); have q21 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (@legal_auto _ _ _ q8 q9 q1) q20 :);
                     have q22 := (Plot.app (l q1) (@Transfer.Prog.plot_read _ _ _ _ _ _ q7 q21) :); have q25 := (fun (q23 : NSA.Obj.El q1.obj) => @instSubHy._proof_1 ℕ instSubNat q5 (hval (q2 q23)) :);
                     have q26 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 (@Transfer.Prog.plot_push q1 _ _ _ _ _ (@legal_auto _ _ _ q8 q9 q1) (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q17)) :);
                     (Plot.app (Plot.app (@Scale.legal_sub G q1) q22) (Plot.app (l q1) q26) :)
                   have q29 := @legal_fun (NSA.Obj.El (HFin k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f
                     (q5 - (hval i + 1)) - f (q5 - hval i)) q28
                   have q30 := @Scale.small_hFinite _ _ qi1
                   have q31 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin k))) (@Scale.Small.testable _ _ qi1)
                   have q32 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q31
                   have q33 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
                   have q34 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin k)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin k)))) (fun i => f (q5 - (hval i + 1)) - f (q5 - hval i)) q29
                   have q54 := fun (q35 : Probe) (q36 : NSA.Obj.El q35.obj → NSA.Obj.El (HFin k)) (q37 : Plot q36) => have q40 := (fun (q38 : NSA.Obj.El q35.obj) => @instSubHy._proof_1 ℕ instSubNat (hval i) (hval (q36 q38)) :);
                     have q41 := (@legal_auto _ _ _ q8 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (hval i)) q35 :); have q43 := (fun (q42 : NSA.Obj.El q35.obj) => @hval._proof_1 k (q36 q42) :);
                     have q44 := (@legal_auto _ _ _ q8 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q35 :); have q45 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q44 q37 :);
                     have q46 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q36 i)) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q45) :); have q47 := (Plot.app (l q35) (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q46) :);
                     have q50 := (fun (q48 : NSA.Obj.El q35.obj) => @instSubHy._proof_1 ℕ instSubNat q5 (hval (q36 q48)) :); have q51 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q36 i)) (@legal_auto _ _ _ q8 q9 q35)
                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q45) :); have q52 := (Plot.app (l q35) (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 q51) :); (Plot.app (Plot.app (@Scale.legal_sub G q35) q47) q52 :)
                   have q55 := @legal_fun (NSA.Obj.El (HFin k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 =>
                     f (hval i - hval i_1) - f (q5 - hval i_1)) q54
                   have q56 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin k)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin k)))) (fun i_1 => f (hval i - hval i_1) - f (q5 - hval i_1)) q55
                   have q57 := @instSupportCount (HFin k) (HFinset.univ (HFin k))
                   have q58 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q32 q33 _ q57
                   have q59 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q34 q56 True.intro q0)); intro j; rw [show hval i+1-(hval j+1) = hval i-hval j by 
                                                                                   (suffices q0 : ∀ (n : ℕ) (i : Fin n) (k : ℕ) (j : Fin k), i.val + 1 - (j.val + 1) = i.val - j.val from (by
                                                                                       set_option backward.isDefEq.respectTransparency false in
                                                                                       have q16 := @instSubHy._proof_1 ℕ instSubNat (hval i + 1) (hval j + 1)
                                                                                       have q31 := @instSubHy._proof_1 ℕ instSubNat (hval i) (hval j)
                                                                                       have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 n q2) =>
                                                                                         have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                         have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q41 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                                                                         (q6.run i))) (q8 : NSA.Rep q6.stage i q7) => have q39 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : NSA.Rep q6.stage k q9) =>
                                                                                         have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q9 (@Transfer.Prog.models_empty q6.stage) q10 :);
                                                                                         have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q38 := (fun (q13 : Reidx q6.stage) (q14 : (i : ShelfModel.Sample) → Fin
                                                                                         (q9 (q13.run i))) (q15 : NSA.Rep q13.stage j q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run
                                                                                         (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q6) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
                                                                                         (HFin n) _ i _ (fun i => q7 (q13.run i)) q17 (Rep.reidx q8 q13) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q18 :);
                                                                                         have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 (q13.run i)).val)
                                                                                         (@Transfer.Prog.models_empty q13.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q20
                                                                                         (@Transfer.tr_std q13.stage ℕ 1) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q21 :);
                                                                                         have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i => (q7 (q13.run i)).val + 1)
                                                                                         (@Transfer.Prog.models_empty q13.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q9 (q13.run i))
                                                                                         (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q10 q13) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
                                                                                         (HFin k) _ j _ q14 q24 q15 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k j) _ q25 :); have q27 := (Transfer.Prog.models_push _
                                                                                         (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q14 i).val) (@Transfer.Prog.models_empty q13.stage) q26 :); have q28 := (Transfer.Prog.models_push _
                                                                                         (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q27 (@Transfer.tr_std q13.stage ℕ 1) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                         (@instAddHy._proof_1 ℕ instAddNat (hval j) 1) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j + 1) _ (fun i =>
                                                                                         (q14 i).val + 1) q23 q29 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ q31 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q20 q26) :);
                                                                                         have q33 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q30) q32 :); have q36 := (fun (q34 : ShelfModel.Sample) => q0 (q2
                                                                                         (q6.run (q13.run q34))) (q7 (q13.run q34)) (q9 (q13.run q34)) (q14 q34) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q33 q36) :) :);
                                                                                         (Transfer.discharge _ _ (HFin k) _ _ q12 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℕ) q39 :) :);
                                                                                         (Transfer.discharge _ _ (HFin n) _ _ q5 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :)
                                                                                       exact Transfer.doneClose _ _ q44); rename_i qc1 qc0; clear n k qc1 qc0 hf i h j; intro n i k j); omega]
    _ = _ := by
      rw [show (k : ℝˢ) = hcard (HFin k) by simp]

      rw [←Scale.sum_const]
      (suffices q0 : ∀ (i : NSA.Obj.El (HFin k)), (Scale.sum fun (i_1 : NSA.Obj.El (HFin n)) => f (hval i_1 - hval i) - f (hval i_1 + OfNat.ofNat (nat_lit 1) - hval i)) = f (OfNat.ofNat (nat_lit 0)) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2
          let q5 : (Space.{1}) := internalSpace Dyn
          have q9 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
          let q25 := Space.witness q5
          have q27 := @Scale.small_hFinite _ _ qi2
          let q28 := HMeasure.count (HFinset.univ (HFin k))
          have q29 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin k))) (@Scale.Small.testable _ _ qi2)
          have q30 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q29
          have q31 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi2)
          have q33 := fun (q1 : NSA.Obj.El (HFin n)) => have q24 := (fun (q2 : Probe) (q3 : NSA.Obj.El q2.obj → NSA.Obj.El (HFin k)) (q4 : Plot q3) => have q8 := (fun (q6 : NSA.Obj.El q2.obj) => @instSubHy._proof_1 ℕ instSubNat (hval q1)
            (hval (q3 q6)) :); have q10 := (@legal_auto _ _ _ q9 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (hval q1)) q2 :); have q12 := (fun (q11 : NSA.Obj.El q2.obj) => @hval._proof_1 k (q3 q11) :);
            have q13 := (@legal_auto _ _ _ q9 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q2 :); have q14 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q13 q4 :); have q15 := (@Transfer.Prog.plot_push _ _
            (fun ρ => ℕ) _ _ (fun i => hval (q3 i)) q10 (@Transfer.Prog.plot_read _ _ _ _ _ _ q12 q14) :); have q16 := (Plot.app (l q2) (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q15) :); have q19 := (fun (q17 : NSA.Obj.El q2.obj) =>
            @instSubHy._proof_1 ℕ instSubNat (hval q1 + 1) (hval (q3 q17)) :); have q20 := (@legal_auto _ _ _ q9 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (hval q1 + 1)) q2 :);
            have q21 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q3 i)) q20 (@Transfer.Prog.plot_read _ _ _ _ _ _ q12 q14) :); have q22 := (Plot.app (l q2) (@Transfer.Prog.plot_read _ _ _ _ _ _ q19 q21) :); (Plot.app
            (Plot.app (@Scale.legal_sub G q2) q16) q22 :) :); have q26 := (@legal_fun (NSA.Obj.El (HFin k)) (fun x => Scale.R G) q5 q25 (instLawElInternalSpaceDyn (HFin k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f
            (hval q1 - hval i) - f (hval q1 + 1 - hval i)) q24 :); (@Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin k)) Scale.sum (instSummatorRElReval q28) (fun i => f (hval q1 - hval i) - f (hval q1 + 1 - hval i)) q26 :)
          have q70 := fun (q34 : Probe) (q35 : NSA.Obj.El q34.obj → NSA.Obj.El (HFin n)) (q36 : Plot q35) => have q68 := (fun (q37 : Probe) (q38 : NSA.Obj.El (Arr q37.obj q34.obj)) (q39 : NSA.Obj.El q37.obj → NSA.Obj.El (HFin k))
            (q40 : Plot q39) => have q43 := (fun (q41 : NSA.Obj.El q37.obj) => @instSubHy._proof_1 ℕ instSubNat (hval (q35 (ieval q38 q41))) (hval (q39 q41)) :); have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
            (Option Unit))) Transfer.Prog.empty q37 :); have q46 := (fun (q45 : NSA.Obj.El q37.obj) => @hval._proof_1 n (q35 (ieval q38 q45)) :); have q47 := (@legal_auto _ _ _ q9 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
            (fixed ℕ) Transfer.Prog.empty n) q37 :); have q48 := (Plot.app (@legal_ieval_const q37.obj q34.obj q38 q37) (plot_id q37) :); have q49 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q47 (Plot.app
            (Plot.asLegal q36 q37) q48) :); have q50 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q35 (ieval q38 i))) q44 (@Transfer.Prog.plot_read _ _ _ _ _ _ q46 q49) :); have q52 := (fun (q51 : NSA.Obj.El q37.obj) =>
            @hval._proof_1 k (q39 q51) :); have q53 := (@legal_auto _ _ _ q9 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q37 :); have q54 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q53 q40 :);
            have q55 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q39 i)) q50 (@Transfer.Prog.plot_read _ _ _ _ _ _ q52 q54) :); have q56 := (Plot.app (l q37) (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q55) :);
            have q59 := (fun (q57 : NSA.Obj.El q37.obj) => @instSubHy._proof_1 ℕ instSubNat (hval (q35 (ieval q38 q57)) + 1) (hval (q39 q57)) :); have q62 := (fun (q60 : NSA.Obj.El q37.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q35
            (ieval q38 q60))) 1 :); have q63 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q37 :); have q64 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q62 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q50 q63) :);
            have q65 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q39 i)) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q44 q64) (@Transfer.Prog.plot_read _ _ _ _ _ _ q52 q54) :); have q66 := (Plot.app (l q37)
            (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 q65) :); (Plot.app (Plot.app (@Scale.legal_sub G q37) q56) q66 :) :);
            (@plot_fun q34 (fun i => NSA.Obj.El (HFin k)) (fun i x => Scale.R G) q5 q25 (fun i => instLawElInternalSpaceDyn (HFin k)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => f (hval (q35 i) - hval i_1) - f (hval
               (q35 i) + 1 - hval i_1)) q68 :)
          have q71 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => NSA.Obj.El (HFin k) → Scale.R G) q5 (Space.hom q5 q25) (instLawElInternalSpaceDyn (HFin n)) (fun x => instLawForallHom) (fun i i_1 => f (hval i - hval i_1) - f
            (hval i + 1 - hval i_1)) q70
          have q72 := @Scale.small_hFinite _ _ qi1
          have q73 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
          have q74 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q73
          have q75 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
          have q76 := @Sums.exchange _ _ _ _ _ _ Scale.sum (instExchangeRElRevalOfSlimSupport q28 (HMeasure.count (HFinset.univ (HFin n)))) _ _ q33 q71
          have q81 := fun (q77 : Probe) (q78 : NSA.Obj.El q77.obj → NSA.Obj.El (HFin k)) (q79 : Plot q78) => @legal_auto _ _ _ (Scale.instAllLegalR G) (f 0) q77
          have q82 := @legal_fun (NSA.Obj.El (HFin k)) (fun x => Scale.R G) q5 q25 (instLawElInternalSpaceDyn (HFin k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f 0) q81
          have q83 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin k)) Scale.sum (instSummatorRElReval q28) (fun i => f 0) q82
          have q84 := @instSupportCount (HFin k) (HFinset.univ (HFin k))
          have q85 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q30 q31 _ q84
          have q86 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q76 q83 True.intro q0)); intro j
      have h := (show Legal (fun i => -f (i-hval j)) by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_neg J) (Plot.app (l J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 - ρ.2)
        (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto (hval j) J))))).sum_step n
      simp only [show 0-hval j = 0 by (suffices q0 : ∀ (k : ℕ) (j : Fin k), 0 - j.val = 0 from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q19 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                                            (q8 : NSA.Rep q6.stage j q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage ℕ 0) :);
                                            have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q11 := (Transfer.Prog.models_push _
                                            (fun ρ => Fin ρ.2) (HFin k) _ j _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k j) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                            (hval j) _ (fun i => (q7 i).val) q9 q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat 0 (hval j)) _ q13 :); have q15 := (Transfer.tr_eq _ _ _ _ _ _ q14
                                            (@Transfer.tr_std q6.stage ℕ 0) :); have q17 := (fun (q16 : ShelfModel.Sample) => q0 (q2 (q6.run q16)) (q7 q16) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q15 q17) :) :);
                                            (Transfer.discharge _ _ (HFin k) _ _ q5 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
                                          exact Transfer.doneClose _ _ q22); rename_i qc0; clear k qc0 hf j h; intro k j); omega, hf (n-hval j) (by 
                                                                            (suffices q0 : ∀ (n k : ℕ) (j : Fin k), n < n - j.val + k from (by
                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 n q2) => have q26 := (fun (q4 : ShelfModel.Sample → ℕ)
                                                                                  (q5 : NSA.Rep q1 k q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                                                  have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q25 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q4 (q8.run i)))
                                                                                  (q10 : NSA.Rep q8.stage j q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q8.run i))
                                                                                  (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4 (q8.run i))
                                                                                  (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q5 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin k) _ j _ q9 q12 q10 :);
                                                                                  have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k j) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _
                                                                                  (fun i => (q9 i).val) q11 q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat n (hval j)) _ q15 :);
                                                                                  have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n - hval j) _ (fun i => q2 (q8.run i) - (q9 i).val)
                                                                                  (@Transfer.Prog.models_empty q8.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4 (q8.run i)) q17
                                                                                  (Rep.reidx q5 q8) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (n - hval j) k) _ q18 :);
                                                                                  have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n - hval j + k) _ (fun i => q2 (q8.run i) - (q9 i).val + q4 (q8.run i)) q11 q19 :);
                                                                                  have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 (q2 (q8.run q22)) (q4
                                                                                  (q8.run q22)) (q9 q22) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.discharge _ _ (HFin k) _ _ q7 q25 :) :);
                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
                                                                                exact Transfer.doneClose _ _ q30); rename_i qc1 qc0; clear n k qc1 qc0 hf j h; intro n k j); omega),
        neg_zero, neg_sub_neg, zero_sub, neg_neg] at h
      exact h

theorem swap_sum [G.Small I] [G.Small A] (f : I → A → G.R) (l : Legal f) :
    Scale.sum (fun i => Scale.sum (fun a => f i a)) =
      Scale.sum (fun a => Scale.sum (fun i => f i a)) := by
  (suffices q0 : ∀ (i : NSA.Obj.El I), (Scale.sum fun a => f i a) = Scale.sum fun i_1 => f i i_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q4 : (Space.{1}) := internalSpace Dyn
      let q15 := Space.witness q4
      have q17 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) A q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@Scale.legal_sum.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi2) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi2)) :); have q14 := (fun (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q1.obj))
        (q10 : NSA.Obj.El q8.obj → NSA.Obj.El A) (q11 : Plot q10) => have q12 := (Plot.app (@legal_ieval_const q8.obj q1.obj q9 q8) (plot_id q8) :); have q13 := (Plot.app (l q8) (Plot.app (Plot.asLegal q3 q8) q12) :);
        (Plot.app q13 q11 :) :); have q16 := (@plot_fun q1 (fun i => NSA.Obj.El A) (fun i x => Scale.R G) q4 q15 (fun i => instLawElInternalSpaceDyn A) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i a => f (q2 i) a) q14 :);
        (Plot.app q7 q16 :)
      have q18 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q15 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun a => f i a) q17
      have q19 := @Scale.small_hFinite _ _ qi1
      have q20 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I q19)) (@Scale.Small.testable _ _ qi1)
      have q21 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q20
      have q22 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q19)) _ _) (fun i => Scale.sum fun a => f i a) q18
      have q32 := fun (q24 : NSA.Obj.El A) => have q29 := (fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El I) (q27 : Plot q26) => Plot.app (Plot.app (l q25) q27) (@legal_auto _ _ _ (NSA.instAllLegalEl A) q24 q25) :);
        have q30 := (@legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q15 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i q24) q29 :);
        (@Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q19)) _ _) (fun i => f i q24) q30 :)
      have q44 := fun (q33 : Probe) (q34 : NSA.Obj.El q33.obj → NSA.Obj.El A) (q35 : Plot q34) => have q42 := (fun (q36 : Probe) (q37 : NSA.Obj.El (Arr q36.obj q33.obj)) (q38 : NSA.Obj.El q36.obj → NSA.Obj.El I) (q39 : Plot q38) =>
        have q40 := (Plot.app (@legal_ieval_const q36.obj q33.obj q37 q36) (plot_id q36) :); (Plot.app (Plot.app (l q36) q39) (Plot.app (Plot.asLegal q35 q36) q40) :) :);
        (@plot_fun q33 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q15 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => f i_1 (q34 i)) q42 :)
      have q45 := @legal_fun (NSA.Obj.El A) (fun x => NSA.Obj.El I → Scale.R G) q4 (Space.hom q4 q15) (instLawElInternalSpaceDyn A) (fun x => instLawForallHom) (fun i i_1 => f i_1 i) q44
      have q46 := @Scale.small_hFinite _ _ qi2
      have q47 := @testable_sub _ (@HFinset.pred A (@HFinset.univ A q46)) (@Scale.Small.testable _ _ qi2)
      have q48 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q47
      have q49 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi2)
      have q50 := @Sums.exchange _ _ _ _ _ _ Scale.sum (@instExchangeRElRevalOfSlimSupport I A G (@HMeasure.count I (@HFinset.univ I q19)) _ _ (@HMeasure.count A (@HFinset.univ A q46)) _ _) _ _ q32 q45
      have q51 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q21 q22 _ (@instSupportCount I (@HFinset.univ I q19))
      have q52 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q23 q50 True.intro q0)); intro; rfl

namespace Screen
variable (s : Screen A V) (F : V.Flag)

theorem sort (p q) :
    s.mass F p + s.mass F q ≤ s.mass F (p ∩ₚ q) + s.mass F (p ∪ₚ q) := by
  unfold mass
  rw [s.cap (fun _ => mem_cap),s.cup (fun _ => mem_cup)]
  exact F.supermodular_moment ..

theorem split (p q) : s.mass F (p ∩ₚ q) + s.mass F (p ∩ₚ ¬ₚq) ≤ s.mass F p := by
  apply (s.sort ..).trans
  rw [s.mass_none _ (by simp; grind),zero_add]
  apply le_of_eq; congr 1
  exact ipred_ext (by simp; grind)

/-- Mass loss splitting the full domain in two. -/
def crossing (p : IPred A) := F.tr - s.mass F p - s.mass F (¬ₚp)

theorem legal_crossing : Legal s.crossing := by unfold crossing; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (Plot.app
                                                  (legal_tr J_1) (legal_auto V J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (legal_mass s J_1) (Plot.app
                                                  (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (Plot.app (Plot.app (legal_mass s J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1)))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (fun ρ a => ¬ρ.2 a) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop)
  (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) J_1) ‹Plot x_1›)))

/-- Local split costs no more, by supermodularity. -/
theorem split_fee (p q) :
    s.mass F p ≤ s.mass F (p ∩ₚ q) + s.mass F (p ∩ₚ ¬ₚq) + s.crossing F q := by
  have t := s.sort F (p ∪ₚ q) (¬ₚq)
  rw [show (p ∪ₚ q) ∩ₚ ¬ₚq = p ∩ₚ ¬ₚq from ipred_ext (by simp; grind),
    s.mass_all _ (p:=(p ∪ₚ q) ∪ₚ ¬ₚq) (by simp; grind)] at t
  unfold crossing
  linarith only [t,s.sort F p q]

variable [G.Small I]

/-- Loss to reading. -/
def toll (y : A ⟶ᵢ I) (p : IPred A) :=
  s.mass F p - Scale.sum (fun i => s.mass F (p ∩ₚ fiber y i))

omit [G.Small I] in
theorem legal_toll : Legal (s.toll (I:=I)) := by unfold toll; exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Scale.legal_sub J_3)
                                                   (Plot.app (Plot.app (legal_mass s J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                   (plot_id J_3)))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Scale.legal_sum J_3) (legal_auto I J_3)) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (plot_fun fun J_4 r_3 x_4 a =>
  Plot.app (Plot.app (legal_mass s J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4))))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∧ ρ.2 a) (Transfer.Prog.plot_push
  ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty A) J_4) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Prop) (fun ρ a => ρ.1.2 a = ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.2)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty A) I) J_4) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) ‹Plot x_4›))))))

variable (y : A ⟶ᵢ I)

theorem toll_nonneg (h : F.Within 0 1) (p) : 0 ≤ s.toll F y p :=
  sub_nonneg.mpr (s.packing (l := by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∧ ρ.2 a)
                                       (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) p) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Prop)
    (fun ρ a => ρ.1.2 a = ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (A ⟶ᵢ I)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) y) J) ‹Plot x›)))) h _ p (by simp; grind)
    (by simp; grind))

theorem toll_split (p q) :
    s.toll F y p ≤ s.toll F y (p ∩ₚ q) + s.toll F y (p ∩ₚ ¬ₚq) + s.crossing F q := by
  unfold toll
  apply (sub_le_sub_right (s.split_fee F p q) _).trans
  rw [sub_add_sub_comm,sub_add_eq_add_sub]
  apply sub_le_sub le_rfl
  (suffices qqq0 : ∀ (i : NSA.Obj.El I), mass s F (Mask.cap (Mask.cap p q) (fiber y i)) + mass s F (Mask.cap (Mask.cap p (inv q)) (fiber y i)) ≤ mass s F (Mask.cap p (fiber y i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1
      have qq8 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))))
      let qq9 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A
      have qq13 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))))
      let qq14 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) qq9 I) y
      have qq18 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El I) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F qq1 :); have qq7 := (fun (qq5 : NSA.Obj.El qq1.obj) => @cap._proof_1 A
        (Mask.cap p q) (fiber y (qq2 qq5)) :); have qq10 := (@legal_auto _ _ _ qq8 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) qq9 (Mask.cap p q)) qq1 :); have qq12 := (fun (qq11 : NSA.Obj.El qq1.obj) =>
        @fiber._proof_1 A I y (qq2 qq11) :); have qq15 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ qq13 qq14 qq1) qq3 :); have qq16 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Prop) _ _ (fun i => fiber y
        (qq2 i)) qq10 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq12 qq15) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mass G kx C V A s qq1) qq4) (fun i => Mask.cap (Mask.cap p q) (fiber y (qq2 i)))
                                                                              (@Transfer.Prog.plot_read _ _ _ _ _ _ qq7 qq16) :)
      let qq19 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have qq20 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) qq19 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => mass s F (Mask.cap (Mask.cap p q) (fiber y i))) qq18
      have qq21 := @Scale.small_hFinite _ _ qqi1
      have qq22 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I qq21)) (@Scale.Small.testable _ _ qqi1)
      have qq23 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq22
      have qq24 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qqi1)
      have qq25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I qq21)) _ _) (fun i => mass s F (Mask.cap (Mask.cap p q) (fiber y i))) qq20
      have qq39 := fun (qq26 : Probe) (qq27 : NSA.Obj.El qq26.obj → NSA.Obj.El I) (qq28 : Plot qq27) => have qq29 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F qq26 :); have qq32 := (fun (qq30 : NSA.Obj.El qq26.obj) =>
        @cap._proof_1 A (Mask.cap p (inv q)) (fiber y (qq27 qq30)) :); have qq33 := (@legal_auto _ _ _ qq8 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) qq9 (Mask.cap p (inv q))) qq26 :); have qq35 := (fun
        (qq34 : NSA.Obj.El qq26.obj) => @fiber._proof_1 A I y (qq27 qq34) :); have qq36 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ qq13 qq14 qq26) qq28 :); have qq37 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
        ρ.1.2 → Prop) _ _ (fun i => fiber y (qq27 i)) qq33 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq35 qq36) :);
        (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mass G kx C V A s qq26) qq29) (fun i => Mask.cap (Mask.cap p (inv q)) (fiber y (qq27 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq32 qq37) :)
      have qq40 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) qq19 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => mass s F (Mask.cap (Mask.cap p (inv q)) (fiber y i))) qq39
      have qq41 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I qq21)) _ _) (fun i => mass s F (Mask.cap (Mask.cap p (inv q)) (fiber y i))) qq40
      have qq54 := fun (qq42 : Probe) (qq43 : NSA.Obj.El qq42.obj → NSA.Obj.El I) (qq44 : Plot qq43) => have qq45 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F qq42 :); have qq47 := (fun (qq46 : NSA.Obj.El qq42.obj) =>
        @cap._proof_1 A p (fiber y (qq43 qq46)) :); have qq48 := (@legal_auto _ _ _ qq8 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) qq9 p) qq42 :); have qq50 := (fun (qq49 : NSA.Obj.El qq42.obj) =>
        @fiber._proof_1 A I y (qq43 qq49) :); have qq51 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ qq13 qq14 qq42) qq44 :); have qq52 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Prop) _ _ (fun i => fiber y
        (qq43 i)) qq48 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq50 qq51) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mass G kx C V A s qq42) qq45) (fun i => Mask.cap p (fiber y (qq43 i)))
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ qq47 qq52) :)
      have qq55 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) qq19 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => mass s F (Mask.cap p (fiber y i))) qq54
      have qq56 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I qq21)) _ _) (fun i => mass s F (Mask.cap p (fiber y i))) qq55
      have qq57 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq23 qq24 _ (@instSupportCount I (@HFinset.univ I qq21))
      have qq58 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ (Sums.add _ qq25 qq41) qq56 True.intro qqq0)); intro i

  have swap r : p ∩ₚ r ∩ₚ fiber y i = p ∩ₚ fiber y i ∩ₚ r :=
    ipred_ext (by simp; grind)
  rw [swap,swap (¬ₚq)]
  exact s.split ..

theorem toll_constant (h : F.Within 0 1) (p : IPred A)
    (c : ∀ a, a ∈ p → ∀ b, b ∈ p → y a = y b) : s.toll F y p = 0 := by
  apply le_antisymm _ (s.toll_nonneg F y h p)
  apply sub_nonpos.mpr
  by_cases e : ∃ a, a ∈ p
  · obtain ⟨a,ha⟩ := e
    apply le_trans _ (Scale.single_le_sum (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_mass s J) (legal_auto F J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop))
      (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∧ ρ.2 a) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop)
      (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) p) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.2) (fun ρ =>
      ρ.1.1.1.2 → Prop) (fun ρ a => ρ.1.2 a = ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
      ρ.1.2 → ρ.2) (A ⟶ᵢ I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) y) J) ‹Plot x›)))))
      (fun _ => s.mass_nonneg h _) (y a))
    exact s.mass_mono h (by simp; exact fun b hb => ⟨hb,c b hb a ha⟩)
  · push Not at e
    rw [s.mass_none _ e]
    (suffices q0 : ∀ (i : NSA.Obj.El I), 0 ≤ mass s F (Mask.cap p (fiber y i)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @Scale.small_hFinite _ _ qi1
        have q2 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I q1)) (@Scale.Small.testable _ _ qi1)
        have q3 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q2
        have q4 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
        have q5 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q1)) _ _)
        have q12 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))))
        have q16 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))))
        have q21 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El I) (q8 : Plot q7) => have q9 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F q6 :); have q11 := (fun (q10 : NSA.Obj.El q6.obj) => @cap._proof_1 A p (fiber y
          (q7 q10)) :); have q13 := (@legal_auto _ _ _ q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) p) q6 :);
          have q15 := (fun (q14 : NSA.Obj.El q6.obj) => @fiber._proof_1 A I y (q7 q14) :); have q17 := (@legal_auto _ _ _ q16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A I) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) y) q6 :); have q18 := (Transfer.Prog.plot_push _ (fun ρ =>
          ρ.1.2) q17 q8 :); have q19 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Prop) _ _ (fun i => fiber y (q7 i)) q13 (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q18) :);
          (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mass G kx C V A s q6) q9) (fun i => Mask.cap p (fiber y (q7 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q11 q19) :)
        have q22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => mass s F (Mask.cap p
          (fiber y i))) q21
        have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q1)) _ _) (fun i => mass s F (Mask.cap p (fiber y i))) q22
        have q24 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q3 q4 _ (@instSupportCount I (@HFinset.univ I q1))
        have q25 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q5 q23 True.intro q0)); intro; exact s.mass_nonneg h _

/-- Can charge reading y first, then reading z on each class. -/
theorem toll_comp {J : NSA.Obj.{0}} [G.Small J] (z : A ⟶ᵢ J) (h : F.Within 0 1) (p) :
    s.toll F z p ≤
      s.toll F y p + Scale.sum (fun i => s.toll F z (p ∩ₚ fiber y i)) := by
  unfold toll
  rw [Scale.sum_sub (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_mass s J) (legal_auto F J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop)
    (fun ρ a => ρ.1.2 a ∧ ρ.2 a) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) p) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Prop)
    (fun ρ a => ρ.1.2 a = ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (A ⟶ᵢ I)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) y) J) ‹Plot x›)))))
    (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J_1) (legal_auto J J_1)) (plot_proof fun i => ‹Scale.Small G J›)) (plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (legal_mass s J_2)
    (legal_auto F J_2)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∧ ρ.2 a) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty A) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∧ ρ.2 a) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty A) p) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Prop) (fun ρ a => ρ.1.2 a = ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (A ⟶ᵢ I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) y) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))))))
    (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Prop)
    (fun ρ a => ρ.1.2 a = ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (A ⟶ᵢ J)
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty A) J) z) J_2) ‹Plot x_1›)))))), ←add_sub_assoc, sub_add_cancel]
  apply sub_le_sub le_rfl
  rw [swap_sum (l := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (legal_mass s J_2) (legal_auto F J_2)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∧ ρ.2 a) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) J_2) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∧ ρ.2 a) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) p) J_2) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Prop) (fun ρ a => ρ.1.2 a = ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.2)
    (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (A ⟶ᵢ I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty A) I) y) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))))) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Prop) (fun ρ a => ρ.1.2 a = ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.2)
    (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (A ⟶ᵢ J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty A) J) z) J_2) ‹Plot x_1›))))) (fun i j => s.mass F (p ∩ₚ fiber y i ∩ₚ fiber z j))]
  (suffices q0 : ∀ (i : NSA.Obj.El J), (Scale.sum fun i_1 => mass s F (Mask.cap (Mask.cap p (fiber y i_1)) (fiber z i))) ≤ mass s F (Mask.cap p (fiber z i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q15 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
      let q16 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A
      have q19 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))))
      let q20 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) q16 p
      have q23 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))))
      let q30 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) q16 J) z
      let q36 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q38 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El J) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q6 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@Scale.legal_sum.{0} G q1) q4) (fun (q5 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q5 : NSA.Obj.El q1.obj) => qi1)) :); have q35 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q1.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El I)
        (q10 : Plot q9) => have q11 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F q7 :); have q14 := (fun (q12 : NSA.Obj.El q7.obj) => @cap._proof_1 A (Mask.cap p (fiber y (q9 q12))) (fiber z (q2 (ieval q8 q12))) :);
        have q18 := (fun (q17 : NSA.Obj.El q7.obj) => @cap._proof_1 A p (fiber y (q9 q17)) :); have q22 := (fun (q21 : NSA.Obj.El q7.obj) => @fiber._proof_1 A I y (q9 q21) :); have q24 := (@legal_auto _ _ _ q23 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) q16 I) y) q7 :); have q25 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.2) q24 q10 :); have q26 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Prop) _ _ (fun i => fiber y (q9 i)) (@legal_auto _ _ _ q19 q20 q7) (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q25) :);
        have q27 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => Mask.cap p (fiber y (q9 i))) (@legal_auto _ _ _ q15 q16 q7) (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q26) :); have q29 := (fun
        (q28 : NSA.Obj.El q7.obj) => @fiber._proof_1 A J z (q2 (ieval q8 q28)) :); have q31 := (Plot.app (@legal_ieval_const q7.obj q1.obj q8 q7) (plot_id q7) :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2)
        (@legal_auto _ _ _ q23 q30 q7) (Plot.app (Plot.asLegal q3 q7) q31) :); have q33 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Prop) _ _ (fun i => fiber z (q2 (ieval q8 i))) q27 (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q32) :);
        (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mass G kx C V A s q7) q11) (fun i => Mask.cap (Mask.cap p (fiber y (q9 i))) (fiber z (q2 (ieval q8 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q33) :) :); have q37 := (@plot_fun q1
        (fun i => NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn) q36 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => mass s F (Mask.cap (Mask.cap p (fiber y i_1)) (fiber z
        (q2 i)))) q35 :); (Plot.app q6 q37 :)
      have q39 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) q36 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun i_1 => mass s F (Mask.cap (Mask.cap p
        (fiber y i_1)) (fiber z i))) q38
      have q40 := @Scale.small_hFinite _ _ qi2
      have q41 := @testable_sub _ (@HFinset.pred J (@HFinset.univ J q40)) (@Scale.Small.testable _ _ qi2)
      have q42 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q41
      have q43 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi2)
      have q44 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) Scale.sum (@instSummatorRElReval J G (@HMeasure.count J (@HFinset.univ J q40)) _ _) (fun i => Scale.sum fun i_1 => mass s F (Mask.cap (Mask.cap p (fiber y i_1))
        (fiber z i))) q39
      have q56 := fun (q45 : Probe) (q46 : NSA.Obj.El q45.obj → NSA.Obj.El J) (q47 : Plot q46) => have q48 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F q45 :); have q50 := (fun (q49 : NSA.Obj.El q45.obj) => @cap._proof_1 A p
        (fiber z (q46 q49)) :); have q52 := (fun (q51 : NSA.Obj.El q45.obj) => @fiber._proof_1 A J z (q46 q51) :); have q53 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q23 q30 q45) q47 :);
        have q54 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Prop) _ _ (fun i => fiber z (q46 i)) (@legal_auto _ _ _ q19 q20 q45) (@Transfer.Prog.plot_read _ _ _ _ _ _ q52 q53) :);
        (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mass G kx C V A s q45) q48) (fun i => Mask.cap p (fiber z (q46 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 q54) :)
      have q57 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) q36 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => mass s F (Mask.cap p (fiber z i))) q56
      have q58 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) Scale.sum (@instSummatorRElReval J G (@HMeasure.count J (@HFinset.univ J q40)) _ _) (fun i => mass s F (Mask.cap p (fiber z i))) q57
      have q59 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q42 q43 _ (@instSupportCount J (@HFinset.univ J q40))
      have q60 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q44 q58 True.intro q0)); intro j
  exact s.packing (l := by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∧ ρ.2 a)
                             (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a =>
    ρ.1.2 a ∧ ρ.2 a) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) p) J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Prop)
    (fun ρ a => ρ.1.2 a = ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (A ⟶ᵢ I)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) y) J_1) ‹Plot x›))))) (legal_auto
    (fiber z j) J_1))) h _ _ (by simp; grind) (by simp; grind)

/-- Charge reading membership via finer state. -/
theorem terminal (h : F.Within 0 1) (p q : IPred A)
    (e : ∀ a, a ∈ p → ∀ b, b ∈ p → y a = y b → a ∈ q → b ∈ q) :
    s.mass F p ≤ s.mass F (p ∩ₚ q) + s.mass F (p ∩ₚ ¬ₚq) + s.toll F y p := by
  suffices g : Scale.sum (fun i => s.mass F (p ∩ₚ fiber y i)) ≤
      s.mass F (p ∩ₚ q) + s.mass F (p ∩ₚ ¬ₚq) by
    unfold toll; linarith only [g]
  apply le_trans _ (add_le_add
    (sub_nonneg.mp (s.toll_nonneg F y h (p ∩ₚ q)))
    (sub_nonneg.mp (s.toll_nonneg F y h (p ∩ₚ ¬ₚq))))
  (suffices qqq0 : ∀ (i : NSA.Obj.El I), mass s F (Mask.cap p (fiber y i)) ≤ mass s F (Mask.cap (Mask.cap p q) (fiber y i)) + mass s F (Mask.cap (Mask.cap p (inv q)) (fiber y i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1
      have qq7 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))))
      let qq8 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A
      have qq12 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))))
      let qq13 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) qq8 I) y
      have qq17 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El I) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F qq1 :); have qq6 := (fun (qq5 : NSA.Obj.El qq1.obj) => @cap._proof_1 A p
        (fiber y (qq2 qq5)) :); have qq9 := (@legal_auto _ _ _ qq7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) qq8 p) qq1 :); have qq11 := (fun (qq10 : NSA.Obj.El qq1.obj) => @fiber._proof_1 A I y
        (qq2 qq10) :); have qq14 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ qq12 qq13 qq1) qq3 :); have qq15 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Prop) _ _ (fun i => fiber y (qq2 i)) qq9
        (@Transfer.Prog.plot_read _ _ _ _ _ _ qq11 qq14) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mass G kx C V A s qq1) qq4) (fun i => Mask.cap p (fiber y (qq2 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq6 qq15) :)
      let qq18 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have qq19 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) qq18 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => mass s F (Mask.cap p (fiber y i))) qq17
      have qq20 := @Scale.small_hFinite _ _ qqi1
      have qq21 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I qq20)) (@Scale.Small.testable _ _ qqi1)
      have qq22 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq21
      have qq23 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qqi1)
      have qq24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I qq20)) _ _) (fun i => mass s F (Mask.cap p (fiber y i))) qq19
      have qq38 := fun (qq25 : Probe) (qq26 : NSA.Obj.El qq25.obj → NSA.Obj.El I) (qq27 : Plot qq26) => have qq28 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F qq25 :); have qq31 := (fun (qq29 : NSA.Obj.El qq25.obj) =>
        @cap._proof_1 A (Mask.cap p q) (fiber y (qq26 qq29)) :); have qq32 := (@legal_auto _ _ _ qq7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) qq8 (Mask.cap p q)) qq25 :); have qq34 := (fun
        (qq33 : NSA.Obj.El qq25.obj) => @fiber._proof_1 A I y (qq26 qq33) :); have qq35 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ qq12 qq13 qq25) qq27 :); have qq36 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
        ρ.1.2 → Prop) _ _ (fun i => fiber y (qq26 i)) qq32 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq34 qq35) :);
        (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mass G kx C V A s qq25) qq28) (fun i => Mask.cap (Mask.cap p q) (fiber y (qq26 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq31 qq36) :)
      have qq39 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) qq18 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => mass s F (Mask.cap (Mask.cap p q) (fiber y i))) qq38
      have qq40 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I qq20)) _ _) (fun i => mass s F (Mask.cap (Mask.cap p q) (fiber y i))) qq39
      have qq54 := fun (qq41 : Probe) (qq42 : NSA.Obj.El qq41.obj → NSA.Obj.El I) (qq43 : Plot qq42) => have qq44 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F qq41 :); have qq47 := (fun (qq45 : NSA.Obj.El qq41.obj) =>
        @cap._proof_1 A (Mask.cap p (inv q)) (fiber y (qq42 qq45)) :); have qq48 := (@legal_auto _ _ _ qq7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) qq8 (Mask.cap p (inv q))) qq41 :); have qq50 := (fun
        (qq49 : NSA.Obj.El qq41.obj) => @fiber._proof_1 A I y (qq42 qq49) :); have qq51 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ qq12 qq13 qq41) qq43 :); have qq52 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
        ρ.1.2 → Prop) _ _ (fun i => fiber y (qq42 i)) qq48 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq50 qq51) :);
        (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mass G kx C V A s qq41) qq44) (fun i => Mask.cap (Mask.cap p (inv q)) (fiber y (qq42 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq47 qq52) :)
      have qq55 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) qq18 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => mass s F (Mask.cap (Mask.cap p (inv q)) (fiber y i))) qq54
      have qq56 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I qq20)) _ _) (fun i => mass s F (Mask.cap (Mask.cap p (inv q)) (fiber y i))) qq55
      have qq57 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq22 qq23 _ (@instSupportCount I (@HFinset.univ I qq20))
      have qq58 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ qq24 (Sums.add _ qq40 qq56) True.intro qqq0)); intro i

  by_cases w : ∃ a, a ∈ p ∧ a ∈ q ∧ y a = i
  · apply le_trans _ (le_add_of_nonneg_right (s.mass_nonneg h _))
    exact s.mass_mono h (by simp; grind)
  · apply le_trans _ (le_add_of_nonneg_left (s.mass_nonneg h _))
    exact s.mass_mono h (by simp; grind)

set_option maxHeartbeats 4000000 in
/-- Reading with margin. Use `toll_split` to charge removing a window
(which itself has toll zero) at the price of a binary wall crossing.
Sliding telescopes to k times toll; u times crossings sum paid by width. -/
theorem price_toll (h : F.Within 0 1) (p : IPred A) (x : A ⟶ᵢ fixed ℕ)
    {n k : ℕˢ} (mn : G.Mod n) (mk : G.Mod k)
    (b : ∀ a, x a ≤ n)
    (locality : ∀ a, a ∈ p → ∀ b, b ∈ p → x a ≤ x b + k → x b ≤ x a + k → y a = y b)
    {u : ℝˢ} {P M : V.Flag} (pos : 0 ≤ u) (m : G.Mod u)
    (w : s.Paint (fun a => u * x a) P)
    (v : s.Paint (fun a => -u * x a) M) :
    G.res u * G.res k * s.toll F y p ≤ width P M F := by
  have := Scale.small_hFin mk
  have : G.Small (HFin (n+k)) := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 : (Hy ℝ) := hnatCast (n + k)
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       let q6 := Tropic.Step.two q5
                                                       have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       let q8 := Tropic.Step.one q5
                                                       have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                       have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                                                       have q12 := Tropic.X.NF.scale q5 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ)
                                                         (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q11
                                                       have q15 := fun (q3 : ¬Tropic.Cmp q5 q6 2 q8) => have q9 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q5) q3 :); have q13 := (Tropic.X.D.donePos _ _ _ _
                                                         (Tropic.X.D.scale _ _ _ _ _ _ _ _ q9 q11) q12 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q13) :)
                                                       have q18 := fun (q16 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q16)
                                                       have q19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18
                                                       let q21 : (Hy ℝ) := hnatCast k
                                                       let q22 : (Hy ℝ) := hnatCast n
                                                       let q25 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => q21) fun h => q22) }
                                                       let q30 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                       let q31 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q30
                                                       have q33 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       let q34 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                       let q35 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q34
                                                       have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q38 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q30) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                                                         (⟨0, 1, 0⟩) q34)
                                                       let q40 := q22 + q21
                                                       have q41 := Tropic.Op.aliasEq q5 q2 q40 (Cash.NSARules.nat_add n k)
                                                       have q42 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q31 q35
                                                       let q43 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q31 q35
                                                       have q44 := Tropic.X.NF.add q5 q22 q21 q40 q31 q35 q43 rfl (Tropic.X.NF.atom q5 q22) (Tropic.X.NF.atom q5 q21) q42
                                                       have q45 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q30
                                                       have q46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                                       have q47 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q34
                                                       have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                                                       have q49 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q46 q48 q42
                                                       have q50 := Tropic.X.NF.scale q5 q40 q2 q43 q43 0 1 0 0 (@Eq.refl Bool true) q41 q44 q49
                                                       have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q53 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                       have q54 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q51 q52 q53
                                                       have q60 := Tropic.checked q5 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                       have q62 := fun (q1 : ¬Scale.Mod G q2) => have q29 := (fun (q23 : Tropic.Cmp q5 q6 q2 q22) => have q24 := (Tropic.Step.cmp_link _ _ _ _ q23 (Tropic.Step.cmp_z q5
                                                         (Scale.v G) q2 q8 q1) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 3 q22 7 rfl rfl) _ _ (Tropic.spot_intro q5 q25 0 q8 7 rfl rfl) mn q24
                                                         (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q25 3 q22 7 rfl rfl) q23
                                                         (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q8 7 rfl rfl) _ _
                                                         (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) q1 q19 _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) (@Tropic.checked q5 q25 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :);
                                                         have q32 := (Tropic.X.D.small q5 true q2 true q22 q31 (Tropic.X.NF.atom q5 q22) q29 :); have q56 := (fun (q20 : ¬Tropic.Cmp q5 q6 q2 q21) =>
                                                         have q36 := (Tropic.X.D.small q5 true q2 true q21 q35 (Tropic.X.NF.atom q5 q21) q20 :); have q39 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q32 q33)
                                                         (Tropic.X.D.negate _ _ _ _ _ q36 q37) q38 :); have q55 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (n + k)) (Tropic.X.D.doneNeg _ _ _ _ _ q39 q50 q54) :); (Tropic.Step.cmp_z q5
                                                         (Scale.v G) q2 q8 q1 q55 :) :); have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :);
                                                         have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 2 q21 7 rfl rfl) _ _ (Tropic.spot_intro q5 q25 0 q8 7 rfl rfl) mk q57 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
                                                         have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q25 2 q21 7 rfl rfl) (Classical.byContradiction q56) (Tropic.Step.cmp_z q5
                                                         (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q25 0 q8 7 rfl rfl) _ _
                                                         (Tropic.spot_intro q5 q25 1 q2 7 rfl rfl) q1 q19 _ (Tropic.Mag.plus _ _ _ _ q58 _ q59) q60 :); (Tropic.Mag.finish _ _ q61 :)
                                                       exact Classical.byContradiction q62))
  have b' : ∀ a, x a ≤ n+k := by (suffices q0 : ∀ {A : Type} (x : A → ℕ) {n : ℕ}, (∀ (a : A), x a ≤ n) → ∀ {k : ℕ} (a : A), x a ≤ n + k from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                       (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q4
                                       (@Transfer.tr_std q1 Type ℕ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q55 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℕ)
                                       (q9 : NSA.Rep q7.stage x q8) => have q53 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : NSA.Rep q7.stage n q10) => have q24 := (fun (q12 : NSA.Obj.El A) (q13 : Reidx q7.stage)
                                       (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i))) (q15 : NSA.Rep q13.stage q12 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2
                                       (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
                                       (fun i => ℕ) q16 (@Transfer.tr_std q13.stage Type ℕ) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) _ x _ (fun i => q8 (q13.run i)) q17 (Rep.reidx q9 q13) :);
                                       have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q12 _ q14 q18 q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) x q12) _ q19 :);
                                       have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x q12) _ (fun i => q8 (q13.run i) (q14 i)) (@Transfer.Prog.models_empty q13.stage) q20 :);
                                       have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q10 (q13.run i)) q21 (Rep.reidx q11 q13) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :) :);
                                       have q25 := (@Transfer.tr_all q7.stage A (fun i => q2 (q7.run i)) (fun a => ieval x a ≤ n) (fun i a => q8 i a ≤ q10 i) (Rep.reidx q3 q7) q24 :); have q52 := (fun (q26 : Reidx q7.stage)
                                       (q27 : ∀ (i : ShelfModel.Sample) (a : q2 (q7.run (q26.run i))), q8 (q26.run i) a ≤ q10 (q26.run i)) => have q50 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : NSA.Rep q26.stage k q28) => have q45 := (fun
                                       (q30 : NSA.Obj.El A) (q31 : Reidx q26.stage) (q32 : (i : ShelfModel.Sample) → q2 (q7.run (q26.run (q31.run i)))) (q33 : NSA.Rep q31.stage q30 q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q26.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q26) q31) :);
                                       have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q34 (@Transfer.tr_std q31.stage Type ℕ) :); have q36 := (Transfer.Prog.models_push _
                                       (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) _ x _ (fun i => q8 (q26.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q9 q26) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                       ρ.1.1.2) A _ q30 _ q32 q36 q33 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) x q30) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                       (ieval x q30) _ (fun i => q8 (q26.run (q31.run i)) (q32 i)) (@Transfer.Prog.models_empty q31.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q10 (q26.run
                                       (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q11 q26) q31) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q28 (q31.run i)) q40
                                       (Rep.reidx q29 q31) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n k) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + k) _
                                       (fun i => q10 (q26.run (q31.run i)) + q28 (q31.run i)) q39 q42 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :) :); have q46 := (@Transfer.tr_all q26.stage A (fun i => q2 (q7.run
                                       (q26.run i))) (fun a => ieval x a ≤ n + k) (fun i a => q8 (q26.run i) a ≤ q10 (q26.run i) + q28 i) (Rep.reidx (Rep.reidx q3 q7) q26) q45 :); have q48 := (fun (q47 : ShelfModel.Sample) => @q0 _ _ _
                                       (q27 q47) (q28 q47) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q46 q48) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage Type ℕ) q50 :) :);
                                       (Transfer.dischargeProof _ _ _ b _ q25 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q53 :) :); (Transfer.discharge _ _ (Arr A (fixed ℕ)) _ _ q6 q55 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q57 :)
                                     exact Transfer.doneClose _ _ q59); rename_i qc0; clear A s y price_toll p x n k mn mk b locality w v qc0 this; intro A x n b k); intro a; exact (b a).trans (by omega)
  rw [width,w.rise F x (n+k) b' pos m,v.fall F x (n+k) b' pos m,
    ←mul_neg, ←mul_sub, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by (set_option backward.isDefEq.respectTransparency false in
                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                         let q5 := Scale.R.val (Scale.res G u)
                                         let q6 := u - q5
                                         let q7 := Tropic.Step.one q4
                                         let q8 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5
                                         let q9 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q7) fun h => q8)) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4
                                           (fun h => u) fun h => Tropic.Step.zero q4)) }
                                         have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 u 9 rfl rfl) (Tropic.Op.subRow q4 u q5)
                                         have q11 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q9 4 u 9 rfl rfl) pos
                                         let q23 := Tropic.Step.two q4
                                         have q25 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5))
                                         have q33 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q7 q6) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G u) m)
                                         have q37 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 q8 _ (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl) q5 _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) _ _
                                           (@Tropic.spot_intro q4 q9 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q5)))
                                         have q38 := Tropic.spot_intro q4 q9 5 (Tropic.Step.zero q4) 9 rfl rfl
                                         have q46 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                         have q48 := fun (q1 : ¬0 ≤ Scale.res G u) => have q16 := (fun (q15 : Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q15) :); have q18 := (fun
                                           (q2 : ¬Tropic.Promo q4 true q5 q6) => have q12 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) q2 :); have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                           (Nat.pow 9 4)) q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q12 :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q10) _ q13 :);
                                           (Tropic.Lin.finish q4 q9 true q5 false (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 9 0))))) q14 0 (@Tropic.checked q4 q9 _ 9 rfl rfl) q16 :) :); have q19 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q18) :); have q22 := (fun
                                           (q20 : Tropic.Good q4 false false q5) => have q21 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (Scale.res G u)) (Tropic.Step.of_zero q4 q5 false q20) :); (q1 q21 :) :);
                                           have q29 := (fun (q26 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5) => have q27 := (Tropic.Step.of_zero q4 q5 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q5) q26) :); have q28 := (@Iff.mpr _
                                           (Tropic.Good q4 true false q5) (@RTrop.le G 0 (Scale.res G u)) q27 :); (q1 q28 :) :); have q30 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 (Scale.res G u)) (Iff.mpr q25 q29) :); have q32 := (fun
                                           (q24 : ¬Tropic.Cmp q4 (Scale.v G) q7 q8) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q8) (@Iff.refl _) q30 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (Tropic.spot_intro q4 q9 1 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.rootMark q4 (Scale.v G)) :);
                                           have q35 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) q19 q22 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                           have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) :); have q43 := (fun (q36 : ¬Tropic.Cmp q4 q23 q8 q5) =>
                                           have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))
                                           (Tropic.Lin.ofGood _ _ false q8 true _ _ q38 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q39 :); (Tropic.Lin.finish q4 q9 false q8 true (Tropic.Pack.spot (Nat.pow 9 2))
                                           (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0
                                           (@Tropic.checked q4 q9 _ 9 rfl rfl) q41 :) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl)
                                           (Classical.byContradiction q43) q41 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q45 := (Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q35 _ q44) :);
                                           have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q7 9 rfl rfl) q33 (Tropic.Step.cmp_link _ q23 _ _ q19 q22) _ q45 q46 :);
                                           (Tropic.Mag.finish _ _ q47 :)
                                         exact Classical.byContradiction q48))
  let f i := s.toll F y (p ∩ₚ wall x i)
  have z : ∀ i, i+k > n+k → f i = 0 := by
    intro i l
    apply s.toll_constant F y h
    intro a ha
    simp at ha; have r := ha.2
    have r' := b a
    exfalso
    (suffices q0 : ∀ {n k : ℕ} (i : ℕ), n + k < i + k → ∀ {A : Type} (x : A → ℕ) (a : A), i ≤ x a → x a ≤ n → False from (by
        set_option backward.isDefEq.respectTransparency false in
        have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 n q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q67 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : NSA.Rep q1 k q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat n k) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + k) _ (fun i => q2 i + q4 i) (@Transfer.Prog.models_empty q1) q10 :); have q65 := (fun
          (q6 : ShelfModel.Sample → ℕ) (q7 : NSA.Rep q1 i q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ k _ q4 q12 q5 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i k) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (i + k) _ (fun i =>
          q6 i + q4 i) q11 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q64 := (fun (q17 : Reidx q1) (q18 : ∀ (i : ShelfModel.Sample), q2 (q17.run i) + q4 (q17.run i) < q6 (q17.run i) + q4
          (q17.run i)) => have q62 := (fun (q19 : ShelfModel.Sample → Type) (q20 : NSA.Rep q17.stage A q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q19
          (@Transfer.Prog.models_empty q17.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q21 (@Transfer.tr_std q17.stage Type ℕ) :);
          have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q60 := (fun (q24 : Reidx q17.stage) (q25 : (i : ShelfModel.Sample) → q19 (q24.run i) → ℕ) (q26 : NSA.Rep q24.stage x q25) => have q58 := (fun
          (q27 : Reidx q24.stage) (q28 : (i : ShelfModel.Sample) → q19 (q24.run (q27.run i))) (q29 : NSA.Rep q27.stage a q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q6 (q17.run (q24.run
          (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q24) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q19 (q24.run
          (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q20 q24) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q31
          (@Transfer.tr_std q27.stage Type ℕ) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) _ x _ (fun i => q25 (q27.run i)) q32 (Rep.reidx q26 q27) :); have q34 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) A _ a _ q28 q33 q29 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) x a) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x a) _ (fun i => q25
          (q27.run i) (q28 i)) q30 q35 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q57 := (fun (q38 : Reidx q27.stage) (q39 : ∀ (i : ShelfModel.Sample), q6 (q17.run (q24.run (q27.run
          (q38.run i)))) ≤ q25 (q27.run (q38.run i)) (q28 (q38.run i))) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx q20 q24) q27) q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i =>
          q19 (q24.run (q27.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q41
          (@Transfer.tr_std q38.stage Type ℕ) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) _ x _ (fun i => q25 (q27.run (q38.run i))) q42 (Rep.reidx (Rep.reidx q26 q27) q38) :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ (fun i => q28 (q38.run i)) q43 (Rep.reidx q29 q38) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) x a) _ q44 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x a) _ (fun i => q25 (q27.run (q38.run i)) (q28 (q38.run i))) (@Transfer.Prog.models_empty q38.stage) q45 :); have q47 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q17) q24) q27) q38 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q17.run (q24.run (q27.run (q38.run i))))) q46 q47 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q48 :); have q56 := (fun (q50 : Reidx q38.stage) (q51 : ∀ (i : ShelfModel.Sample), q25 (q27.run (q38.run (q50.run i))) (q28 (q38.run (q50.run i))) ≤ q2 (q17.run (q24.run (q27.run (q38.run (q50.run i)))))) =>
          have q54 := (fun (q52 : ShelfModel.Sample) => q0 _ (q18 (q24.run (q27.run (q38.run (q50.run q52))))) _ _ (q39 (q50.run q52)) (q51 q52) :); have q55 := (Transfer.finish _ _ (@Transfer.tr_const q50.stage False) q54 :);
          (Transfer.doneBase q50.stage _ q55 :) :); (Transfer.dischargeProof _ _ _ r' _ q49 q56 :) :); (Transfer.dischargeProof _ _ _ r _ q37 q57 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q20 q24) q58 :) :); (Transfer.discharge _ _
          (Arr A (fixed ℕ)) _ _ q23 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q62 :) :); (Transfer.dischargeProof _ _ _ l _ q16 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q69 :)
        exact Transfer.doneClose _ _ q71); rename_i qc0; clear A s y price_toll p x n k mn mk b locality w v qc0 this b' f i l a ha r r'; intro n k i l A x a r r'); omega

  have e : f 0 = s.toll F y p := by
    unfold f; congr 1
    exact ipred_ext (by (suffices q0 : ∀ {x32 : Type}, ∀ (x33 : x32 → Prop), ∀ (x34 : x32 → ℕ), ∀ (x35 : x32), @Iff ((fun (a : x32) => And (x33 a) ((fun (a : x32) => @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
                           (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) (x34 a)) a)) x35) (x33 x35) from (by
                            set_option backward.isDefEq.respectTransparency false in
                            let q4 := GermKit.U.standard Type
                            let q6 := fixed Prop
                            let q22 := Mask.cap p (wall x 0)
                            have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _
                              (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q50 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Prop) (q11 : NSA.Rep q9.stage p q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                              Type) q4 _ A _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q12
                              (@Transfer.tr_std q9.stage Type ℕ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q48 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run
                              (q15.run i)) → ℕ) (q17 : NSA.Rep q15.stage x q16) => have q42 := (fun (q18 : NSA.Obj.El A) (q19 : Reidx q15.stage) (q20 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run (q19.run i))))
                              (q21 : NSA.Rep q19.stage q18 q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q9.run (q15.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
                              (Rep.reidx q3 q9) q15) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q23 (@Transfer.tr_std q19.stage ℕ 0) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                              ρ.1.2 → ℕ) (Arr A (fixed ℕ)) _ x _ (fun i => q16 (q19.run i)) q24 (Rep.reidx q17 q19) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@wall._proof_1 A x 0) _ q25 :); have q27 := (Transfer.Prog.models_push _
                              (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q10 (q15.run (q19.run i))) q23 (Rep.reidx (Rep.reidx q11 q15) q19) :); have q28 := (@Transfer.Prog.models_push q19.stage
                              ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                              Type) q4 Transfer.Prog.empty A) p) (wall x 0) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q15.run (q19.run i)))⟩, q10 (q15.run (q19.run i))⟩) (fun i a => 0 ≤ q16 (q19.run i) a) q27 q26 :);
                              have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@cap._proof_1 A p (wall x 0)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q23
                              (@Transfer.tr_std q19.stage Type Prop) :); have q31 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A q6) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                              (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) q6) q22 (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q15.run (q19.run i)))⟩, Prop⟩) (fun i a => q10 (q15.run
                              (q19.run i)) a ∧ 0 ≤ q16 (q19.run i) a) q30 q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q18 _ q20 q31 q21 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
                              (@ieval._proof_1 A q6 q22 q18) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Prop) q6 _ (ieval q22 q18) _ (fun i => q10 (q15.run (q19.run i)) (q20 i) ∧ 0 ≤ q16 (q19.run i) (q20 i))
                              (@Transfer.Prog.models_empty q19.stage) q33 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A q6) _ p _ (fun i => q10
                              (q15.run (q19.run i))) q30 (Rep.reidx (Rep.reidx q11 q15) q19) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q18 _ q20 q36 q21 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
                              (@ieval._proof_1 A q6 p q18) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Prop) q6 _ (ieval p q18) _ (fun i => q10 (q15.run (q19.run i)) (q20 i)) (@Transfer.Prog.models_empty q19.stage) q38 :);
                              have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q39 :); (Transfer.tr_iff (q18 ∈ q22) (q18 ∈ p) _ _ q35 q40 :) :); have q43 := (@Transfer.tr_all q15.stage A (fun i => q2 (q9.run (q15.run i)))
                              (fun x => x ∈ q22 ↔ x ∈ p) (fun i x => q10 (q15.run i) x ∧ 0 ≤ q16 i x ↔ q10 (q15.run i) x) (Rep.reidx (Rep.reidx q3 q9) q15) q42 :); have q46 := (fun (q44 : ShelfModel.Sample) => @q0 (q2 (q9.run
                              (q15.run q44))) (q10 (q15.run q44)) (q16 q44) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q43 q46) :) :); (Transfer.discharge _ _ (Arr A (fixed ℕ)) _ _ q14 q48 :) :); (Transfer.discharge _ _
                              (IPred A) _ _ q8 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :)
                            exact Transfer.doneClose _ _ q53); clear A s y price_toll p x b locality w v b' f z; intro A p x); simp)
  rw [←e, ←slide_sum (l := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_toll s J) (legal_auto F J)) (plot_proof fun i => ‹Scale.Small G I›)) (legal_auto y J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∧ ρ.2 a) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) p) J) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 ≤ ρ.2 a) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 → ℕ) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) J) ‹Plot x_1›) (legal_auto x J)))))) f (n+k) k z]
  (suffices q0 : ∀ (i : NSA.Obj.El (HFin (n + k))), f (hval i + 1 - k) - f (hval i + 1) ≤ -moment F (s.atSet (wall x (hval i + 1))) - (moment F (s.atSet (inv (wall x (hval i + 1)))) - tr F) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q3 := HFin (n + k)
      have q12 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))))
      let q13 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A
      have q17 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
      have q27 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
      let q28 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (n + k)
      have q48 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_toll G kx C V A I s q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Arr A I)) y q1 :); have q11 := (fun
        (q9 : NSA.Obj.El q1.obj) => @cap._proof_1 A p (wall x (hval (q2 q9) + 1 - k)) :); have q14 := (@legal_auto _ _ _ q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) q13 p) q1 :); have q16 := (fun
        (q15 : NSA.Obj.El q1.obj) => @wall._proof_1 A x (hval (q2 q15) + 1 - k) :); have q20 := (fun (q18 : NSA.Obj.El q1.obj) => @instSubHy._proof_1 ℕ instSubNat (hval (q2 q18) + 1) k :); have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q24 := (fun (q22 : NSA.Obj.El q1.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q2 q22)) 1 :); have q26 := (fun (q25 : NSA.Obj.El q1.obj) => @hval._proof_1 (n + k) (q2 q25) :);
        have q29 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ q27 q28 q1) q4 :); have q30 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q2 i)) q21 (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q29) :);
        have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q1 :); have q32 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q30 q31) :); have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) k q1 :); have q34 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q21 q32) q33 :); have q35 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (@legal_auto _ _ _ q17 q13 q1)
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q34) :); have q36 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Arr A (fixed ℕ))) x q1 :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 → ℕ) q35 q36 :);
        have q38 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Prop) _ _ (fun i => wall x (hval (q2 i) + 1 - k)) q14 (@Transfer.Prog.plot_read _ _ _ _ _ _ q16 q37) :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q7 q8) (fun i =>
        Mask.cap p (wall x (hval (q2 i) + 1 - k))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q11 q38) :); have q41 := (fun (q40 : NSA.Obj.El q1.obj) => @cap._proof_1 A p (wall x (hval (q2 q40) + 1)) :); have q43 := (fun
        (q42 : NSA.Obj.El q1.obj) => @wall._proof_1 A x (hval (q2 q42) + 1) :); have q44 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 (@Transfer.Prog.plot_push q1 _ _ _ _ _ (@Transfer.Prog.plot_push q1 _ _ _ _ _
        (@legal_auto _ _ _ q17 q13 q1) q32) q36) :); have q45 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Prop) _ _ (fun i => wall x (hval (q2 i) + 1)) q14 q44 :); have q46 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q7 q8) (fun i =>
        Mask.cap p (wall x (hval (q2 i) + 1))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q45) :); (Plot.app (Plot.app (@Scale.legal_sub G q1) q39) q46 :)
      let q49 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q50 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q49 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f (hval i + 1 - k) - f (hval i + 1)) q48
      have q51 := @Scale.small_hFinite _ _ this
      let q52 := HFinset.univ q3
      let q53 := HMeasure.count q52
      have q54 := @testable_sub _ (HFinset.pred q52) (@Scale.Small.testable _ _ this)
      have q55 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q54
      have q56 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ this)
      have q57 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q53) (fun i => f (hval i + 1 - k) - f (hval i + 1)) q50
      have q80 := fun (q58 : Probe) (q59 : NSA.Obj.El q58.obj → NSA.Obj.El q3) (q60 : Plot q59) => have q61 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q58 :); have q62 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F q58 :);
        have q63 := (Plot.app (Plot.app (@legal_moment G kx C q58) q61) q62 :); have q65 := (fun (q64 : NSA.Obj.El q58.obj) => @wall._proof_1 A x (hval (q59 q64) + 1) :); have q68 := (fun (q66 : NSA.Obj.El q58.obj) =>
        @instAddHy._proof_1 ℕ instAddNat (hval (q59 q66)) 1 :); have q69 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q58 :); have q71 := (fun (q70 : NSA.Obj.El q58.obj) => @hval._proof_1 (n + k)
        (q59 q70) :); have q72 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ q27 q28 q58) q60 :); have q73 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q59 i)) q69
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q71 q72) :); have q74 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q58 :); have q75 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q68 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q73 q74) :);
        have q76 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (@legal_auto _ _ _ q17 q13 q58) q75 :); have q77 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Arr A (fixed ℕ))) x q58 :); have q78 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.2 → ℕ) q76 q77 :); have q79 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_atSet G kx C A V s q58) (fun i => wall x (hval (q59 i) + 1)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q65 q78) :); (Plot.app q63 q79 :)
      have q81 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q49 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => moment F (s.atSet (wall x (hval i + 1)))) q80
      have q82 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q53) (fun i => moment F (s.atSet (wall x (hval i + 1)))) q81
      have q110 := fun (q83 : Probe) (q84 : NSA.Obj.El q83.obj → NSA.Obj.El q3) (q85 : Plot q84) => have q86 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q83 :); have q87 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F q83 :);
        have q88 := (Plot.app (Plot.app (@legal_moment G kx C q83) q86) q87 :); have q90 := (fun (q89 : NSA.Obj.El q83.obj) => @inv._proof_1 A (wall x (hval (q84 q89) + 1)) :); have q92 := (fun (q91 : NSA.Obj.El q83.obj) =>
        @wall._proof_1 A x (hval (q84 q91) + 1) :); have q95 := (fun (q93 : NSA.Obj.El q83.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q84 q93)) 1 :); have q96 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
        (Option Unit))) Transfer.Prog.empty q83 :); have q98 := (fun (q97 : NSA.Obj.El q83.obj) => @hval._proof_1 (n + k) (q84 q97) :); have q99 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ q27 q28 q83) q85 :);
        have q100 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q84 i)) q96 (@Transfer.Prog.plot_read _ _ _ _ _ _ q98 q99) :); have q101 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q83 :);
        have q102 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q95 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q100 q101) :); have q103 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (@legal_auto _ _ _ q17 q13 q83) q102 :);
        have q104 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Arr A (fixed ℕ))) x q83 :); have q105 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 → ℕ) q103 q104 :); have q106 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _
        (fun i => wall x (hval (q84 i) + 1)) (@legal_auto _ _ _ q17 q13 q83) (@Transfer.Prog.plot_read _ _ _ _ _ _ q92 q105) :); have q107 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_atSet G kx C A V s q83) (fun i => inv (wall x (hval
        (q84 i) + 1))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q90 q106) :); have q108 := (Plot.app (@Scale.legal_sub G q83) (Plot.app q88 q107) :); have q109 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (tr F) q83 :); (Plot.app q108 q109 :)
      have q111 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q49 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => moment F (s.atSet (inv (wall x
        (hval i + 1)))) - tr F) q110
      have q112 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q53) (fun i => moment F (s.atSet (inv (wall x (hval i + 1)))) - tr F) q111
      have q113 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q55 q56 _ (@instSupportCount q3 q52)
      have q114 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q57 (Sums.sub _ (Sums.neg _ q82) q112) True.intro q0)); intro i
  generalize hval i+1 = t
  let q := p ∩ₚ wall x (t-k)
  have r := s.toll_split F y q (wall x t)
  have e1 : q ∩ₚ wall x t = p ∩ₚ wall x t :=
    ipred_ext (by (suffices qqq0 : ∀ {A : Type} (p : A → Prop) (t : ℕ) {k : ℕ} (x : A → ℕ) (x_1 : A), (fun a => (fun a => p a ∧ (fun a => t - k ≤ x a) a) a ∧ (fun a => t ≤ x a) a) x_1 ↔ (fun a => p a ∧ (fun a => t ≤ x a) a) x_1 from (by
                      set_option backward.isDefEq.respectTransparency false in
                      let qq24 := wall x t
                      let qq25 := Mask.cap q qq24
                      let qq47 := Mask.cap p qq24
                      have qq70 := fun (qq1 : ShelfModel.Stage) => have qq68 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : NSA.Rep qq1 A qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ qq2
                        (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq4 (@Transfer.tr_std qq1 Type Prop) :);
                        have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq67 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) → Prop) (qq9 : NSA.Rep qq7.stage p qq8) =>
                        have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx qq3 qq7) :);
                        have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) qq14 (@Transfer.tr_std qq7.stage Type ℕ) :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        ρ.1.2 → ρ.2) _ _ qq15 :); have qq65 := (fun (qq10 : ShelfModel.Sample → ℕ) (qq11 : NSA.Rep qq7.stage t qq10) => have qq63 := (fun (qq12 : ShelfModel.Sample → ℕ) (qq13 : NSA.Rep qq7.stage k qq12) => have qq61 := (fun
                        (qq17 : Reidx qq7.stage) (qq18 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq17.run i)) → ℕ) (qq19 : NSA.Rep qq17.stage x qq18) => have qq55 := (fun (qq20 : NSA.Obj.El A) (qq21 : Reidx qq17.stage)
                        (qq22 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq17.run (qq21.run i)))) (qq23 : NSA.Rep qq21.stage qq20 qq22) => have qq26 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq7) qq17) qq21 :);
                        have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => qq2 (qq7.run (qq17.run (qq21.run i)))) (@Transfer.Prog.models_empty qq21.stage) qq26 :);
                        have qq28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => qq10 (qq17.run (qq21.run i))) (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx (Rep.reidx qq11 qq17) qq21) :);
                        have qq29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => qq12 (qq17.run (qq21.run i))) qq28 (Rep.reidx (Rep.reidx qq13 qq17) qq21) :); have qq30 := (Transfer.Prog.rep_read _ _ _ _ _
                        (@instSubHy._proof_1 ℕ instSubNat t k) _ qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t - k) _ (fun i => qq10 (qq17.run (qq21.run i)) - qq12 (qq17.run (qq21.run i))) qq27 qq30 :);
                        have qq32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) (Arr A (fixed ℕ)) _ x _ (fun i => qq18 (qq21.run i)) qq31 (Rep.reidx qq19 qq21) :); have qq33 := (Transfer.Prog.rep_read _ _ _ _ _ (@wall._proof_1 A x
                        (t - k)) _ qq32 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => qq8 (qq17.run (qq21.run i))) qq27 (Rep.reidx (Rep.reidx qq9 qq17) qq21) :);
                        have qq35 := (@Transfer.Prog.models_push qq21.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A)
                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) p) (wall x (t - k)) (fun i => ⟨⟨PUnit.unit, qq2 (qq7.run (qq17.run (qq21.run i)))⟩, qq8 (qq17.run (qq21.run i))⟩)
                        (fun i a => qq10 (qq17.run (qq21.run i)) - qq12 (qq17.run (qq21.run i)) ≤ qq18 (qq21.run i) a) qq34 qq33 :); have qq36 := (Transfer.Prog.rep_read _ _ _ _ _ (@cap._proof_1 A p (wall x (t - k))) _ qq35 :);
                        have qq37 := (@Transfer.Prog.models_push qq21.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) q (fun i =>
                        ⟨PUnit.unit, qq2 (qq7.run (qq17.run (qq21.run i)))⟩) (fun i a => qq8 (qq17.run (qq21.run i)) a ∧ qq10 (qq17.run (qq21.run i)) - qq12 (qq17.run (qq21.run i)) ≤ qq18 (qq21.run i) a) qq27 qq36 :);
                        have qq38 := (Transfer.Prog.rep_read _ _ _ _ _ (@wall._proof_1 A x t) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ qq27 (Rep.reidx (Rep.reidx qq11 qq17) qq21))
                        (Rep.reidx qq19 qq21)) :); have qq39 := (@Transfer.Prog.models_push qq21.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                        ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) q) qq24 (fun i => ⟨⟨PUnit.unit, qq2 (qq7.run (qq17.run (qq21.run i)))⟩, fun a => qq8 (qq17.run
                        (qq21.run i)) a ∧ qq10 (qq17.run (qq21.run i)) - qq12 (qq17.run (qq21.run i)) ≤ qq18 (qq21.run i) a⟩) (fun i a => qq10 (qq17.run (qq21.run i)) ≤ qq18 (qq21.run i) a) qq37 qq38 :);
                        have qq40 := (Transfer.Prog.rep_read _ _ _ _ _ (@cap._proof_1 A q qq24) _ qq39 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq27
                        (@Transfer.tr_std qq21.stage Type Prop) :); have qq42 := (@Transfer.Prog.models_push qq21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop)) (Transfer.Prog.push
                        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (fixed Prop)) qq25 (fun i => ⟨⟨PUnit.unit, qq2
                        (qq7.run (qq17.run (qq21.run i)))⟩, Prop⟩) (fun i a => (qq8 (qq17.run (qq21.run i)) a ∧ qq10 (qq17.run (qq21.run i)) - qq12 (qq17.run (qq21.run i)) ≤ qq18 (qq21.run i) a) ∧ qq10 (qq17.run (qq21.run i)) ≤ qq18
                        (qq21.run i) a) qq41 qq40 :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ qq20 _ qq22 qq42 qq23 :); have qq44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A
                        (fixed Prop) qq25 qq20) _ qq43 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval qq25 qq20) _ (fun i => (qq8 (qq17.run (qq21.run i)) (qq22 i) ∧ qq10 (qq17.run (qq21.run i)) - qq12
                        (qq17.run (qq21.run i)) ≤ qq18 (qq21.run i) (qq22 i)) ∧ qq10 (qq17.run (qq21.run i)) ≤ qq18 (qq21.run i) (qq22 i)) (@Transfer.Prog.models_empty qq21.stage) qq44 :); have qq46 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                        ρ.2) _ _ qq45 :); have qq48 := (Transfer.Prog.rep_read _ _ _ _ _ (@cap._proof_1 A p qq24) _ (@Transfer.Prog.models_push _ _ _ _ _ qq24 _ _ qq34 qq38) :); have qq49 := (@Transfer.Prog.models_push qq21.stage
                        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                        (GermKit.U.standard Type) Transfer.Prog.empty A) (fixed Prop)) qq47 (fun i => ⟨⟨PUnit.unit, qq2 (qq7.run (qq17.run (qq21.run i)))⟩, Prop⟩) (fun i a => qq8 (qq17.run (qq21.run i)) a ∧ qq10 (qq17.run
                        (qq21.run i)) ≤ qq18 (qq21.run i) a) qq41 qq48 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ qq20 _ qq22 qq49 qq23 :); have qq51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A
                        (fixed Prop) qq47 qq20) _ qq50 :); have qq52 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval qq47 qq20) _ (fun i => qq8 (qq17.run (qq21.run i)) (qq22 i) ∧ qq10 (qq17.run (qq21.run i)) ≤ qq18
                        (qq21.run i) (qq22 i)) (@Transfer.Prog.models_empty qq21.stage) qq51 :); have qq53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq52 :); (Transfer.tr_iff (qq20 ∈ qq25) (qq20 ∈ qq47) _ _ qq46 qq53 :) :);
                        have qq56 := (@Transfer.tr_all qq17.stage A (fun i => qq2 (qq7.run (qq17.run i))) (fun x => x ∈ qq25 ↔ x ∈ qq47) (fun i x => (qq8 (qq17.run i) x ∧ qq10 (qq17.run i) - qq12 (qq17.run i) ≤ qq18 i x) ∧ qq10
                        (qq17.run i) ≤ qq18 i x ↔ qq8 (qq17.run i) x ∧ qq10 (qq17.run i) ≤ qq18 i x) (Rep.reidx (Rep.reidx qq3 qq7) qq17) qq55 :); have qq59 := (fun (qq57 : ShelfModel.Sample) => @qqq0 (qq2 (qq7.run (qq17.run qq57))) (qq8
                        (qq17.run qq57)) (qq10 (qq17.run qq57)) (qq12 (qq17.run qq57)) (qq18 qq57) :); (Transfer.doneBase qq17.stage _ (Transfer.finish _ _ qq56 qq59) :) :); (Transfer.discharge _ _ (Arr A (fixed ℕ)) _ _ qq16 qq61 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq7.stage Type ℕ) qq63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq7.stage Type ℕ) qq65 :) :); (Transfer.discharge _ _
                        (IPred A) _ _ qq6 qq67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq68 :)
                      exact Transfer.doneClose _ _ qq70); rename_i qqc0; clear A s y price_toll p x k mk b locality w v qqc0 this b' f z e i t q r; intro A p t k x); intro a; dsimp; grind)
  have e2 : s.toll F y (q ∩ₚ ¬ₚwall x t) = 0 := by
    apply s.toll_constant F y h
    unfold q; simp only [mem_cap,mem_inv,mem_wall]
    rintro a ⟨⟨ha,la⟩,ra⟩ b ⟨⟨hb,lb⟩,rb⟩
    exact locality a ha b hb (by (suffices qqq0 : ∀ (t : ℕ) {A : Type} (x : A → ℕ) (a : A), ¬t ≤ x a → ∀ {k : ℕ} (b : A), t - k ≤ x b → x a ≤ x b + k from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let qq6 := GermKit.U.standard Type
                                     have qq76 := fun (qq1 : ShelfModel.Stage) => have qq74 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 t qq2) => have qq72 := (fun (qq4 : ShelfModel.Sample → Type) (qq5 : NSA.Rep qq1 A qq4) =>
                                       have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ A _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (fixed ℕ) _ (fun i =>
                                       ℕ) qq7 (@Transfer.tr_std qq1 Type ℕ) :); have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq8 :); have qq70 := (fun (qq10 : Reidx qq1) (qq11 : (i : ShelfModel.Sample) → qq4
                                       (qq10.run i) → ℕ) (qq12 : NSA.Rep qq10.stage x qq11) => have qq68 := (fun (qq13 : Reidx qq10.stage) (qq14 : (i : ShelfModel.Sample) → qq4 (qq10.run (qq13.run i))) (qq15 : NSA.Rep qq13.stage a qq14) =>
                                       have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => qq2 (qq10.run (qq13.run i))) (@Transfer.Prog.models_empty qq13.stage) (Rep.reidx (Rep.reidx qq3 qq10) qq13) :);
                                       have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ A _ (fun i => qq4 (qq10.run (qq13.run i))) (@Transfer.Prog.models_empty qq13.stage) (Rep.reidx (Rep.reidx qq5 qq10) qq13) :);
                                       have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (fixed ℕ) _ (fun i => ℕ) qq17 (@Transfer.tr_std qq13.stage Type ℕ) :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                       (Arr A (fixed ℕ)) _ x _ (fun i => qq11 (qq13.run i)) qq18 (Rep.reidx qq12 qq13) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ qq14 qq19 qq15 :);
                                       have qq21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) x a) _ qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x a) _ (fun i => qq11 (qq13.run i)
                                       (qq14 i)) qq16 qq21 :); have qq23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq22 :); have qq66 := (fun (qq24 : Reidx qq13.stage) (qq25 : ∀ (i : ShelfModel.Sample), ¬qq2 (qq10.run
                                       (qq13.run (qq24.run i))) ≤ qq11 (qq13.run (qq24.run i)) (qq14 (qq24.run i))) => have qq28 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq10) qq13) qq24 :); have qq32 := (Rep.reidx (Rep.reidx
                                       (Rep.reidx qq3 qq10) qq13) qq24 :); have qq64 := (fun (qq26 : ShelfModel.Sample → ℕ) (qq27 : NSA.Rep qq24.stage k qq26) => have qq63 := (fun (qq29 : Reidx qq24.stage)
                                       (qq30 : (i : ShelfModel.Sample) → qq4 (qq10.run (qq13.run (qq24.run (qq29.run i))))) (qq31 : NSA.Rep qq29.stage b qq30) => have qq33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _
                                       (fun i => qq2 (qq10.run (qq13.run (qq24.run (qq29.run i))))) (@Transfer.Prog.models_empty qq29.stage) (Rep.reidx qq32 qq29) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _
                                       (fun i => qq26 (qq29.run i)) qq33 (Rep.reidx qq27 qq29) :); have qq35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat t k) _ qq34 :); have qq36 := (Transfer.Prog.models_push _
                                       (fun ρ => ℕ) (fixed ℕ) _ (t - k) _ (fun i => qq2 (qq10.run (qq13.run (qq24.run (qq29.run i)))) - qq26 (qq29.run i)) (@Transfer.Prog.models_empty qq29.stage) qq35 :);
                                       have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ A _ (fun i => qq4 (qq10.run (qq13.run (qq24.run (qq29.run i))))) (@Transfer.Prog.models_empty qq29.stage) (Rep.reidx qq28 qq29) :);
                                       have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (fixed ℕ) _ (fun i => ℕ) qq37 (@Transfer.tr_std qq29.stage Type ℕ) :); have qq39 := (Rep.reidx (Rep.reidx
                                       (Rep.reidx qq12 qq13) qq24) qq29 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) _ x _ (fun i => qq11 (qq13.run (qq24.run (qq29.run i)))) qq38 qq39 :);
                                       have qq41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ b _ qq30 qq40 qq31 :); have qq42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) x b) _ qq41 :);
                                       have qq43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x b) _ (fun i => qq11 (qq13.run (qq24.run (qq29.run i))) (qq30 i)) qq36 qq42 :); have qq44 := (Transfer.Prog.tr_readProp _
                                       (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq43 :); have qq62 := (fun (qq45 : Reidx qq29.stage) (qq46 : ∀ (i : ShelfModel.Sample), qq2 (qq10.run (qq13.run (qq24.run (qq29.run (qq45.run i))))) - qq26 (qq29.run
                                       (qq45.run i)) ≤ qq11 (qq13.run (qq24.run (qq29.run (qq45.run i)))) (qq30 (qq45.run i))) => have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ A _ (fun i => qq4 (qq10.run (qq13.run
                                       (qq24.run (qq29.run (qq45.run i)))))) (@Transfer.Prog.models_empty qq45.stage) (@Rep.reidx _ qq6 _ A _ (Rep.reidx qq28 qq29) qq45) :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _
                                       (fixed ℕ) _ (fun i => ℕ) qq47 (@Transfer.tr_std qq45.stage Type ℕ) :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) _ x _ (fun i => qq11 (qq13.run (qq24.run
                                       (qq29.run (qq45.run i))))) qq48 (Rep.reidx qq39 qq45) :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ (fun i => qq14 (qq24.run (qq29.run (qq45.run i)))) qq49
                                       (@Rep.reidx _ A _ a _ (@Rep.reidx _ A _ a _ (@Rep.reidx _ A _ a qq14 qq15 qq24) qq29) qq45) :); have qq51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) x a) _ qq50 :);
                                       have qq52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x a) _ (fun i => qq11 (qq13.run (qq24.run (qq29.run (qq45.run i)))) (qq14 (qq24.run (qq29.run (qq45.run i)))))
                                       (@Transfer.Prog.models_empty qq45.stage) qq51 :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x b) _ (fun i => qq11 (qq13.run (qq24.run (qq29.run (qq45.run i)))) (qq30
                                       (qq45.run i))) (@Transfer.Prog.models_empty qq45.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) x b) _ (@Transfer.Prog.models_push _ _ _ A _ b _ _ qq49
                                       (@Rep.reidx _ A _ b qq30 qq31 qq45))) :); have qq54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => qq26 (qq29.run (qq45.run i))) qq53 (Rep.reidx (Rep.reidx qq27 qq29) qq45) :);
                                       have qq55 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (ieval x b) k) _ qq54 :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x b + k) _ (fun i =>
                                       qq11 (qq13.run (qq24.run (qq29.run (qq45.run i)))) (qq30 (qq45.run i)) + qq26 (qq29.run (qq45.run i))) qq52 qq55 :); have qq57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq56 :);
                                       have qq60 := (fun (qq58 : ShelfModel.Sample) => qqq0 _ _ _ (qq25 (qq29.run (qq45.run qq58))) _ (qq46 qq58) :); (Transfer.doneBase qq45.stage _ (Transfer.finish _ _ qq57 qq60) :) :);
                                       (Transfer.dischargeProof _ _ _ lb _ qq44 qq62 :) :); (Transfer.discharge _ _ _ _ _ qq28 qq63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq24.stage Type ℕ) qq64 :) :);
                                       (Transfer.dischargeProof _ _ _ ra _ (Transfer.tr_not _ _ qq23) qq66 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx qq5 qq10) qq68 :) :); (Transfer.discharge _ _ (Arr A (fixed ℕ)) _ _ qq9 qq70 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq74 :)
                                     exact Transfer.doneClose _ _ qq76); rename_i qqc1 qqc0; clear A s y price_toll p x k mk qqc1 locality w v qqc0 this b' f z e i t q r e1 a ra ha la b rb hb lb; intro t A x a ra k b lb); omega) (by 
                                                                    (suffices qqq0 : ∀ (t : ℕ) {A : Type} (x : A → ℕ) (b : A), ¬t ≤ x b → ∀ {k : ℕ} (a : A), t - k ≤ x a → x b ≤ x a + k from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        let qq6 := GermKit.U.standard Type
                                                                        have qq76 := fun (qq1 : ShelfModel.Stage) => have qq74 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 t qq2) => have qq72 := (fun
                                                                          (qq4 : ShelfModel.Sample → Type) (qq5 : NSA.Rep qq1 A qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ A _ qq4
                                                                          (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (fixed ℕ) _ (fun i => ℕ) qq7
                                                                          (@Transfer.tr_std qq1 Type ℕ) :); have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq8 :); have qq70 := (fun (qq10 : Reidx qq1)
                                                                          (qq11 : (i : ShelfModel.Sample) → qq4 (qq10.run i) → ℕ) (qq12 : NSA.Rep qq10.stage x qq11) => have qq68 := (fun (qq13 : Reidx qq10.stage)
                                                                          (qq14 : (i : ShelfModel.Sample) → qq4 (qq10.run (qq13.run i))) (qq15 : NSA.Rep qq13.stage b qq14) => have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                          (fixed ℕ) _ t _ (fun i => qq2 (qq10.run (qq13.run i))) (@Transfer.Prog.models_empty qq13.stage) (Rep.reidx (Rep.reidx qq3 qq10) qq13) :);
                                                                          have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ A _ (fun i => qq4 (qq10.run (qq13.run i))) (@Transfer.Prog.models_empty qq13.stage) (Rep.reidx
                                                                          (Rep.reidx qq5 qq10) qq13) :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (fixed ℕ) _ (fun i => ℕ) qq17 (@Transfer.tr_std qq13.stage Type ℕ) :);
                                                                          have qq19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) _ x _ (fun i => qq11 (qq13.run i)) qq18 (Rep.reidx qq12 qq13) :);
                                                                          have qq20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ b _ qq14 qq19 qq15 :); have qq21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A
                                                                          (fixed ℕ) x b) _ qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x b) _ (fun i => qq11 (qq13.run i) (qq14 i)) qq16 qq21 :);
                                                                          have qq23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq22 :); have qq66 := (fun (qq24 : Reidx qq13.stage) (qq25 : ∀ (i : ShelfModel.Sample), ¬qq2
                                                                          (qq10.run (qq13.run (qq24.run i))) ≤ qq11 (qq13.run (qq24.run i)) (qq14 (qq24.run i))) => have qq28 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq10) qq13) qq24 :);
                                                                          have qq32 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq10) qq13) qq24 :); have qq64 := (fun (qq26 : ShelfModel.Sample → ℕ) (qq27 : NSA.Rep qq24.stage k qq26) =>
                                                                          have qq63 := (fun (qq29 : Reidx qq24.stage) (qq30 : (i : ShelfModel.Sample) → qq4 (qq10.run (qq13.run (qq24.run (qq29.run i))))) (qq31 : NSA.Rep qq29.stage a qq30) =>
                                                                          have qq33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => qq2 (qq10.run (qq13.run (qq24.run (qq29.run i)))))
                                                                          (@Transfer.Prog.models_empty qq29.stage) (Rep.reidx qq32 qq29) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => qq26
                                                                          (qq29.run i)) qq33 (Rep.reidx qq27 qq29) :); have qq35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat t k) _ qq34 :);
                                                                          have qq36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t - k) _ (fun i => qq2 (qq10.run (qq13.run (qq24.run (qq29.run i)))) - qq26 (qq29.run i))
                                                                          (@Transfer.Prog.models_empty qq29.stage) qq35 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ A _ (fun i => qq4 (qq10.run (qq13.run (qq24.run
                                                                          (qq29.run i))))) (@Transfer.Prog.models_empty qq29.stage) (Rep.reidx qq28 qq29) :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (fixed ℕ) _
                                                                          (fun i => ℕ) qq37 (@Transfer.tr_std qq29.stage Type ℕ) :); have qq39 := (Rep.reidx (Rep.reidx (Rep.reidx qq12 qq13) qq24) qq29 :);
                                                                          have qq40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) _ x _ (fun i => qq11 (qq13.run (qq24.run (qq29.run i)))) qq38 qq39 :);
                                                                          have qq41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ qq30 qq40 qq31 :); have qq42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A
                                                                          (fixed ℕ) x a) _ qq41 :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x a) _ (fun i => qq11 (qq13.run (qq24.run (qq29.run i)))
                                                                          (qq30 i)) qq36 qq42 :); have qq44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq43 :); have qq62 := (fun (qq45 : Reidx qq29.stage)
                                                                          (qq46 : ∀ (i : ShelfModel.Sample), qq2 (qq10.run (qq13.run (qq24.run (qq29.run (qq45.run i))))) - qq26 (qq29.run (qq45.run i)) ≤ qq11 (qq13.run (qq24.run (qq29.run
                                                                          (qq45.run i)))) (qq30 (qq45.run i))) => have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ A _ (fun i => qq4 (qq10.run (qq13.run (qq24.run (qq29.run
                                                                          (qq45.run i)))))) (@Transfer.Prog.models_empty qq45.stage) (@Rep.reidx _ qq6 _ A _ (Rep.reidx qq28 qq29) qq45) :); have qq48 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Type) qq6 _ (fixed ℕ) _ (fun i => ℕ) qq47 (@Transfer.tr_std qq45.stage Type ℕ) :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A
                                                                          (fixed ℕ)) _ x _ (fun i => qq11 (qq13.run (qq24.run (qq29.run (qq45.run i))))) qq48 (Rep.reidx qq39 qq45) :); have qq50 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          ρ.1.1.2) A _ b _ (fun i => qq14 (qq24.run (qq29.run (qq45.run i)))) qq49 (@Rep.reidx _ A _ b _ (@Rep.reidx _ A _ b _
                                                                          (@Rep.reidx _ A _ b qq14 qq15 qq24) qq29) qq45) :); have qq51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) x b) _ qq50 :);
                                                                          have qq52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x b) _ (fun i => qq11 (qq13.run (qq24.run (qq29.run (qq45.run i)))) (qq14 (qq24.run
                                                                          (qq29.run (qq45.run i))))) (@Transfer.Prog.models_empty qq45.stage) qq51 :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x a) _
                                                                          (fun i => qq11 (qq13.run (qq24.run (qq29.run (qq45.run i)))) (qq30 (qq45.run i))) (@Transfer.Prog.models_empty qq45.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                                                                          (@ieval._proof_1 A (fixed ℕ) x a) _ (@Transfer.Prog.models_push _ _ _ A _ a _ _ qq49 (@Rep.reidx _ A _ a qq30 qq31 qq45))) :);
                                                                          have qq54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => qq26 (qq29.run (qq45.run i))) qq53 (Rep.reidx (Rep.reidx qq27 qq29) qq45) :);
                                                                          have qq55 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (ieval x a) k) _ qq54 :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                          (fixed ℕ) _ (ieval x a + k) _ (fun i => qq11 (qq13.run (qq24.run (qq29.run (qq45.run i)))) (qq30 (qq45.run i)) + qq26 (qq29.run (qq45.run i))) qq52 qq55 :);
                                                                          have qq57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq56 :); have qq60 := (fun (qq58 : ShelfModel.Sample) => qqq0 _ _ _ (qq25 (qq29.run
                                                                          (qq45.run qq58))) _ (qq46 qq58) :); (Transfer.doneBase qq45.stage _ (Transfer.finish _ _ qq57 qq60) :) :); (Transfer.dischargeProof _ _ _ la _ qq44 qq62 :) :);
                                                                          (Transfer.discharge _ _ _ _ _ qq28 qq63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq24.stage Type ℕ) qq64 :) :); (Transfer.dischargeProof _ _ _ rb _
                                                                          (Transfer.tr_not _ _ qq23) qq66 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx qq5 qq10) qq68 :) :); (Transfer.discharge _ _ (Arr A (fixed ℕ)) _ _ qq9 qq70 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq74 :)
                                                                        exact Transfer.doneClose _ _ qq76); rename_i qqc1 qqc0; clear A s y price_toll p x k mk qqc1 locality w v qqc0 this b' f z e i t q r e1 a ra ha la b rb hb lb; intro t A x b rb k a la); omega)
  rw [e1,e2,crossing,mass,mass] at r
  unfold f; unfold q at r
  linarith only [r]

end Screen
end OAI.NumberTheory.EllipticRank.SAM
