-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Marks

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

variable {I J K : NSA.Obj.{0}} [Testable I] [Nonempty I] [Testable J] [Nonempty J]
variable [Testable K] [Nonempty K]

theorem variance_reindex {p : J ⟶ᵢ I} (h : Balanced p)
    (F : I → V.Flag) (l : Legal F) :
    variance (fun j => F (p j)) = variance F := by
  unfold variance; symm
  rw [← h.reindex (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto I J)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable))
                              (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (Plot.app (l J_1) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (l J_1) ‹Plot x_1›)))) _]
  congr; funext j; rw [← h.reindex (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (legal_auto (F (ieval p j)) J_1)) (Plot.app
    (l J_1) ‹Plot x›))) _]

theorem variance_equiv (e : HEquiv J I) (F : I → V.Flag) (l : Legal F) :
    variance (fun j => F (e j)) = variance F := by
  unfold variance; symm
  rw [← ravg_equiv (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto I J)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable))
                               (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (Plot.app (l J_1) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (l J_1) ‹Plot x_1›)))) e _]
  congr; funext j; rw [← ravg_equiv (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (legal_auto (F (HEquiv.eval e j)) J_1)) (Plot.app
    (l J_1) ‹Plot x›))) e _]

theorem edge_reseed {g : K ⟶ᵢ J} (h : Balanced g)
    (p : Net I J) (q : Net I K) (eq : ∀ k, q k = p (g k))
    (F : I → V.Flag) (l : Legal F) :
    edge q F = edge p F := by
  unfold edge; symm; rw [← h.reindex (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto I J_1)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i =>
                                                 instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_2 r x_1 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2)
    (legal_auto V J_2)) (Plot.app (l J_2) ‹Plot x_1›)) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Plot.app (legal_ieval_const p J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
    (legal_ieval_const r J_2) (plot_id J_2))))) ‹Plot x_1›)))))) _]
  simp_rw [eq]

theorem edge_equiv (e : HEquiv J I)
    (p : Net I K) (q : Net J K) (eq : ∀ k j, p k (e j) = e (q k j))
    (F : I → V.Flag) (l : Legal F) :
    edge q (fun j => F (e j)) = edge p F := by
  unfold edge; congr; funext k; symm; rw [← ravg_equiv (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (Plot.app (l J) ‹Plot x›)) (Plot.app
    (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))
    (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) (ieval p k)) J) ‹Plot x›))))) e _]; simp_rw [eq]

set_option maxHeartbeats 4000000 in
theorem variance_pair (F : (I ×ᵢ J) → V.Flag) (l : Legal F) :
    variance F ≤
      2 * ravg (fun i => variance fun j => F (ipair i j)) +
      2 * ravg (fun j => variance fun i => F (ipair i j)) := by
  let d i j k s := (F (ipair i j)).d (F (ipair k s)) ^ 2
  have ld : Legal d := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => plot_fun fun J_3 r_1 x_2 a => plot_fun fun J_4 r_2 x_3 a => Plot.app (Scale.legal_pow 2 J_4) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_4)
    (legal_auto V J_4)) (Plot.app (l J_4) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
    (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (plot_id J_4)))))))) (Plot.app
    (l J_4) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)
    (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_4) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (plot_id J_4)))) ‹Plot x_3›))))
  calc
    _ = ravg (fun i => ravg fun j => ravg fun k => ravg fun s => d i j k s) := by
      unfold variance; rw [ravg_pair (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (I ×ᵢ J) J_1)) (plot_proof fun i => testable_prod I J)) (plot_proof
                                                 fun i => instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElProdObj)) (plot_fun fun J_2 r x_1 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2)
        (legal_auto V J_2)) (Plot.app (l J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))) (Plot.app (l J_2) ‹Plot x_1›)))) _]; congr; funext; congr; funext; rw [ravg_pair
        (hf := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6; exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (legal_auto (F
        (ipair p4_5 p4_6)) J_1)) (Plot.app (l J_1) ‹Plot x›))) _]
    _ ≤ ravg (fun i => ravg fun j =>
        2 * ravg (fun k => d i j k j) + 2 * ravg (fun k => ravg fun s => d k j k s)) := by
      (suffices q0 : ∀ (i : NSA.Obj.El I), (ravg fun j => ravg fun k => ravg fun s => d i j k s) ≤ ravg fun j => (2 * ravg fun k => d i j k j) + 2 * ravg fun k => ravg fun s => d k j k s from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2 qi3 qi4
          let q4 : (Space.{1}) := internalSpace Dyn
          let q52 := Space.witness q4
          have q55 := @instHFiniteOfTestable _ qi3
          have q58 := @instHFiniteOfTestable _ qi1
          have q60 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
            (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi3)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi3 :); have q11 := (plot_proof (fun
            (q10 : NSA.Obj.El q1.obj) => qi4) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi4) q11 :); have q57 := (fun (q13 : Probe) (q14 : NSA.Obj.El
            (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El J) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q13 :); have q19 := (plot_proof (fun
            (q18 : NSA.Obj.El q13.obj) => qi1) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q13) q17) (fun (q18 : NSA.Obj.El q13.obj) => qi1) q19 :); have q22 := (fun (q21 : NSA.Obj.El q13.obj) =>
            @instHFiniteOfTestable _ qi1 :); have q23 := (@Plot.app _ _ _ _ _ _ _ _ q20 q22 (plot_proof q22) :); have q25 := (plot_proof (fun (q24 : NSA.Obj.El q13.obj) => qi2) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q23 (fun
            (q24 : NSA.Obj.El q13.obj) => qi2) q25 :); have q54 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q13.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El I) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (GermKit.U.standard Type)) J q27 :); have q33 := (plot_proof (fun (q32 : NSA.Obj.El q27.obj) => qi3) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q27) q31) (fun (q32 : NSA.Obj.El q27.obj) =>
            qi3) q33 :); have q36 := (fun (q35 : NSA.Obj.El q27.obj) => @instHFiniteOfTestable _ qi3 :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ q34 q36 (plot_proof q36) :); have q39 := (plot_proof (fun (q38 : NSA.Obj.El q27.obj) => qi4) :);
            have q40 := (@Plot.app _ _ _ _ _ _ _ _ q37 (fun (q38 : NSA.Obj.El q27.obj) => qi4) q39 :); have q51 := (fun (q41 : Probe) (q42 : NSA.Obj.El (Arr q41.obj q27.obj)) (q43 : NSA.Obj.El q41.obj → NSA.Obj.El J) (q44 : Plot q43) =>
            have q45 := (Plot.app (@legal_ieval_const q41.obj q27.obj q42 q41) (plot_id q41) :); have q46 := (Plot.app (@legal_ieval_const q27.obj q13.obj q28 q41) q45 :); have q47 := (Plot.app
            (@legal_ieval_const q13.obj q1.obj q14 q41) q46 :); have q48 := (Plot.app (ld q41) (Plot.app (Plot.asLegal q3 q41) q47) :); have q49 := (Plot.app q48 (Plot.app (Plot.asLegal q16 q41) q46) :); have q50 := (Plot.app q49 (Plot.app
            (Plot.asLegal q30 q41) q45) :); (Plot.app q50 q44 :) :); have q53 := (@plot_fun q27 (fun i => NSA.Obj.El J) (fun i x => Scale.R G) q4 q52 (fun i => instLawElInternalSpaceDyn J) (fun i x =>
            Scale.instLawRWitnessInternalSpaceDyn G) (fun i s => d (q2 (ieval q14 (ieval q28 i))) (q15 (ieval q28 i)) (q29 i) s) q51 :); (Plot.app q40 q53 :) :); have q56 := (@plot_fun q13 (fun i => NSA.Obj.El I) (fun i x =>
            Scale.R G) q4 q52 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i k => ravg fun s => d (q2 (ieval q14 i)) (q15 i) k s) q54 :); (Plot.app q26 q56 :) :); have q59 := (@plot_fun q1
            (fun i => NSA.Obj.El J) (fun i x => Scale.R G) q4 q52 (fun i => instLawElInternalSpaceDyn J) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => ravg fun k => ravg fun s => d (q2 i) j k s) q57 :);
            (Plot.app q12 q59 :)
          have q61 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q52 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => ravg fun k => ravg fun s => d i j k s) q60
          let q62 := HDist.measure (HDist.unif I)
          have q63 := @HMeasure.slim_of_testable _ q62 qi1
          have q64 := @instModMassMeasure I G (HDist.unif I)
          have q65 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q62) (fun i => ravg fun j => ravg fun k => ravg fun s => d i j k s) q61
          have q83 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q136 := fun (q66 : Probe) (q67 : NSA.Obj.El q66.obj → NSA.Obj.El I) (q68 : Plot q67) => have q69 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q66 :); have q71 := (plot_proof (fun
            (q70 : NSA.Obj.El q66.obj) => qi3) :); have q72 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q66) q69) (fun (q70 : NSA.Obj.El q66.obj) => qi3) q71 :); have q74 := (plot_proof (fun (q73 : NSA.Obj.El q66.obj) =>
            q55) :); have q75 := (@Plot.app _ _ _ _ _ _ _ _ q72 (fun (q73 : NSA.Obj.El q66.obj) => q55) q74 :); have q77 := (plot_proof (fun (q76 : NSA.Obj.El q66.obj) => qi4) :); have q78 := (@Plot.app _ _ _ _ _ _ _ _ q75 (fun
            (q76 : NSA.Obj.El q66.obj) => qi4) q77 :); have q134 := (fun (q79 : Probe) (q80 : NSA.Obj.El (Arr q79.obj q66.obj)) (q81 : NSA.Obj.El q79.obj → NSA.Obj.El J) (q82 : Plot q81) => have q84 := (Plot.app (@Scale.legal_mul G q79)
            (@legal_auto _ _ _ (Scale.instAllLegalR G) 2 q79) :); have q85 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q79 :); have q87 := (plot_proof (fun (q86 : NSA.Obj.El q79.obj) => qi1) :);
            have q88 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q79) q85) (fun (q86 : NSA.Obj.El q79.obj) => qi1) q87 :); have q90 := (plot_proof (fun (q89 : NSA.Obj.El q79.obj) => q58) :);
            have q91 := (@Plot.app _ _ _ _ _ _ _ _ q88 (fun (q89 : NSA.Obj.El q79.obj) => q58) q90 :); have q93 := (plot_proof (fun (q92 : NSA.Obj.El q79.obj) => qi2) :); have q94 := (@Plot.app _ _ _ _ _ _ _ _ q91 (fun
            (q92 : NSA.Obj.El q79.obj) => qi2) q93 :); have q104 := (fun (q95 : Probe) (q96 : NSA.Obj.El (Arr q95.obj q79.obj)) (q97 : NSA.Obj.El q95.obj → NSA.Obj.El I) (q98 : Plot q97) => have q99 := (Plot.app
            (@legal_ieval_const q95.obj q79.obj q96 q95) (plot_id q95) :); have q100 := (Plot.app (@legal_ieval_const q79.obj q66.obj q80 q95) q99 :); have q101 := (Plot.app (ld q95) (Plot.app (Plot.asLegal q68 q95) q100) :);
            have q102 := (Plot.app q101 (Plot.app (Plot.asLegal q82 q95) q99) :); (Plot.app (Plot.app q102 q98) (Plot.app (Plot.asLegal q82 q95) q99) :) :); have q105 := (@plot_fun q79 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q52
            (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i k => d (q67 (ieval q80 i)) (q81 i) k (q81 i)) q104 :); have q106 := (Plot.app (@Scale.legal_add G q79) (Plot.app q84
            (Plot.app q94 q105)) :); have q132 := (fun (q107 : Probe) (q108 : NSA.Obj.El (Arr q107.obj q79.obj)) (q109 : NSA.Obj.El q107.obj → NSA.Obj.El I) (q110 : Plot q109) => have q111 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (GermKit.U.standard Type)) J q107 :); have q113 := (plot_proof (fun (q112 : NSA.Obj.El q107.obj) => qi3) :); have q114 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q107) q111) (fun (q112 : NSA.Obj.El q107.obj) =>
            qi3) q113 :); have q116 := (plot_proof (fun (q115 : NSA.Obj.El q107.obj) => q55) :); have q117 := (@Plot.app _ _ _ _ _ _ _ _ q114 (fun (q115 : NSA.Obj.El q107.obj) => q55) q116 :); have q119 := (plot_proof (fun
            (q118 : NSA.Obj.El q107.obj) => qi4) :); have q120 := (@Plot.app _ _ _ _ _ _ _ _ q117 (fun (q118 : NSA.Obj.El q107.obj) => qi4) q119 :); have q130 := (fun (q121 : Probe) (q122 : NSA.Obj.El (Arr q121.obj q107.obj))
            (q123 : NSA.Obj.El q121.obj → NSA.Obj.El J) (q124 : Plot q123) => have q125 := (Plot.app (@legal_ieval_const q121.obj q107.obj q122 q121) (plot_id q121) :); have q126 := (Plot.app (ld q121) (Plot.app
            (Plot.asLegal q110 q121) q125) :); have q127 := (Plot.app (@legal_ieval_const q107.obj q79.obj q108 q121) q125 :); have q128 := (Plot.app q126 (Plot.app (Plot.asLegal q82 q121) q127) :); have q129 := (Plot.app q128 (Plot.app
            (Plot.asLegal q110 q121) q125) :); (Plot.app q129 q124 :) :); have q131 := (@plot_fun q107 (fun i => NSA.Obj.El J) (fun i x => Scale.R G) q4 q52 (fun i => instLawElInternalSpaceDyn J) (fun i x =>
            Scale.instLawRWitnessInternalSpaceDyn G) (fun i s => d (q109 i) (q81 (ieval q108 i)) (q109 i) s) q130 :); (Plot.app q120 q131 :) :); have q133 := (@plot_fun q79 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q52 (fun i =>
            instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i k => ravg fun s => d k (q81 i) k s) q132 :); (Plot.app q106 (Plot.app q84 (Plot.app q94 q133)) :) :); have q135 := (@plot_fun q66 (fun i =>
            NSA.Obj.El J) (fun i x => Scale.R G) q4 q52 (fun i => instLawElInternalSpaceDyn J) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => (2 * ravg fun k => d (q67 i) j k j) + 2 * ravg fun k => ravg fun s =>
            d k j k s) q134 :); (Plot.app q78 q135 :)
          have q137 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q52 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => (2 * ravg fun k => d i j k j) + 2 * ravg fun k => ravg
            fun s => d k j k s) q136
          have q138 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q62) (fun i => ravg fun j => (2 * ravg fun k => d i j k j) + 2 * ravg fun k => ravg fun s => d k j k s) q137
          have q139 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q63 q64 _ (@instSupportSupp I q62)
          have q140 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q65 q138 True.intro q0)); intro; 
                        (suffices q0 : (by rename_i qi1 qi2 qi3 qi4 qi5; exact (∀ (i : NSA.Obj.El J), (ravg fun k => ravg fun s => d qi5 i k s) ≤ (2 * ravg fun k => d qi5 i k i) + 2 * ravg fun k => ravg fun s => d k i k s) : Prop) from (by
                            rename_i qi1 qi2 qi3 qi4 qi5
                            set_option backward.isDefEq.respectTransparency false in
                            let q4 := internalSpace Dyn
                            let q37 := Space.witness q4
                            have q40 := @instHFiniteOfTestable _ qi3
                            have q42 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El J) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _
                              (Plot.app (@legal_ravg G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :);
                              have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :);
                              have q39 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                              (GermKit.U.standard Type)) J q13 :); have q19 := (plot_proof (fun (q18 : NSA.Obj.El q13.obj) => qi3) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q13) q17) (fun
                              (q18 : NSA.Obj.El q13.obj) => qi3) q19 :); have q22 := (fun (q21 : NSA.Obj.El q13.obj) => @instHFiniteOfTestable _ qi3 :); have q23 := (@Plot.app _ _ _ _ _ _ _ _ q20 q22 (plot_proof q22) :);
                              have q25 := (plot_proof (fun (q24 : NSA.Obj.El q13.obj) => qi4) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q23 (fun (q24 : NSA.Obj.El q13.obj) => qi4) q25 :); have q36 := (fun (q27 : Probe) (q28 : NSA.Obj.El
                              (Arr q27.obj q13.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El J) (q30 : Plot q29) => have q31 := (Plot.app (ld q27) (@legal_auto _ _ _ (NSA.instAllLegalEl I) qi5 q27) :); have q32 := (Plot.app
                              (@legal_ieval_const q27.obj q13.obj q28 q27) (plot_id q27) :); have q33 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q27) q32 :); have q34 := (Plot.app q31 (Plot.app (Plot.asLegal q3 q27) q33) :);
                              have q35 := (Plot.app q34 (Plot.app (Plot.asLegal q16 q27) q32) :); (Plot.app q35 q30 :) :); have q38 := (@plot_fun q13 (fun i => NSA.Obj.El J) (fun i x => Scale.R G) q4 q37 (fun i =>
                              instLawElInternalSpaceDyn J) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i s => d qi5 (q2 (ieval q14 i)) (q15 i) s) q36 :); (Plot.app q26 q38 :) :); have q41 := (@plot_fun q1 (fun i =>
                              NSA.Obj.El I) (fun i x => Scale.R G) q4 q37 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i k => ravg fun s => d qi5 (q2 i) k s) q39 :); (Plot.app q12 q41 :)
                            have q43 := @instHFiniteOfTestable _ qi1
                            have q44 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) q4 q37 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun k => ravg fun s => d qi5 i k s) q42
                            let q45 := HDist.measure (HDist.unif J)
                            have q46 := @HMeasure.slim_of_testable _ q45 qi3
                            have q47 := @instModMassMeasure J G (HDist.unif J)
                            have q48 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q45) (fun i => ravg fun k => ravg fun s => d qi5 i k s) q44
                            have q52 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q102 := fun (q49 : Probe) (q50 : NSA.Obj.El q49.obj → NSA.Obj.El J) (q51 : Plot q50) => have q53 := (Plot.app (@Scale.legal_mul G q49) (@legal_auto _ _ _ (Scale.instAllLegalR G) 2 q49) :);
                              have q54 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q49 :); have q56 := (plot_proof (fun (q55 : NSA.Obj.El q49.obj) => qi1) :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                              (@legal_ravg G q49) q54) (fun (q55 : NSA.Obj.El q49.obj) => qi1) q56 :); have q59 := (plot_proof (fun (q58 : NSA.Obj.El q49.obj) => q43) :); have q60 := (@Plot.app _ _ _ _ _ _ _ _ q57 (fun
                              (q58 : NSA.Obj.El q49.obj) => q43) q59 :); have q62 := (plot_proof (fun (q61 : NSA.Obj.El q49.obj) => qi2) :); have q63 := (@Plot.app _ _ _ _ _ _ _ _ q60 (fun (q61 : NSA.Obj.El q49.obj) => qi2) q62 :);
                              have q72 := (fun (q64 : Probe) (q65 : NSA.Obj.El (Arr q64.obj q49.obj)) (q66 : NSA.Obj.El q64.obj → NSA.Obj.El I) (q67 : Plot q66) => have q68 := (Plot.app (ld q64) (@legal_auto _ _ _
                              (NSA.instAllLegalEl I) qi5 q64) :); have q69 := (Plot.app (@legal_ieval_const q64.obj q49.obj q65 q64) (plot_id q64) :); have q70 := (Plot.app q68 (Plot.app (Plot.asLegal q51 q64) q69) :); (Plot.app
                              (Plot.app q70 q67) (Plot.app (Plot.asLegal q51 q64) q69) :) :); have q73 := (@plot_fun q49 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q37 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                              Scale.instLawRWitnessInternalSpaceDyn G) (fun i k => d qi5 (q50 i) k (q50 i)) q72 :); have q74 := (Plot.app (@Scale.legal_add G q49) (Plot.app q53 (Plot.app q63 q73)) :); have q100 := (fun (q75 : Probe)
                              (q76 : NSA.Obj.El (Arr q75.obj q49.obj)) (q77 : NSA.Obj.El q75.obj → NSA.Obj.El I) (q78 : Plot q77) => have q79 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q75 :);
                              have q81 := (plot_proof (fun (q80 : NSA.Obj.El q75.obj) => qi3) :); have q82 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q75) q79) (fun (q80 : NSA.Obj.El q75.obj) => qi3) q81 :);
                              have q84 := (plot_proof (fun (q83 : NSA.Obj.El q75.obj) => q40) :); have q85 := (@Plot.app _ _ _ _ _ _ _ _ q82 (fun (q83 : NSA.Obj.El q75.obj) => q40) q84 :); have q87 := (plot_proof (fun
                              (q86 : NSA.Obj.El q75.obj) => qi4) :); have q88 := (@Plot.app _ _ _ _ _ _ _ _ q85 (fun (q86 : NSA.Obj.El q75.obj) => qi4) q87 :); have q98 := (fun (q89 : Probe) (q90 : NSA.Obj.El (Arr q89.obj q75.obj))
                              (q91 : NSA.Obj.El q89.obj → NSA.Obj.El J) (q92 : Plot q91) => have q93 := (Plot.app (@legal_ieval_const q89.obj q75.obj q90 q89) (plot_id q89) :); have q94 := (Plot.app (ld q89) (Plot.app
                              (Plot.asLegal q78 q89) q93) :); have q95 := (Plot.app (@legal_ieval_const q75.obj q49.obj q76 q89) q93 :); have q96 := (Plot.app q94 (Plot.app (Plot.asLegal q51 q89) q95) :); have q97 := (Plot.app q96 (Plot.app
                              (Plot.asLegal q78 q89) q93) :); (Plot.app q97 q92 :) :); have q99 := (@plot_fun q75 (fun i => NSA.Obj.El J) (fun i x => Scale.R G) q4 q37 (fun i => instLawElInternalSpaceDyn J) (fun i x =>
                              Scale.instLawRWitnessInternalSpaceDyn G) (fun i s => d (q77 i) (q50 (ieval q76 i)) (q77 i) s) q98 :); (Plot.app q88 q99 :) :); have q101 := (@plot_fun q49 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q37
                              (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i k => ravg fun s => d k (q50 i) k s) q100 :); (Plot.app q74 (Plot.app q53 (Plot.app q63 q101)) :)
                            have q103 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) q4 q37 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => (2 * ravg fun k => d qi5 i k i) + 2 * ravg fun k =>
                              ravg fun s => d k i k s) q102
                            have q104 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q45) (fun i => (2 * ravg fun k => d qi5 i k i) + 2 * ravg fun k => ravg fun s => d k i k s) q103
                            have q105 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q46 q47 _ (@instSupportSupp J q45)
                            have q106 := @Scale.instIsStrictOrderedRingR G
                            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q48 q104 True.intro q0)); intro; 
                                          (suffices q0 : (by rename_i qi1 qi2 qi3 qi4 qi5 qi6; exact (∀ (i : NSA.Obj.El I), (ravg fun s => d qi5 qi6 i s) ≤ 2 * d qi5 qi6 i qi6 + 2 * ravg fun s => d i qi6 i s) : Prop) from (by
                                              rename_i qi1 qi2 qi3 qi4 qi5 qi6
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q4 := internalSpace Dyn
                                              let q22 := Space.witness q4
                                              have q24 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q1 :);
                                                have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi3)) :); have q9 := (fun
                                                (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi3 :); have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi4) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _
                                                (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi4) q11 :); have q21 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q1.obj))
                                                (q15 : NSA.Obj.El q13.obj → NSA.Obj.El J) (q16 : Plot q15) => have q17 := (Plot.app (ld q13) (@legal_auto _ _ _ (NSA.instAllLegalEl I) qi5 q13) :); have q18 := (Plot.app q17 (@legal_auto _ _ _
                                                (NSA.instAllLegalEl J) qi6 q13) :); have q19 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q20 := (Plot.app q18 (Plot.app (Plot.asLegal q3 q13) q19) :);
                                                (Plot.app q20 q16 :) :); have q23 := (@plot_fun q1 (fun i => NSA.Obj.El J) (fun i x => Scale.R G) q4 q22 (fun i => instLawElInternalSpaceDyn J) (fun i x =>
                                                Scale.instLawRWitnessInternalSpaceDyn G) (fun i s => d qi5 qi6 (q2 i) s) q21 :); (Plot.app q12 q23 :)
                                              have q25 := @instHFiniteOfTestable _ qi3
                                              have q26 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q22 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun s => d qi5 qi6 i s) q24
                                              have q27 := @instHFiniteOfTestable _ qi1
                                              let q28 := HDist.measure (HDist.unif I)
                                              have q29 := @HMeasure.slim_of_testable _ q28 qi1
                                              have q30 := @instModMassMeasure I G (HDist.unif I)
                                              have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => ravg fun s => d qi5 qi6 i s) q26
                                              have q38 := fun (q32 : Probe) (q33 : NSA.Obj.El q32.obj → NSA.Obj.El I) (q34 : Plot q33) => have q35 := (Plot.app (ld q32) (@legal_auto _ _ _ (NSA.instAllLegalEl I) qi5 q32) :);
                                                have q36 := (Plot.app q35 (@legal_auto _ _ _ (NSA.instAllLegalEl J) qi6 q32) :); (Plot.app (Plot.app q36 q34) (@legal_auto _ _ _ (NSA.instAllLegalEl J) qi6 q32) :)
                                              have q39 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q22 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d qi5 qi6 i qi6) q38
                                              have q40 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => d qi5 qi6 i qi6) q39
                                              have q41 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              have q65 := fun (q42 : Probe) (q43 : NSA.Obj.El q42.obj → NSA.Obj.El I) (q44 : Plot q43) => have q45 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q42 :);
                                                have q47 := (plot_proof (fun (q46 : NSA.Obj.El q42.obj) => qi3) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q42) q45) (fun (q46 : NSA.Obj.El q42.obj) => qi3) q47 :);
                                                have q50 := (plot_proof (fun (q49 : NSA.Obj.El q42.obj) => q25) :); have q51 := (@Plot.app _ _ _ _ _ _ _ _ q48 (fun (q49 : NSA.Obj.El q42.obj) => q25) q50 :); have q53 := (plot_proof (fun
                                                (q52 : NSA.Obj.El q42.obj) => qi4) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ q51 (fun (q52 : NSA.Obj.El q42.obj) => qi4) q53 :); have q63 := (fun (q55 : Probe) (q56 : NSA.Obj.El
                                                (Arr q55.obj q42.obj)) (q57 : NSA.Obj.El q55.obj → NSA.Obj.El J) (q58 : Plot q57) => have q59 := (Plot.app (@legal_ieval_const q55.obj q42.obj q56 q55) (plot_id q55) :); have q60 := (Plot.app
                                                (ld q55) (Plot.app (Plot.asLegal q44 q55) q59) :); have q61 := (Plot.app q60 (@legal_auto _ _ _ (NSA.instAllLegalEl J) qi6 q55) :); have q62 := (Plot.app q61 (Plot.app
                                                (Plot.asLegal q44 q55) q59) :); (Plot.app q62 q58 :) :); have q64 := (@plot_fun q42 (fun i => NSA.Obj.El J) (fun i x => Scale.R G) q4 q22 (fun i => instLawElInternalSpaceDyn J) (fun i x =>
                                                Scale.instLawRWitnessInternalSpaceDyn G) (fun i s => d (q43 i) qi6 (q43 i) s) q63 :); (Plot.app q54 q64 :)
                                              have q66 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q22 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun s => d i qi6 i s) q65
                                              have q67 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => ravg fun s => d i qi6 i s) q66
                                              have q68 := Sums.add _ (Sums.mul_left _ 2 q40) (Sums.mul_left _ 2 q67)
                                              have q69 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q29 q30 _ (@instSupportSupp I q28)
                                              have q70 := @Scale.instIsStrictOrderedRingR G
                                              exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q31 q68 True.intro q0)); intro; 
                                                            (suffices q0 : (by rename_i qi1 qi2 qi3 qi4 qi5; exact (∀ (i : NSA.Obj.El J), d qi3 qi4 qi5 i ≤ 2 * d qi3 qi4 qi5 qi4 + 2 * d qi5 qi4 qi5 i) : Prop) from (by
                                                                rename_i qi1 qi2 qi3 qi4 qi5
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El J) (q3 : Plot q2) => have q4 := (Plot.app (ld q1) (@legal_auto _ _ _ (NSA.instAllLegalEl I) qi3 q1) :);
                                                                  have q5 := (Plot.app q4 (@legal_auto _ _ _ (NSA.instAllLegalEl J) qi4 q1) :); have q6 := (Plot.app q5 (@legal_auto _ _ _ (NSA.instAllLegalEl I) qi5 q1) :); (Plot.app q6 q3 :)
                                                                have q8 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn J) (fun x =>
                                                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d qi3 qi4 qi5 i) q7
                                                                have q9 := @instHFiniteOfTestable _ qi1
                                                                let q10 := HDist.measure (HDist.unif J)
                                                                have q11 := @HMeasure.slim_of_testable _ q10 qi1
                                                                have q12 := @instModMassMeasure J G (HDist.unif J)
                                                                have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q10) (fun i => d qi3 qi4 qi5 i) q8
                                                                have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                have q15 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q11) (2 * d qi3 qi4 qi5 qi4) rfl
                                                                have q22 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El J) (q18 : Plot q17) => have q19 := (Plot.app (ld q16) (@legal_auto _ _ _
                                                                  (NSA.instAllLegalEl I) qi5 q16) :); have q20 := (Plot.app q19 (@legal_auto _ _ _ (NSA.instAllLegalEl J) qi4 q16) :); have q21 := (Plot.app q20 (@legal_auto _ _ _
                                                                  (NSA.instAllLegalEl I) qi5 q16) :); (Plot.app q21 q18 :)
                                                                have q23 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn J) (fun x =>
                                                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d qi5 qi4 qi5 i) q22
                                                                have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q10) (fun i => d qi5 qi4 qi5 i) q23
                                                                have q25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q12 _ (@instSupportSupp J q10)
                                                                have q26 := @Scale.instIsStrictOrderedRingR G
                                                                exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q13 (Sums.add _ q15 (Sums.mul_left _ 2 q24)) True.intro q0)); intro
      exact d_sq_tri ..
    _ = _ := by
      rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Scale.legal_add J_2) (Plot.app (Plot.app (Scale.legal_mul J_2) (legal_auto 2 J_2)) (Plot.app (Plot.app (Plot.app
                                (Plot.app (Plot.app (legal_ravg J_2) (legal_auto I J_2)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun
                                fun J_3 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (ld J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Plot.app
                                (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3)))) ‹Plot x_2›) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))))) (Plot.app
        (Plot.app (Scale.legal_mul J_2) (legal_auto 2 J_2)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto I J_2)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof
        fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_3 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_3) (legal_auto J J_3)) (plot_proof fun i => ‹Testable J›)) (plot_proof fun i => instHFiniteOfTestable))
        (plot_proof fun i => ‹Nonempty (NSA.Obj.El J)›)) (plot_fun fun J_4 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (ld J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_1 J_4) (plot_id J_4)))) (Plot.app
        (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_1 J_4)
        (plot_id J_4)))) ‹Plot x_2›))))) _]
      unfold variance
      rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto J J_2)) (plot_proof fun i => ‹Testable J›)) (plot_proof
                                fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El J)›)) (plot_fun fun J_3 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (ld J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
        (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
        (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) ‹Plot x_2›)) (fun i : I => fun j => ravg fun s => d i j i s)]
      (suffices q0 : ∀ (i : NSA.Obj.El J), (ravg fun i_1 => (2 * ravg fun k => d i_1 i k i) + 2 * ravg fun k => ravg fun s => d k i k s) = (2 * ravg fun i_1 => ravg fun s => d i_1 i i_1 s) + 2 * ravg fun i_1 => ravg fun i' => Flag.d
         ((fun i_2 => F (ipair i_2 i)) i_1) ((fun i_2 => F (ipair i_2 i)) i') ^ 2 from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2 qi3 qi4
          let q4 : (Space.{1}) := internalSpace Dyn
          have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          let q39 := Space.witness q4
          have q69 := @instHFiniteOfTestable _ qi3
          have q72 := @instHFiniteOfTestable _ qi1
          have q74 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El J) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
            (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
            (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q71 := (fun (q13 : Probe) (q14 : NSA.Obj.El
            (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q18 := (Plot.app (@Scale.legal_mul G q13) (@legal_auto _ _ _ (Scale.instAllLegalR G) 2 q13) :); have q19 := (@legal_auto _ _ _
            (NSA.instAllLegalEl (GermKit.U.standard Type)) I q13 :); have q21 := (plot_proof (fun (q20 : NSA.Obj.El q13.obj) => qi1) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q13) q19) (fun
            (q20 : NSA.Obj.El q13.obj) => qi1) q21 :); have q24 := (fun (q23 : NSA.Obj.El q13.obj) => @instHFiniteOfTestable _ qi1 :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ q22 q24 (plot_proof q24) :); have q27 := (plot_proof (fun
            (q26 : NSA.Obj.El q13.obj) => qi2) :); have q28 := (@Plot.app _ _ _ _ _ _ _ _ q25 (fun (q26 : NSA.Obj.El q13.obj) => qi2) q27 :); have q38 := (fun (q29 : Probe) (q30 : NSA.Obj.El (Arr q29.obj q13.obj))
            (q31 : NSA.Obj.El q29.obj → NSA.Obj.El I) (q32 : Plot q31) => have q33 := (Plot.app (@legal_ieval_const q29.obj q13.obj q30 q29) (plot_id q29) :); have q34 := (Plot.app (ld q29) (Plot.app (Plot.asLegal q16 q29) q33) :);
            have q35 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q29) q33 :); have q36 := (Plot.app q34 (Plot.app (Plot.asLegal q3 q29) q35) :); (Plot.app (Plot.app q36 q32) (Plot.app (Plot.asLegal q3 q29) q35) :) :);
            have q40 := (@plot_fun q13 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q39 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i k => d (q15 i) (q2 (ieval q14 i)) k (q2
            (ieval q14 i))) q38 :); have q41 := (Plot.app (@Scale.legal_add G q13) (Plot.app q18 (Plot.app q28 q40)) :); have q68 := (fun (q42 : Probe) (q43 : NSA.Obj.El (Arr q42.obj q13.obj)) (q44 : NSA.Obj.El q42.obj → NSA.Obj.El I)
            (q45 : Plot q44) => have q46 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q42 :); have q48 := (plot_proof (fun (q47 : NSA.Obj.El q42.obj) => qi3) :); have q49 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
            (@legal_ravg.{0} G q42) q46) (fun (q47 : NSA.Obj.El q42.obj) => qi3) q48 :); have q51 := (fun (q50 : NSA.Obj.El q42.obj) => @instHFiniteOfTestable _ qi3 :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ q49 q51 (plot_proof q51) :);
            have q54 := (plot_proof (fun (q53 : NSA.Obj.El q42.obj) => qi4) :); have q55 := (@Plot.app _ _ _ _ _ _ _ _ q52 (fun (q53 : NSA.Obj.El q42.obj) => qi4) q54 :); have q66 := (fun (q56 : Probe) (q57 : NSA.Obj.El
            (Arr q56.obj q42.obj)) (q58 : NSA.Obj.El q56.obj → NSA.Obj.El J) (q59 : Plot q58) => have q60 := (Plot.app (@legal_ieval_const q56.obj q42.obj q57 q56) (plot_id q56) :); have q61 := (Plot.app (ld q56) (Plot.app
            (Plot.asLegal q45 q56) q60) :); have q62 := (Plot.app (@legal_ieval_const q42.obj q13.obj q43 q56) q60 :); have q63 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q56) q62 :); have q64 := (Plot.app q61 (Plot.app
            (Plot.asLegal q3 q56) q63) :); have q65 := (Plot.app q64 (Plot.app (Plot.asLegal q45 q56) q60) :); (Plot.app q65 q59 :) :); have q67 := (@plot_fun q42 (fun i => NSA.Obj.El J) (fun i x => Scale.R G) q4 q39 (fun i =>
            instLawElInternalSpaceDyn J) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i s => d (q44 i) (q2 (ieval q14 (ieval q43 i))) (q44 i) s) q66 :); (Plot.app q55 q67 :) :); have q70 := (@plot_fun q13 (fun i =>
            NSA.Obj.El I) (fun i x => Scale.R G) q4 q39 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i k => ravg fun s => d k (q2 (ieval q14 i)) k s) q68 :); (Plot.app q41 (Plot.app q18
            (Plot.app q28 q70)) :) :); have q73 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q39 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => (2 * ravg
            fun k => d i_1 (q2 i) k (q2 i)) + 2 * ravg fun k => ravg fun s => d k (q2 i) k s) q71 :); (Plot.app q12 q73 :)
          have q75 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) q4 q39 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => (2 * ravg fun k => d i_1 i k i) + 2 * ravg fun k => ravg
            fun s => d k i k s) q74
          let q76 := HDist.measure (HDist.unif J)
          have q77 := @HMeasure.slim_of_testable _ q76 qi3
          have q78 := @instModMassMeasure J G (HDist.unif J)
          have q79 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q76) (fun i => ravg fun i_1 => (2 * ravg fun k => d i_1 i k i) + 2 * ravg fun k => ravg fun s => d k i k s) q75
          have q120 := fun (q80 : Probe) (q81 : NSA.Obj.El q80.obj → NSA.Obj.El J) (q82 : Plot q81) => have q83 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q80 :); have q85 := (plot_proof (fun
            (q84 : NSA.Obj.El q80.obj) => qi1) :); have q86 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q80) q83) (fun (q84 : NSA.Obj.El q80.obj) => qi1) q85 :); have q88 := (plot_proof (fun (q87 : NSA.Obj.El q80.obj) =>
            q72) :); have q89 := (@Plot.app _ _ _ _ _ _ _ _ q86 (fun (q87 : NSA.Obj.El q80.obj) => q72) q88 :); have q91 := (plot_proof (fun (q90 : NSA.Obj.El q80.obj) => qi2) :); have q92 := (@Plot.app _ _ _ _ _ _ _ _ q89 (fun
            (q90 : NSA.Obj.El q80.obj) => qi2) q91 :); have q118 := (fun (q93 : Probe) (q94 : NSA.Obj.El (Arr q93.obj q80.obj)) (q95 : NSA.Obj.El q93.obj → NSA.Obj.El I) (q96 : Plot q95) => have q97 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (GermKit.U.standard Type)) J q93 :); have q99 := (plot_proof (fun (q98 : NSA.Obj.El q93.obj) => qi3) :); have q100 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q93) q97) (fun (q98 : NSA.Obj.El q93.obj) =>
            qi3) q99 :); have q102 := (plot_proof (fun (q101 : NSA.Obj.El q93.obj) => q69) :); have q103 := (@Plot.app _ _ _ _ _ _ _ _ q100 (fun (q101 : NSA.Obj.El q93.obj) => q69) q102 :); have q105 := (plot_proof (fun
            (q104 : NSA.Obj.El q93.obj) => qi4) :); have q106 := (@Plot.app _ _ _ _ _ _ _ _ q103 (fun (q104 : NSA.Obj.El q93.obj) => qi4) q105 :); have q116 := (fun (q107 : Probe) (q108 : NSA.Obj.El (Arr q107.obj q93.obj))
            (q109 : NSA.Obj.El q107.obj → NSA.Obj.El J) (q110 : Plot q109) => have q111 := (Plot.app (@legal_ieval_const q107.obj q93.obj q108 q107) (plot_id q107) :); have q112 := (Plot.app (ld q107) (Plot.app
            (Plot.asLegal q96 q107) q111) :); have q113 := (Plot.app (@legal_ieval_const q93.obj q80.obj q94 q107) q111 :); have q114 := (Plot.app q112 (Plot.app (Plot.asLegal q82 q107) q113) :); have q115 := (Plot.app q114 (Plot.app
            (Plot.asLegal q96 q107) q111) :); (Plot.app q115 q110 :) :); have q117 := (@plot_fun q93 (fun i => NSA.Obj.El J) (fun i x => Scale.R G) q4 q39 (fun i => instLawElInternalSpaceDyn J) (fun i x =>
            Scale.instLawRWitnessInternalSpaceDyn G) (fun i s => d (q95 i) (q81 (ieval q94 i)) (q95 i) s) q116 :); (Plot.app q106 q117 :) :); have q119 := (@plot_fun q80 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q39 (fun i =>
            instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun s => d i_1 (q81 i) i_1 s) q118 :); (Plot.app q92 q119 :)
          have q121 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) q4 q39 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun s => d i_1 i i_1 s) q120
          have q122 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q76) (fun i => ravg fun i_1 => ravg fun s => d i_1 i i_1 s) q121
          have q158 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
          have q176 := fun (q123 : Probe) (q124 : NSA.Obj.El q123.obj → NSA.Obj.El J) (q125 : Plot q124) => have q126 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q123 :); have q128 := (plot_proof (fun
            (q127 : NSA.Obj.El q123.obj) => qi1) :); have q129 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q123) q126) (fun (q127 : NSA.Obj.El q123.obj) => qi1) q128 :); have q131 := (plot_proof (fun
            (q130 : NSA.Obj.El q123.obj) => q72) :); have q132 := (@Plot.app _ _ _ _ _ _ _ _ q129 (fun (q130 : NSA.Obj.El q123.obj) => q72) q131 :); have q134 := (plot_proof (fun (q133 : NSA.Obj.El q123.obj) => qi2) :);
            have q135 := (@Plot.app _ _ _ _ _ _ _ _ q132 (fun (q133 : NSA.Obj.El q123.obj) => qi2) q134 :); have q174 := (fun (q136 : Probe) (q137 : NSA.Obj.El (Arr q136.obj q123.obj)) (q138 : NSA.Obj.El q136.obj → NSA.Obj.El I)
            (q139 : Plot q138) => have q140 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q136 :); have q142 := (plot_proof (fun (q141 : NSA.Obj.El q136.obj) => qi1) :); have q143 := (@Plot.app _ _ _ _ _ _ _ _
            (Plot.app (@legal_ravg.{0} G q136) q140) (fun (q141 : NSA.Obj.El q136.obj) => qi1) q142 :); have q145 := (plot_proof (fun (q144 : NSA.Obj.El q136.obj) => q72) :); have q146 := (@Plot.app _ _ _ _ _ _ _ _ q143 (fun
            (q144 : NSA.Obj.El q136.obj) => q72) q145 :); have q148 := (plot_proof (fun (q147 : NSA.Obj.El q136.obj) => qi2) :); have q149 := (@Plot.app _ _ _ _ _ _ _ _ q146 (fun (q147 : NSA.Obj.El q136.obj) => qi2) q148 :);
            have q172 := (fun (q150 : Probe) (q151 : NSA.Obj.El (Arr q150.obj q136.obj)) (q152 : NSA.Obj.El q150.obj → NSA.Obj.El I) (q153 : Plot q152) => have q154 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q150 :);
            have q157 := (fun (q155 : NSA.Obj.El q150.obj) => @ipair._proof_1 I J (q138 (ieval q151 q155)) (q124 (ieval q137 (ieval q151 q155))) :); have q159 := (@legal_auto _ _ _ q158 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
            Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) q150 :); have q160 := (Plot.app (@legal_ieval_const q150.obj q136.obj q151 q150)
            (plot_id q150) :); have q161 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q159 (Plot.app (Plot.asLegal q139 q150) q160) :); have q162 := (Plot.app (@legal_ieval_const q136.obj q123.obj q137 q150) q160 :);
            have q163 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q161 (Plot.app (Plot.asLegal q125 q150) q162) :); have q164 := (@Plot.app _ _ _ _ _ _ _ _ (l q150) (fun i => ipair (q138 (ieval q151 i)) (q124 (ieval q137
            (ieval q151 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q157 q163) :); have q165 := (Plot.app (Plot.app (@Flag.legal_d G kx C q150) q154) q164 :); have q168 := (fun (q166 : NSA.Obj.El q150.obj) => @ipair._proof_1 I J (q152 q166)
            (q124 (ieval q137 (ieval q151 q166))) :); have q169 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q168 (@Transfer.Prog.plot_push q150 _ _ _ _ _ (@Transfer.Prog.plot_push q150 _ _ _ _ q152 q159 q153) (Plot.app
            (Plot.asLegal q125 q150) q162)) :); have q170 := (@Plot.app _ _ _ _ _ _ _ _ (l q150) (fun i => ipair (q152 i) (q124 (ieval q137 (ieval q151 i)))) q169 :); (Plot.app (@Scale.legal_pow G 2 q150) (Plot.app q165 q170) :) :);
            have q173 := (@plot_fun q136 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q39 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (F (ipair (q138 i) (q124
            (ieval q137 i)))) (F (ipair i' (q124 (ieval q137 i)))) ^ 2 :) q172 :); (Plot.app q149 q173 :) :); have q175 := (@plot_fun q123 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q39 (fun i => instLawElInternalSpaceDyn I)
            (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun i' => Flag.d (F (ipair i_1 (q124 i))) (F (ipair i' (q124 i))) ^ 2 :) q174 :); (Plot.app q135 q175 :)
          have q177 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) q4 q39 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun i' => Flag.d (F (ipair i_1 i)) (F
            (ipair i' i)) ^ 2 :) q176
          have q178 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q76) (fun i => ravg fun i_1 => ravg fun i' => Flag.d (F (ipair i_1 i)) (F (ipair i' i)) ^ 2 :) q177
          have q179 := Sums.add _ (Sums.mul_left _ 2 q122) (Sums.mul_left _ 2 q178)
          have q180 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q77 q78 _ (@instSupportSupp J q76)
          have q181 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q79 q179 True.intro q0)); intro j
      rw [ravg_add (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Scale.legal_mul J_1) (legal_auto 2 J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto I J_1)) (plot_proof fun i =>
        ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (ld J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2)
        (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) (legal_auto j J_2)) ‹Plot x_1›) (legal_auto j J_2)))) (by exact fun I_1 => plot_fun fun J_1 r x a => legal_auto (2 * ravg fun k => ravg fun s => d k j k s) J_1),ravg_mul _
        (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto I J_1)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof
              fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (ld J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))
        (legal_auto j J_2)) ‹Plot x_1›) (legal_auto j J_2))),ravg_const]
      exact add_comm ..

theorem edge_nonneg (p : Net I J) (F : I → V.Flag) (l : Legal F) :
    0 ≤ edge p F := by
  unfold edge; (suffices q0 : ∀ (i : NSA.Obj.El J), 0 ≤ ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval p i) i_1)) ^ 2 from (by
                   set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 qi2 qi3 qi4
                   have q1 := @instHFiniteOfTestable _ qi3
                   have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif J)) qi3
                   have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                   have q25 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                   have q35 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El J) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q4 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                     (@legal_ravg.{0} G q4) q7) (fun (q8 : NSA.Obj.El q4.obj) => qi1) (plot_proof (fun (q8 : NSA.Obj.El q4.obj) => qi1)) :); have q11 := (fun (q10 : NSA.Obj.El q4.obj) => @instHFiniteOfTestable _ qi1 :);
                     have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 q11 (plot_proof q11) :); have q14 := (plot_proof (fun (q13 : NSA.Obj.El q4.obj) => qi2) :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun (q13 : NSA.Obj.El q4.obj) =>
                     qi2) q14 :); have q33 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q4.obj)) (q18 : NSA.Obj.El q16.obj → NSA.Obj.El I) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q16 :);
                     have q21 := (Plot.app (Plot.app (@Flag.legal_d G kx C q16) q20) (Plot.app (l q16) q19) :); have q24 := (fun (q22 : NSA.Obj.El q16.obj) => @HEquiv.eval._proof_1 I I (ieval p (q5 (ieval q17 q22))) (q18 q22) :);
                     have q26 := (@legal_auto _ _ _ q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                     (GermKit.U.standard Type) Transfer.Prog.empty I) I) q16 :); have q27 := (Plot.app (@legal_ieval_const q16.obj q4.obj q17 q16) (plot_id q16) :); have q28 := (Plot.app (@legal_ieval_const J (HPerm I) p q16) (Plot.app
                     (Plot.asLegal q6 q16) q27) :); have q29 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q26 q28 :); have q30 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q29 q19 :); have q31 := (@Plot.app _ _ _ _ _ _ _ _
                     (l q16) (fun i => HEquiv.eval (ieval p (q5 (ieval q17 i))) (q18 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q30) :); (Plot.app (@Scale.legal_pow G 2 q16) (Plot.app q21 q31) :) :); have q34 := (@plot_fun q4 (fun i =>
                     NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F i_1) (F
                     (HEquiv.eval (ieval p (q5 i)) i_1)) ^ 2 :) q33 :); (Plot.app q15 q34 :)
                   have q36 := @instHFiniteOfTestable _ qi1
                   have q37 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 =>
                     Flag.d (F i_1) (F (HEquiv.eval (ieval p i) i_1)) ^ 2 :) q35
                   have q38 := @instModMassMeasure J G (HDist.unif J)
                   have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval (HDist.measure (HDist.unif J))) (fun i => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval p i) i_1)) ^ 2 :) q37
                   have q40 := @instSupportSupp J (HDist.measure (HDist.unif J))
                   have q41 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q38 _ q40
                   have q42 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q39 True.intro q0)); intro; 
                                 (suffices q0 : (by rename_i qi1 qi2 _ _ qi3; exact (∀ (i : NSA.Obj.El I), 0 ≤ Flag.d (F i) (F (HEquiv.eval (ieval p qi3) i)) ^ 2) : Prop) from (by
                                     rename_i qi1 qi2 _ _ qi3
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q1 := @instHFiniteOfTestable _ qi1
                                     have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                                     have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                                     have q11 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                                     have q16 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q4 :); have q8 := (Plot.app (Plot.app
                                       (@Flag.legal_d G kx C q4) q7) (Plot.app (l q4) q6) :); have q10 := (fun (q9 : NSA.Obj.El q4.obj) => @HEquiv.eval._proof_1 I I (ieval p qi3) (q5 q9) :); have q12 := (@legal_auto _ _ _ q11
                                       (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) (ieval p qi3)) q4 :); have q13 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q12 q6 :);
                                       have q14 := (@Plot.app _ _ _ _ _ _ _ _ (l q4) (fun i => HEquiv.eval (ieval p qi3) (q5 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q13) :); (Plot.app (@Scale.legal_pow G 2 q4) (Plot.app q8 q14) :)
                                     have q17 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                       (fun i => Flag.d (F i) (F (HEquiv.eval (ieval p qi3) i)) ^ 2 :) q16
                                     have q18 := @instModMassMeasure I G (HDist.unif I)
                                     have q19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => Flag.d (F i) (F (HEquiv.eval (ieval p qi3) i)) ^ 2 :) q17
                                     have q20 := @instSupportSupp I (HDist.measure (HDist.unif I))
                                     have q21 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q18 _ q20
                                     have q22 := @Scale.instIsStrictOrderedRingR G
                                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q19 True.intro q0)); intro; exact sq_nonneg _

/-- Expansion defect. -/
def price (p : Net I J) (F : I → V.Flag) := variance F - 100 * edge p F

theorem legal_price : Legal (@price G kx C) := by unfold price; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                    fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => plot_fun fun J_8 r_7 x_8 a => Plot.app (Plot.app (Scale.legal_sub J_8) (Plot.app (Plot.app (Plot.app
                                                    (Plot.app (Plot.app (legal_variance J_8) (Plot.app (Plot.asLegal ‹Plot x› J_8) (Plot.app (legal_ieval_const r J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app
                                                    (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8)
                                                    (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app
                                                    (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8)
                                                    (plot_id J_8)))))))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i))))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 (ieval r_6
                                                    (ieval r_7 i)))))) ‹Plot x_8›)) (Plot.app (Plot.app (Scale.legal_mul J_8) (legal_auto 100 J_8)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (legal_edge J_8) (Plot.app (Plot.asLegal ‹Plot x› J_8) (Plot.app (legal_ieval_const r J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app
  (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_8) (Plot.app
  (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app
  (legal_ieval_const r_7 J_8) (plot_id J_8)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app
  (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i))))))) (plot_proof fun i =>
  x_5 (ieval r_5 (ieval r_6 (ieval r_7 i))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i)))))) (plot_proof fun i => x_6 (ieval r_6 (ieval r_7 i)))) (Plot.app (Plot.asLegal ‹Plot x_7› J_8) (Plot.app
  (legal_ieval_const r_7 J_8) (plot_id J_8)))) ‹Plot x_8›))

variable {d : G.R}
set_option maxHeartbeats 4000000 in
theorem d_sq_near {X Y A B : V.Flag}
    (x : X.d Y ^ 2 ≺ₐ[d] 1) (a : A.d B ^ 2 ≺ₐ[d] 1)
    (m : X.d A ^ 2 ≼ₐ[d] 1) :
    X.d A ^ 2 =ₐ[d] Y.d B ^ 2 := by
  have h : X.d A =ₐ[d] Y.d B ∧ Y.d B ≼ₐ[d] 1 := by
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @Scale.instIsStrictOrderedRingR G
     let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
     let q5 := Tropic.Step.one q4
     let q6 := Flag.d X A - Flag.d Y B
     let q8 := Flag.d A B ^ 2
     let q10 := Tropic.Step.two q4
     let q11 := Arena.Pt.d (Flag.finePt A) (Flag.finePt B)
     let q12 := Arena.Pt.d (Flag.finePt Y) (Flag.finePt B)
     let q13 := Arena.Pt.d (Flag.finePt X) (Flag.finePt Y)
     let q14 := Arena.Pt.d (Flag.finePt X) (Flag.finePt A)
     let q15 := Flag.d X Y + Flag.d Y A
     let q16 := Tropic.Op.sub q4 q14 q15
     let q17 := Arena.Pt.d (Flag.finePt Y) (Flag.finePt A)
     let q18 := Arena.Pt.d (Flag.finePt B) (Flag.finePt A)
     let q19 := Flag.d Y B + Flag.d B A
     let q20 := Tropic.Op.sub q4 q17 q19
     let q21 := Arena.Pt.d (Flag.finePt X) (Flag.finePt B)
     let q22 := Tropic.Op.sub q4 q12 (Flag.d Y X + Flag.d X B)
     let q23 := Flag.d X A + Flag.d A B
     let q24 := Tropic.Op.sub q4 q21 q23
     let q25 : (Tropic.Basis q4) := { base := 41, env := Tropic.fork q4 10 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q12) (Tropic.fork q4 3 (fun h => Flag.d X Y ^ 2)
                                        fun h => q13))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => q16) (Tropic.fork q4 6 (fun h => q17) fun h => q15)) (Tropic.fork q4 8 (fun h => q14) (Tropic.fork q4 9 (fun h => q18) fun h => q19))))
                                        (Tropic.fork q4 16 (Tropic.fork q4 13 (Tropic.fork q4 11 (fun h => q20) (Tropic.fork q4 12 (fun h => Arena.Pt.d (Flag.finePt Y) (Flag.finePt X)) fun h => q21)) (Tropic.fork q4 14 (fun h =>
       Flag.d Y X + Flag.d X B) (Tropic.fork q4 15 (fun h => q22) fun h => q11))) (Tropic.fork q4 19 (Tropic.fork q4 17 (fun h => q23) (Tropic.fork q4 18 (fun h => q24) fun h => Tropic.Op.sub q4 q13 (Arena.Pt.d (Flag.finePt Y)
       (Flag.finePt X)))) (Tropic.fork q4 20 (fun h => Tropic.Op.sub q4 q11 q18) (Tropic.fork q4 21 (fun h => q8) fun h => Flag.d X A ^ 2)))) }
     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 4 q13 41 rfl rfl) _ _ (Tropic.spot_intro q4 q25 6 q17 41 rfl rfl) _ _ (Tropic.spot_intro q4 q25 7 q15 41 rfl rfl) (@Eq.refl (Scale.R G) q15)
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 5 q16 41 rfl rfl) _ _ (Tropic.spot_intro q4 q25 7 q15 41 rfl rfl) _ _ (Tropic.spot_intro q4 q25 8 q14 41 rfl rfl) (Tropic.Op.subRow q4 q14 q15)
     have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ (Tropic.Lin.rzNeg _ _ _ q27)
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 0 q6 41 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 8 _ 41 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ q28
     have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q20 _ (@Tropic.spot_intro q4 q25 11 q20 41 rfl rfl) q19 _ (@Tropic.spot_intro q4 q25 10 q19 41 rfl rfl) q17 _
       (Tropic.spot_intro q4 q25 6 q17 41 rfl rfl) (@Tropic.Op.subRow q4 q17 q19))) _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 20 _ 41 rfl rfl) q18 _ (@Tropic.spot_intro q4 q25 9 q18 41 rfl rfl) q11 _
       (@Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) (@Tropic.Op.subRow q4 q11 q18))
     have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q12 _ (@Tropic.spot_intro q4 q25 2 q12 41 rfl rfl) q18 _ (@Tropic.spot_intro q4 q25 9 q18 41 rfl rfl) q19 _
       (@Tropic.spot_intro q4 q25 10 q19 41 rfl rfl) rfl)) _ q30
     have q32 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
     have q34 := Tropic.spot_intro q4 q25 3 (Flag.d X Y ^ 2 :) 41 rfl rfl
     have q36 := @Iff.mp _ (¬Tropic.Cmp q4 d q5 q8) (@Iff.refl _) a
     have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q25 1 q5 41 rfl rfl)
     have q42 := Tropic.Mag.ofUnit _ _ d _ q40
     have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 2 q12 41 rfl rfl) _ _ (Tropic.spot_intro q4 q25 9 q18 41 rfl rfl) _ _ (Tropic.spot_intro q4 q25 10 q19 41 rfl rfl) rfl
     have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzPlus q4 q25 _ (@Tropic.Lin.radd q4 q25 q20 _ (@Tropic.spot_intro q4 q25 11 q20 41 rfl rfl) q19 _ (Tropic.spot_intro q4 q25 10 q19 41 rfl rfl) q17 _
       (Tropic.spot_intro q4 q25 6 q17 41 rfl rfl) (@Tropic.Op.subRow q4 q17 q19)) _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 12 _ 41 rfl rfl) q21 _ (@Tropic.spot_intro q4 q25 13 q21 41 rfl rfl) _ _
       (@Tropic.spot_intro q4 q25 14 _ 41 rfl rfl) rfl))
     have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q25 _ q26 _ q27) _ q54
     have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 18 q24 41 rfl rfl) _ _ (Tropic.spot_intro q4 q25 17 q23 41 rfl rfl) _ _ (Tropic.spot_intro q4 q25 13 q21 41 rfl rfl) (Tropic.Op.subRow q4 q21 q23)
     have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 19 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q4 q25 12 _ 41 rfl rfl) q13 _ (Tropic.spot_intro q4 q25 4 q13 41 rfl rfl)
       (@Tropic.Op.subRow q4 q13 _))) _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 20 _ 41 rfl rfl) q18 _ (Tropic.spot_intro q4 q25 9 q18 41 rfl rfl) q11 _
       (@Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) (@Tropic.Op.subRow q4 q11 q18)))
     have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q25 _ (@Tropic.Lin.radd q4 q25 q22 _ (@Tropic.spot_intro q4 q25 15 q22 41 rfl rfl) _ _ (@Tropic.spot_intro q4 q25 14 _ 41 rfl rfl) q12 _
       (Tropic.spot_intro q4 q25 2 q12 41 rfl rfl) (@Tropic.Op.subRow q4 q12 _)) _ (@Tropic.Lin.radd q4 q25 q14 _ (Tropic.spot_intro q4 q25 8 q14 41 rfl rfl) q11 _ (@Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) q23 _
       (@Tropic.spot_intro q4 q25 17 q23 41 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q56 _ q57)
     have q59 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q58)
     have q66 := @Iff.mp _ (Tropic.Good q4 true true q20) (Tropic.Op.leSub q4 q17 q19) (@Flag.d_triangle G kx C V Y B A)
     have q67 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q25 11 q20 41 rfl rfl) q66
     have q68 := @Iff.mp _ (Tropic.Good q4 true true q22) (Tropic.Op.leSub q4 q12 (Flag.d Y X + Flag.d X B)) (@Flag.d_triangle G kx C V Y X B)
     have q69 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q25 15 q22 41 rfl rfl) q68
     have q70 := Tropic.Lin.plus q4 q25 true q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))) q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))) q69
     have q74 := @Iff.mp _ (Tropic.Good q4 true true q24) (Tropic.Op.leSub q4 q21 q23) (@Flag.d_triangle G kx C V X A B)
     have q75 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q25 18 q24 41 rfl rfl) q74
     have q77 := Tropic.spot_intro q4 q25 19 (Tropic.Op.sub q4 q13 (Arena.Pt.d (Flag.finePt Y) (Flag.finePt X))) 41 rfl rfl
     have q78 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q13 _) (@Flag.d_comm G kx C V X Y))
     have q79 := Tropic.spot_intro q4 q25 20 (Tropic.Op.sub q4 q11 q18) 41 rfl rfl
     have q80 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q11 q18) (@Flag.d_comm G kx C V A B))
     have q81 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q77 q78) (Tropic.Pack.spot (Nat.pow 41 20)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q79 q80)
     have q98 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ q79 q18 _ (Tropic.spot_intro q4 q25 9 q18 41 rfl rfl) q11 _ (Tropic.spot_intro q4 q25 16 q11 41 rfl rfl)
       (@Tropic.Op.subRow q4 q11 q18)))
     have q102 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ q77 _ _ (@Tropic.spot_intro q4 q25 12 _ 41 rfl rfl) q13 _ (Tropic.spot_intro q4 q25 4 q13 41 rfl rfl) (@Tropic.Op.subRow q4 q13 _))) _
       (@Tropic.Lin.radd q4 q25 _ _ q79 q18 _ (Tropic.spot_intro q4 q25 9 q18 41 rfl rfl) q11 _ (Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) (@Tropic.Op.subRow q4 q11 q18))
     have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q25 _ (@Tropic.Lin.radd q4 q25 q22 _ (Tropic.spot_intro q4 q25 15 q22 41 rfl rfl) _ _ (@Tropic.spot_intro q4 q25 14 _ 41 rfl rfl) q12 _
       (Tropic.spot_intro q4 q25 2 q12 41 rfl rfl) (@Tropic.Op.subRow q4 q12 _)) _ (@Tropic.Lin.radd q4 q25 q14 _ (Tropic.spot_intro q4 q25 8 q14 41 rfl rfl) q11 _ (Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) q23 _
       (Tropic.spot_intro q4 q25 17 q23 41 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q56 _ q102)
     have q104 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q103)
     have q111 := @Iff.mp _ (Tropic.Good q4 true true q16) (Tropic.Op.leSub q4 q14 q15) (@Flag.d_triangle G kx C V X Y A)
     have q112 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q25 5 q16 41 rfl rfl) q111
     have q117 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q25 15 q22 41 rfl rfl) q68
     have q118 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q25 18 q24 41 rfl rfl) q74
     have q119 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))) q117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))) q118
     have q120 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q11 q18) (@Flag.d_comm G kx C V A B))
     have q121 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 19)) (@Tropic.Lin.ofGood q4 q25 _ q20 _ _ _ q77 q78) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q79 q120)
     have q140 := @Arena.Pt.d_nonneg G (views C G) (fine V) (Flag.finePt B) (Flag.finePt A)
     have q147 := Tropic.Lin.ofGood _ _ false q6 true _ _ q79 (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q11 q18) (@Flag.d_comm G kx C V A B))
     have q158 := Tropic.checked q4 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1))
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 41 16)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 21))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) 2)))) 41 rfl rfl
     have q160 := fun (q2 : Tropic.Cmp q4 d q5 q6) => have q37 := (Tropic.Step.cmp_link _ _ _ _ q2 (Tropic.Step.cmp_z _ _ _ _ q36) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 1 q5 41 rfl rfl) _ _
       (Tropic.spot_intro q4 q25 0 q6 41 rfl rfl) q2 (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.rootMark q4 d) :); have q43 := (Tropic.Mag.times _ _ _ _ q41 2 :); have q48 := (fun (q33 : Tropic.Cmp q4 q10 q6 q13) => have q39 := (fun
       (q35 : (Tropic.Good q4 false false (Flag.d X Y ^ 2) :)) => Tropic.Step.cmp_link _ _ _ _ q33 q37 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q13 _ 1 rfl) q35) :); have q44 := (Tropic.Mag.ofUnit _ _ d _ (@Tropic.Mag.negUnit q4 q25 _
       (@Tropic.Mag.ofPow q4 q25 q13 _ (Tropic.spot_intro q4 q25 4 q13 41 rfl rfl) _ _ q34 2 rfl (@Tropic.Step.cmp_link q4 q10 q6 q13 q33 q37))) :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.times q4 q25 d _
       (@Tropic.Mag.weak q4 q25 d q10 q6 _ (Tropic.spot_intro q4 q25 0 q6 41 rfl rfl) q13 _ (Tropic.spot_intro q4 q25 4 q13 41 rfl rfl) q33 q37 (@Tropic.Mag.twoMark q4 d)) 2) :); have q46 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q42 _ q43) _ q45 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q4 q25 1 q5 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) x) q39 _ q46 (@Tropic.checked q4 q25 _ 41 rfl rfl) :);
       (Tropic.Mag.finish _ _ q47 :) :); have q49 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q25 4 q13 41 rfl rfl) q48 :); have q94 := (fun (q50 : Tropic.Cmp q4 q10 q6 q16) => have q63 := (fun
       (q60 : Tropic.Cmp q4 q10 q16 q13) => have q61 := (Tropic.Step.cmp_link _ _ _ _ q60 (Tropic.Step.cmp_link _ _ _ _ q50 q37) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 4 q13 41 rfl rfl) _ _
       (Tropic.spot_intro q4 q25 0 q6 41 rfl rfl) q48 q61 _ (@Tropic.Mag.plus q4 q25 q10 _ (@Tropic.Mag.weak q4 q25 q10 q10 q6 _ (Tropic.spot_intro q4 q25 0 q6 41 rfl rfl) q16 _ (Tropic.spot_intro q4 q25 5 q16 41 rfl rfl) q50 q37
       (@Tropic.Mag.rootMark q4 q10)) _ (@Tropic.Mag.weak q4 q25 q10 q10 q16 _ (Tropic.spot_intro q4 q25 5 q16 41 rfl rfl) q13 _ (Tropic.spot_intro q4 q25 4 q13 41 rfl rfl) q60 (Tropic.Step.cmp_link _ _ _ _ q50 q37)
       (@Tropic.Mag.rootMark q4 q10))) (@Tropic.checked q4 q25 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :); have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 4 q13 41 rfl rfl) q63 :);
       have q65 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))) q64 2 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q59 _ q65) _ q70 :); have q85 := (fun
       (q83 : Tropic.Good q4 true false q16) => have q84 := (Tropic.Step.sign_zero _ _ q83 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q14 q15) (@Flag.d_triangle G kx C V X Y A)) :); (Tropic.Step.cmp_link _ _ _ _ q50 q37 q84 :) :); have q87 := (fun
       (q52 : ¬Tropic.Cmp q4 q10 q16 q11) => have q72 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) q52 :); have q73 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 41 16))) q72 2 :); have q76 := (Tropic.Lin.plus q4 q25 true q16 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))) 2) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))) q75 :);
       have q82 := (Tropic.Lin.plus _ _ _ _ _ q71 _ (Tropic.Lin.plus _ _ _ _ _ q76 _ q81) :); (Tropic.Lin.finish q4 q25 true q16 false (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.spot_intro q4 q25 5 q16 41 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 41 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot
       (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 41 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.spot
       (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 20)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 41 16))))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 19))
       (Tropic.Pack.spot (Nat.pow 41 20))))) q82 0 (@Tropic.checked q4 q25 _ 41 rfl rfl) q85 :) :); have q89 := (fun (q51 : Tropic.Good q4 false false q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q87)
       (Tropic.Step.cmp_link _ _ _ _ q50 q37) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q11 q8 1 rfl) q51) :); have q90 := (Tropic.Mag.ofUnit _ _ d _ (@Tropic.Mag.negUnit q4 q25 _ (@Tropic.Mag.ofPow q4 q25 q11 _
       (Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) q8 _ (Tropic.spot_intro q4 q25 21 q8 41 rfl rfl) 2 rfl (@Tropic.Step.cmp_link q4 q10 q16 q11 (Classical.byContradiction q87) (Tropic.Step.cmp_link _ _ _ _ q50 q37)))) :);
       have q91 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q25 d _ (@Tropic.Mag.weak q4 q25 d q10 q6 _ (Tropic.spot_intro q4 q25 0 q6 41 rfl rfl) q16 _ (Tropic.spot_intro q4 q25 5 q16 41 rfl rfl) q50 q37
       (@Tropic.Mag.twoMark q4 d)) 2) _ (@Tropic.Mag.times q4 q25 d _ (@Tropic.Mag.weak q4 q25 d q10 q16 _ (Tropic.spot_intro q4 q25 5 q16 41 rfl rfl) q11 _ (Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) (Classical.byContradiction q87)
       (Tropic.Step.cmp_link _ _ _ _ q50 q37) (@Tropic.Mag.twoMark q4 d)) 2) :); have q92 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) _ (Tropic.Mag.plus _ _ _ _ q90 _ q91) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q25 21 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q5 41 rfl rfl) q36 q89 _ q92 (@Tropic.checked q4 q25 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :);
       have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q25 5 q16 41 rfl rfl) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 4)) q49 (Tropic.Pack.spot (Nat.pow 41 5)) q95 :);
       have q144 := (fun (q97 : Tropic.Cmp q4 q10 q6 q20) => have q108 := (fun (q105 : Tropic.Cmp q4 q10 q20 q13) => have q106 := (Tropic.Step.cmp_link _ _ _ _ q105 (Tropic.Step.cmp_link _ _ _ _ q97 q37) :);
       have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 4 q13 41 rfl rfl) _ _ (Tropic.spot_intro q4 q25 0 q6 41 rfl rfl) q48 q106 _ (@Tropic.Mag.plus q4 q25 q10 _ (@Tropic.Mag.weak q4 q25 q10 q10 q6 _
       (Tropic.spot_intro q4 q25 0 q6 41 rfl rfl) q20 _ (Tropic.spot_intro q4 q25 11 q20 41 rfl rfl) q97 q37 (@Tropic.Mag.rootMark q4 q10)) _ (@Tropic.Mag.weak q4 q25 q10 q10 q20 _ (Tropic.spot_intro q4 q25 11 q20 41 rfl rfl) q13 _
       (Tropic.spot_intro q4 q25 4 q13 41 rfl rfl) q105 (Tropic.Step.cmp_link _ _ _ _ q97 q37) (@Tropic.Mag.rootMark q4 q10))) (@Tropic.checked q4 q25 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :);
       have q109 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 4 q13 41 rfl rfl) q108 :); have q110 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))) q109 2 :); have q125 := (fun
       (q123 : Tropic.Good q4 true false q20) => Tropic.Step.cmp_link _ _ _ _ q97 q37 (Tropic.Step.sign_zero _ _ q123 q66) :); have q127 := (fun (q101 : ¬Tropic.Cmp q4 q10 q20 q18) => have q113 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q4 q25 9 q18 41 rfl rfl) q101 :); have q114 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))) q113 2 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 41 5))) q112 _ q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q104 _ q110) _ q115 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ q116 _ (Tropic.Lin.plus _ _ _ _ _ q119 _ q121) :);
       (Tropic.Lin.finish q4 q25 true q20 false (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.spot_intro q4 q25 11 q20 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5))
       (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 41 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 16)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 41 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 20)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16)))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 41 4))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 41 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20)))))) q122 0
       (@Tropic.checked q4 q25 _ 41 rfl rfl) q125 :) :); have q128 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q127) (Tropic.Step.cmp_link _ _ _ _ q97 q37) :); have q136 := (fun (q99 : Tropic.Cmp q4 q10 q18 q11) =>
       have q130 := (fun (q100 : Tropic.Good q4 false false q8) => Tropic.Step.cmp_link _ _ _ _ q99 q128 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q11 q8 1 rfl) q100) :); have q131 := (Tropic.Mag.ofUnit _ _ d _
       (@Tropic.Mag.negUnit q4 q25 _ (@Tropic.Mag.ofPow q4 q25 q11 _ (Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) q8 _ (Tropic.spot_intro q4 q25 21 q8 41 rfl rfl) 2 rfl (@Tropic.Step.cmp_link q4 q10 q18 q11 q99 q128))) :);
       have q132 := (Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q43 _ q131) :); have q133 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q25 d _ (@Tropic.Mag.weak q4 q25 d q10 q20 _
       (Tropic.spot_intro q4 q25 11 q20 41 rfl rfl) q18 _ (Tropic.spot_intro q4 q25 9 q18 41 rfl rfl) (Classical.byContradiction q127) (Tropic.Step.cmp_link _ _ _ _ q97 q37) (@Tropic.Mag.twoMark q4 d)) 2) _ (@Tropic.Mag.times q4 q25 d _
       (@Tropic.Mag.weak q4 q25 d q10 q18 _ (Tropic.spot_intro q4 q25 9 q18 41 rfl rfl) q11 _ (Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) q99 q128 (@Tropic.Mag.twoMark q4 d)) 2) :); have q134 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.times q4 q25 d _ (@Tropic.Mag.weak q4 q25 d q10 q6 _ (Tropic.spot_intro q4 q25 0 q6 41 rfl rfl) q20 _ (Tropic.spot_intro q4 q25 11 q20 41 rfl rfl) q97 q37 (@Tropic.Mag.twoMark q4 d)) 2) _ q133 :);
       have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 21 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q5 41 rfl rfl) q36 q130 _ (Tropic.Mag.plus _ _ _ _ q132 _ q134) (@Tropic.checked q4 q25 _ 41 rfl rfl) :);
       (Tropic.Mag.finish _ _ q135 :) :); have q137 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 41 16))) q137 (Tropic.Pack.spot (Nat.pow 41 20)) (@Tropic.Lin.ofGood q4 q25 _ q18 _ _ _ q79 q80) :); have q142 := (fun (q139 : Tropic.Good q4 true true q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q127)
       (Tropic.Step.cmp_link _ _ _ _ q97 q37) (Tropic.Step.sign_zero q4 q18 q140 q139) :); (Tropic.Lin.finish q4 q25 true q18 true (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.spot_intro q4 q25 9 q18 41 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 20)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 41 16))) (Tropic.Pack.spot (Nat.pow 41 20)))) (Tropic.Lin.plus _ _ _ _ _ q98 _ q138) 0 (@Tropic.checked q4 q25 _ 41 rfl rfl) q142 :) :); have q145 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q4 q25 11 q20 41 rfl rfl) q144 :); have q152 := (fun (q9 : ¬Tropic.Cmp q4 q10 q6 q11) => have q146 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) q9 :);
       have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 16)) q146 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20))) q147 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 11)) q145 _ q148 :);
       have q150 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q32 _ q96) _ q149 :); (Tropic.Lin.finish q4 q25 false q6 false (Tropic.Pack.spot (Nat.pow 41 0)) (@Tropic.spot_intro q4 _ 0 q6 41 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2))
       (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 10)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 20)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16)))))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 41 20)))))) q150 0 (@Tropic.checked q4 q25 _ 41 rfl rfl) q37 :) :); have q154 := (fun (q7 : Tropic.Good q4 false false q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q152) q37 (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q4 q11 q8 1 rfl) q7) :); have q155 := (Tropic.Mag.ofUnit _ _ d _ (@Tropic.Mag.negUnit q4 q25 _ (@Tropic.Mag.ofPow q4 q25 q11 _ (Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) q8 _
       (Tropic.spot_intro q4 q25 21 q8 41 rfl rfl) 2 rfl (@Tropic.Step.cmp_link q4 q10 q6 q11 (Classical.byContradiction q152) q37))) :); have q156 := (Tropic.Mag.plus _ _ _ _ q155 _ (@Tropic.Mag.times q4 q25 d _
       (@Tropic.Mag.weak q4 q25 d q10 q6 _ (Tropic.spot_intro q4 q25 0 q6 41 rfl rfl) q11 _ (Tropic.spot_intro q4 q25 16 q11 41 rfl rfl) (Classical.byContradiction q152) q37 (@Tropic.Mag.twoMark q4 d)) 2) :);
       have q157 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) _ q156 :); have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 21 q8 41 rfl rfl) _ _
       (Tropic.spot_intro q4 q25 1 q5 41 rfl rfl) q36 q154 _ q157 q158 :); (Tropic.Mag.finish _ _ q159 :)
     have q162 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q6 _ (Tropic.spot_intro q4 q25 0 q6 41 rfl rfl) q12 _ (Tropic.spot_intro q4 q25 2 q12 41 rfl rfl) q14 _
       (Tropic.spot_intro q4 q25 8 q14 41 rfl rfl) (@Tropic.Op.subRow q4 q14 q12)))
     have q167 := Tropic.spot_intro q4 q25 22 (Flag.d X A ^ 2 :) 41 rfl rfl
     have q183 := @Arena.Pt.d_nonneg G (views C G) (fine V) (Flag.finePt Y) (Flag.finePt B)
     have q191 := fun (q1 : ¬(AlmostEq d (Flag.d X A) (Flag.d Y B) ∧ Grow d (Flag.d Y B) 1)) => have q166 := (fun (q164 : Tropic.Cmp q4 d q12 q5) => have q165 := (@And.intro (AlmostEq d (Flag.d X A) (Flag.d Y B)) (Grow d (Flag.d Y B) 1)
       (@Iff.mpr _ _ (@Iff.refl _) q160) q164 :); (q1 q165 :) :); have q178 := (fun (q163 : Tropic.Cmp q4 q10 q12 q14) => have q168 := (Tropic.Step.cmp_link _ _ _ _ q163 (Tropic.Step.cmp_z _ _ _ _ q166) :);
       have q169 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q25 8 q14 41 rfl rfl) _ _ q167 _ rfl q168 :); have q170 := (Tropic.Mag.ofUnit _ _ d _ (Tropic.Mag.negUnit _ _ _ q169) :); have q173 := (fun
       (q171 : (Tropic.Good q4 false false (Flag.d X A ^ 2) :)) => Tropic.Step.cmp_link _ _ _ _ q163 (Tropic.Step.cmp_z _ _ _ _ q166) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q14 _ 1 rfl) q171) :);
       have q174 := (Tropic.Mag.weak _ _ _ _ _ _ q167 _ _ (Tropic.spot_intro q4 q25 1 q5 41 rfl rfl) m q173 (Tropic.Mag.rootMark q4 d) :); have q175 := (Tropic.Mag.plus _ _ _ _ q174 _ (@Tropic.Mag.times q4 q25 d _
       (@Tropic.Mag.weak q4 q25 d q10 q12 _ (Tropic.spot_intro q4 q25 2 q12 41 rfl rfl) q14 _ (Tropic.spot_intro q4 q25 8 q14 41 rfl rfl) q163 (Tropic.Step.cmp_z _ _ _ _ q166) (@Tropic.Mag.twoMark q4 d)) 2) :);
       have q176 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q25 d _ q42 _ (@Tropic.Mag.strong q4 q25 d d q5 _ (Tropic.spot_intro q4 q25 1 q5 41 rfl rfl) q12 _ (Tropic.spot_intro q4 q25 2 q12 41 rfl rfl) q166
       (Tropic.Step.cmp_z _ _ _ _ q36))) _ (Tropic.Mag.plus _ _ _ _ q170 _ q175) :); have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 1 q5 41 rfl rfl) _ _ (Tropic.spot_intro q4 q25 2 q12 41 rfl rfl) q166
       (Tropic.Step.cmp_z _ _ _ _ q36) _ q176 (@Tropic.checked q4 q25 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q177 :) :); have q179 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 8 q14 41 rfl rfl) q178 :);
       have q185 := (fun (q182 : Tropic.Good q4 true true q12) => Tropic.Step.cmp_z _ _ _ _ q166 (Tropic.Step.sign_zero q4 q12 q183 q182) :); have q187 := (fun (q161 : ¬Tropic.Promo q4 false q12 q6) =>
       have q180 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q25 0 q6 41 rfl rfl) q161 :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))) q179 (Tropic.Pack.spot
       (Nat.pow 41 0)) q180 :); (Tropic.Lin.finish q4 q25 true q12 true (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.spot_intro q4 q25 2 q12 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.spot (Nat.pow 41 0))))
       (Tropic.Lin.plus _ _ _ _ _ q162 _ q181) 0 (@Tropic.checked q4 q25 _ 41 rfl rfl) q185 :) :); have q188 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q187) :); have q189 := (Tropic.Step.cmp_link _ q10 _ _ q188
       (Tropic.Step.cmp_z _ _ _ _ q166) :); have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 41 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 41 rfl rfl) q160 q189 _ (@Tropic.Mag.plus q4 q25 d _
       (@Tropic.Mag.strong q4 q25 d d q5 _ (Tropic.spot_intro q4 q25 1 q5 41 rfl rfl) q12 _ (Tropic.spot_intro q4 q25 2 q12 41 rfl rfl) q166 (Tropic.Step.cmp_z _ _ _ _ q36)) _ (@Tropic.Mag.weak q4 q25 d q10 q12 _
       (Tropic.spot_intro q4 q25 2 q12 41 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 0 q6 41 rfl rfl) q188 (Tropic.Step.cmp_z _ _ _ _ q166) (@Tropic.Mag.twoMark q4 d))) (@Tropic.checked q4 q25 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q190 :)
     exact Classical.byContradiction q191)
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Flag.d X A - Flag.d Y B
   let q7 := Tropic.Step.two q4
   let q8 := Flag.d X A ^ 2 - Flag.d Y B ^ 2
   let q9 := Flag.d X A + Flag.d Y B
   let q10 := q9 * q5
   let q11 := Tropic.Step.one q4
   let q12 := Tropic.Op.sub q4 q8 q10
   let q13 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q11) (Tropic.fork q4 2 (fun h => q8) fun h => q9)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q10)
     fun h => q12) (Tropic.fork q4 6 (fun h => Arena.Pt.d (Flag.finePt X) (Flag.finePt A)) fun h => Arena.Pt.d (Flag.finePt Y) (Flag.finePt B))) }
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 5 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q8 15 rfl rfl) (Tropic.Op.subRow q4 q8 q10)
   have q15 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q17 := @sq_sub_sq (Scale.R G) Scale.instFieldR.toCommRing (Flag.d X A) (Flag.d Y B)
   have q18 := @Iff.mp _ (Tropic.Good q4 false false q12) (Tropic.Op.eqSub q4 q8 q10) q17
   have q19 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q13 5 q12 15 rfl rfl) q18
   have q23 := @Iff.mp _ (¬Tropic.Cmp q4 d q11 q5) (@Iff.refl _) (And.left h)
   have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q13 1 q11 15 rfl rfl)
   have q30 := Tropic.Mag.ofUnit _ _ d _ (Tropic.Mag.negUnit _ _ _ q29)
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 7 _ 15 rfl rfl) q9 _
     (Tropic.spot_intro q4 q13 3 q9 15 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q5 _ (Tropic.spot_intro q4 q13 0 q5 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 7 _ 15 rfl rfl) _ _
     (@Tropic.spot_intro q4 q13 6 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q37 := Tropic.spot_intro q4 q13 7 (Arena.Pt.d (Flag.finePt Y) (Flag.finePt B)) 15 rfl rfl
   have q50 := Tropic.Lin.ofZero _ _ false q9 _ q36
   have q56 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
     (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))))) 15 rfl rfl
   have q58 := fun (q1 : (¬AlmostEq d (Flag.d X A ^ 2) (Flag.d Y B ^ 2) :)) => have q22 := (fun (q21 : ¬Tropic.Cmp q4 d q11 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q26 := (fun (q6 : ¬Tropic.Cmp q4 q7 q8 q10) => have q16 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 4 q10 15 rfl rfl) q6 :);
     have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q16 (Tropic.Pack.spot (Nat.pow 15 5)) q19 :); (Tropic.Lin.finish q4 q13 false q8 false (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q4 _ 2 q8 15 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q4 q13 _ 15 rfl rfl) q24 :) :); have q28 := (fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q26) q24 (Tropic.Step.prod_right q4 q9 q5 q10 rfl q2) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q8 15 rfl rfl)
     (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rootMark q4 d) :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.ofUnit q4 q13 d _ (@Tropic.Mag.ofMul q4 q13 q9 _
     (@Tropic.spot_intro q4 q13 3 q9 15 rfl rfl) q5 _ (@Tropic.spot_intro q4 q13 0 q5 15 rfl rfl) q10 _ (Tropic.spot_intro q4 q13 4 q10 15 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q7 q8 q10 (Classical.byContradiction q26) q24))) :);
     have q33 := (Tropic.Mag.strong _ _ d _ _ _ (Tropic.spot_intro q4 q13 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q11 15 rfl rfl) q23 q28 :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 2 q8 15 rfl rfl) _ _
     (Tropic.spot_intro q4 q13 4 q10 15 rfl rfl) (Classical.byContradiction q26) q24 (Tropic.Mag.twoMark q4 d) :); have q41 := (fun (q39 : Tropic.Good q4 false false q9) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q24
     (Tropic.Step.prod_left q4 q9 q5 q10 rfl q39) :); have q46 := (fun (q38 : Tropic.Cmp q4 q7 q9 (Arena.Pt.d (Flag.finePt Y) (Flag.finePt B))) => have q42 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q4 q13 1 q11 15 rfl rfl)
     (And.right h) (Tropic.Step.cmp_link _ _ _ _ q38 q41) (Tropic.Mag.rootMark q4 d) :); have q43 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.plus q4 q13 d _ q34 _ (@Tropic.Mag.weak q4 q13 d q7 q9 _
     (Tropic.spot_intro q4 q13 3 q9 15 rfl rfl) _ _ q37 q38 q41 (Tropic.Mag.twoMark q4 d))) :); have q44 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q30 _ q32) _ q43 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q13 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q11 15 rfl rfl) q23 q28 _ q44 (@Tropic.checked q4 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q37 q46) 2 :); have q52 := (fun (q35 : ¬Tropic.Cmp q4 q7 q9 q5) => have q48 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q13 0 q5 15 rfl rfl) q35 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.spot (Nat.pow 15 0)) q48 :); (Tropic.Lin.finish q4 q13 false q9 false (Tropic.Pack.spot (Nat.pow 15 3))
     (Tropic.spot_intro q4 q13 3 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 2) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q49) 0 (@Tropic.checked q4 q13 _ 15 rfl rfl) q41 :) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q13 3 q9 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 q5 15 rfl rfl) (Classical.byContradiction q52) q41 (Tropic.Mag.twoMark q4 d) :); have q54 := (Tropic.Mag.plus _ _ _ _ q33 _
     (Tropic.Mag.plus _ _ _ _ q34 _ q53) :); have q55 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q30 _ q32) _ q54 :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q5 15 rfl rfl) _ _
     (Tropic.spot_intro q4 q13 1 q11 15 rfl rfl) q23 q28 _ q55 q56 :); (Tropic.Mag.finish _ _ q57 :)
   exact Classical.byContradiction q58)

set_option maxHeartbeats 4000000 in
theorem price_near (p : Net I J) (F A : I → V.Flag)
    (x : ∀ i, (F i).d (A i)^2 ≺ₐ[d] 1) (v : ∀ i, (F i).Within 0 1)
    (m : V.dim ≼ₐ[d] 1)
    (lF : Legal F) (lA : Legal A) :
    price p F =ₐ[d] price p A := by
  have k i j := d_sq_near (x i) (x j)
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 := Flag.d (F i) (F j) ^ 2
         have q4 := @Scale.instIsStrictOrderedRingR G
         let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
         let q6 := Tropic.Step.one q5
         have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
         let q10 := Tropic.Op.sub q5 q2 (dim V)
         have q11 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 (dim V)) (d_sq_unit (v i) (v j))
         let q12 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => dim V) fun h => q10) }
         have q13 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q12 3 q10 7 rfl rfl) q11
         have q18 := Tropic.Step.pow_even q5 (Arena.Pt.d (Flag.finePt (F i)) (Flag.finePt (F j))) q2 1 rfl
         have q27 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
         have q29 := fun (q1 : ¬Grow d q2 1) => have q20 := (fun (q17 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 d q2 q6 q1 (Tropic.Step.sign_zero _ _ q18 q17) :); have q22 := (fun (q9 : ¬Tropic.Promo q5 true q2 (dim V)) =>
           have q14 := (Tropic.Lin.ofNotPromo q5 q12 q2 true (dim V) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q5 q12 2 (dim V) 7 rfl rfl) q9 :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 7 2))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q13 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _
           (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q15 :); (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
           (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 q12 _ 7 rfl rfl) q20 :) :); have q23 := (Tropic.Step.promo_cmp _ _ _ _
           (Classical.byContradiction q22) :); have q24 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q23 (Tropic.Step.cmp_z q5 d q2 q6 q1) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2
           (dim V) 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) m q24 (Tropic.Mag.rootMark q5 d) :); have q26 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ (Tropic.spot_intro q5 q12 1 q2 7 rfl rfl) _ _
           (Tropic.spot_intro q5 q12 2 (dim V) 7 rfl rfl) q23 (Tropic.Step.cmp_z q5 d q2 q6 q1) (Tropic.Mag.twoMark q5 d) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) _ _
           (Tropic.spot_intro q5 q12 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26) q27 :); (Tropic.Mag.finish _ _ q28 :)
         exact Classical.byContradiction q29))
  have ev : variance F =ₐ[d] variance A := by
    unfold variance; (suffices q0 : ∀ (i : NSA.Obj.El I), AlmostEq d (ravg fun i' => Flag.d (F i) (F i') ^ 2) (ravg fun i' => Flag.d (A i) (A i') ^ 2) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2 _ _
                         let q4 : (Space.{1}) := internalSpace Dyn
                         let q23 := Space.witness q4
                         have q25 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _
                           (Plot.app (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :);
                           have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :);
                           have q22 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :);
                           have q18 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q19 := (Plot.app (lF q13) (Plot.app (Plot.asLegal q3 q13) q18) :); have q20 := (Plot.app (Plot.app
                           (@Flag.legal_d G kx C q13) q17) q19 :); (Plot.app (@Scale.legal_pow G 2 q13) (Plot.app q20 (Plot.app (lF q13) q16)) :) :); have q24 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q23 (fun i =>
                           instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (F (q2 i)) (F i') ^ 2 :) q22 :); (Plot.app q12 q24 :)
                         have q26 := @instHFiniteOfTestable _ qi1
                         have q27 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (F i) (F i') ^ 2 :) q25
                         let q28 := HDist.measure (HDist.unif I)
                         have q29 := @HMeasure.slim_of_testable _ q28 qi1
                         have q30 := @instModMassMeasure I G (HDist.unif I)
                         have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => ravg fun i' => Flag.d (F i) (F i') ^ 2 :) q27
                         have q56 := fun (q32 : Probe) (q33 : NSA.Obj.El q32.obj → NSA.Obj.El I) (q34 : Plot q33) => have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q32 :); have q37 := (plot_proof (fun
                           (q36 : NSA.Obj.El q32.obj) => qi1) :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q32) q35) (fun (q36 : NSA.Obj.El q32.obj) => qi1) q37 :); have q40 := (plot_proof (fun
                           (q39 : NSA.Obj.El q32.obj) => q26) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ q38 (fun (q39 : NSA.Obj.El q32.obj) => q26) q40 :); have q43 := (plot_proof (fun (q42 : NSA.Obj.El q32.obj) => qi2) :);
                           have q44 := (@Plot.app _ _ _ _ _ _ _ _ q41 (fun (q42 : NSA.Obj.El q32.obj) => qi2) q43 :); have q54 := (fun (q45 : Probe) (q46 : NSA.Obj.El (Arr q45.obj q32.obj)) (q47 : NSA.Obj.El q45.obj → NSA.Obj.El I)
                           (q48 : Plot q47) => have q49 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q45 :); have q50 := (Plot.app (@legal_ieval_const q45.obj q32.obj q46 q45) (plot_id q45) :); have q51 := (Plot.app (lA q45) (Plot.app
                           (Plot.asLegal q34 q45) q50) :); have q52 := (Plot.app (Plot.app (@Flag.legal_d G kx C q45) q49) q51 :); (Plot.app (@Scale.legal_pow G 2 q45) (Plot.app q52 (Plot.app (lA q45) q48)) :) :); have q55 := (@plot_fun q32
                           (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q23 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (A (q33 i)) (A i') ^ 2 :) q54 :);
                           (Plot.app q44 q55 :)
                         have q57 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (A i) (A i') ^ 2 :) q56
                         have q58 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => ravg fun i' => Flag.d (A i) (A i') ^ 2 :) q57
                         have q59 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR d 1
                         have q60 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q29 q30 _ (@instSupportSupp I q28)
                         have q61 := @Scale.instIsStrictOrderedRingR G
                         have q62 := @instDisplayRElRexpectOfNat _ G _ q29
                         exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay ravg false d) _ _ _ _ q31 q58 q59 q0)); intro; 
                                       (suffices q0 : (by rename_i qi1 qi2 _ _ qi3; exact (∀ (i : NSA.Obj.El I), AlmostEq d (Flag.d (F qi3) (F i) ^ 2) (Flag.d (A qi3) (A i) ^ 2)) : Prop) from (by
                                           rename_i qi1 qi2 _ _ qi3
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q5 := (@legal_auto _ _ _
                                             (@Flag.instAllLegal G kx C V) (F qi3) q1 :); have q6 := (Plot.app (Plot.app (@Flag.legal_d G kx C q1) q4) q5 :); (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q6 (Plot.app (lF q1) q3)) :)
                                           have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                             (fun i => Flag.d (F qi3) (F i) ^ 2 :) q8
                                           have q10 := @instHFiniteOfTestable _ qi1
                                           let q11 := HDist.measure (HDist.unif I)
                                           have q12 := @HMeasure.slim_of_testable _ q11 qi1
                                           have q13 := @instModMassMeasure I G (HDist.unif I)
                                           have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Flag.d (F qi3) (F i) ^ 2 :) q9
                                           have q22 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q15 :); have q19 := (@legal_auto _ _ _
                                             (@Flag.instAllLegal G kx C V) (A qi3) q15 :); have q20 := (Plot.app (Plot.app (@Flag.legal_d G kx C q15) q18) q19 :); (Plot.app (@Scale.legal_pow G 2 q15) (Plot.app q20 (Plot.app
                                             (lA q15) q17)) :)
                                           have q23 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                             (fun i => Flag.d (A qi3) (A i) ^ 2 :) q22
                                           have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Flag.d (A qi3) (A i) ^ 2 :) q23
                                           have q25 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR d 1
                                           have q26 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp I q11)
                                           have q27 := @Scale.instIsStrictOrderedRingR G
                                           have q28 := @instDisplayRElRexpectOfNat _ G _ q12
                                           exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay ravg false d) _ _ _ _ q14 q24 q25 q0)); intro; exact k _ _
  have ee : edge p F =ₐ[d] edge p A := by
    unfold edge; (suffices q0 : ∀ (i : NSA.Obj.El J), AlmostEq d (ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval p i) i_1)) ^ 2) (ravg fun i_1 => Flag.d (A i_1) (A (HEquiv.eval (ieval p i) i_1)) ^ 2) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 qi3 qi4
                     let q4 : (Space.{1}) := internalSpace Dyn
                     have q22 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                     let q23 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
                     let q31 := Space.witness q4
                     have q33 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El J) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _
                       (Plot.app (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :);
                       have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :);
                       have q30 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :);
                       have q18 := (Plot.app (Plot.app (@Flag.legal_d G kx C q13) q17) (Plot.app (lF q13) q16) :); have q21 := (fun (q19 : NSA.Obj.El q13.obj) => @HEquiv.eval._proof_1 I I (ieval p (q2 (ieval q14 q19))) (q15 q19) :);
                       have q24 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q25 := (Plot.app (@legal_ieval_const J (HPerm I) p q13) (Plot.app (Plot.asLegal q3 q13) q24) :);
                       have q26 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q22 q23 q13) q25 :); have q27 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q26 q16 :); have q28 := (@Plot.app _ _ _ _ _ _ _ _
                       (lF q13) (fun i => HEquiv.eval (ieval p (q2 (ieval q14 i))) (q15 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q27) :); (Plot.app (@Scale.legal_pow G 2 q13) (Plot.app q18 q28) :) :); have q32 := (@plot_fun q1
                       (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q31 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval p
                       (q2 i)) i_1)) ^ 2 :) q30 :); (Plot.app q12 q32 :)
                     have q34 := @instHFiniteOfTestable _ qi1
                     have q35 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) q4 q31 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval
                       (ieval p i) i_1)) ^ 2 :) q33
                     have q36 := @instHFiniteOfTestable _ qi3
                     let q37 := HDist.measure (HDist.unif J)
                     have q38 := @HMeasure.slim_of_testable _ q37 qi3
                     have q39 := @instModMassMeasure J G (HDist.unif J)
                     have q40 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q37) (fun i => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval p i) i_1)) ^ 2 :) q35
                     have q71 := fun (q41 : Probe) (q42 : NSA.Obj.El q41.obj → NSA.Obj.El J) (q43 : Plot q42) => have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q41 :); have q46 := (plot_proof (fun
                       (q45 : NSA.Obj.El q41.obj) => qi1) :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q41) q44) (fun (q45 : NSA.Obj.El q41.obj) => qi1) q46 :); have q49 := (plot_proof (fun
                       (q48 : NSA.Obj.El q41.obj) => q34) :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ q47 (fun (q48 : NSA.Obj.El q41.obj) => q34) q49 :); have q52 := (plot_proof (fun (q51 : NSA.Obj.El q41.obj) => qi2) :);
                       have q53 := (@Plot.app _ _ _ _ _ _ _ _ q50 (fun (q51 : NSA.Obj.El q41.obj) => qi2) q52 :); have q69 := (fun (q54 : Probe) (q55 : NSA.Obj.El (Arr q54.obj q41.obj)) (q56 : NSA.Obj.El q54.obj → NSA.Obj.El I)
                       (q57 : Plot q56) => have q58 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q54 :); have q59 := (Plot.app (Plot.app (@Flag.legal_d G kx C q54) q58) (Plot.app (lA q54) q57) :); have q62 := (fun
                       (q60 : NSA.Obj.El q54.obj) => @HEquiv.eval._proof_1 I I (ieval p (q42 (ieval q55 q60))) (q56 q60) :); have q63 := (Plot.app (@legal_ieval_const q54.obj q41.obj q55 q54) (plot_id q54) :); have q64 := (Plot.app
                       (@legal_ieval_const J (HPerm I) p q54) (Plot.app (Plot.asLegal q43 q54) q63) :); have q65 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q22 q23 q54) q64 :);
                       have q66 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q65 q57 :); have q67 := (@Plot.app _ _ _ _ _ _ _ _ (lA q54) (fun i => HEquiv.eval (ieval p (q42 (ieval q55 i))) (q56 i))
                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q62 q66) :); (Plot.app (@Scale.legal_pow G 2 q54) (Plot.app q59 q67) :) :); have q70 := (@plot_fun q41 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q31 (fun i =>
                       instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (A i_1) (A (HEquiv.eval (ieval p (q42 i)) i_1)) ^ 2 :) q69 :); (Plot.app q53 q70 :)
                     have q72 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) q4 q31 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (A i_1) (A (HEquiv.eval
                       (ieval p i) i_1)) ^ 2 :) q71
                     have q73 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q37) (fun i => ravg fun i_1 => Flag.d (A i_1) (A (HEquiv.eval (ieval p i) i_1)) ^ 2 :) q72
                     have q74 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR d 1
                     have q75 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q38 q39 _ (@instSupportSupp J q37)
                     have q76 := @Scale.instIsStrictOrderedRingR G
                     have q77 := @instDisplayRElRexpectOfNat _ G _ q38
                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay ravg false d) _ _ _ _ q40 q73 q74 q0)); intro; 
                                   (suffices q0 : (by rename_i qi1 qi2 _ _ qi3; exact (∀ (i : NSA.Obj.El I), AlmostEq d (Flag.d (F i) (F (HEquiv.eval (ieval p qi3) i)) ^ 2) (Flag.d (A i) (A (HEquiv.eval (ieval p qi3) i)) ^ 2)) : Prop) from
                                      (by
                                       rename_i qi1 qi2 _ _ qi3
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q8 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                                       let q9 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) (ieval p qi3)
                                       have q13 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q5 := (Plot.app (Plot.app
                                         (@Flag.legal_d G kx C q1) q4) (Plot.app (lF q1) q3) :); have q7 := (fun (q6 : NSA.Obj.El q1.obj) => @HEquiv.eval._proof_1 I I (ieval p qi3) (q2 q6) :); have q10 := (Transfer.Prog.plot_push _
                                         (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q8 q9 q1) q3 :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ (lF q1) (fun i => HEquiv.eval (ieval p qi3) (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q7 q10) :);
                                         (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q5 q11) :)
                                       have q14 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                         (fun i => Flag.d (F i) (F (HEquiv.eval (ieval p qi3) i)) ^ 2 :) q13
                                       have q15 := @instHFiniteOfTestable _ qi1
                                       let q16 := HDist.measure (HDist.unif I)
                                       have q17 := @HMeasure.slim_of_testable _ q16 qi1
                                       have q18 := @instModMassMeasure I G (HDist.unif I)
                                       have q19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q16) (fun i => Flag.d (F i) (F (HEquiv.eval (ieval p qi3) i)) ^ 2 :) q14
                                       have q31 := fun (q20 : Probe) (q21 : NSA.Obj.El q20.obj → NSA.Obj.El I) (q22 : Plot q21) => have q23 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q20 :); have q24 := (Plot.app (Plot.app
                                         (@Flag.legal_d G kx C q20) q23) (Plot.app (lA q20) q22) :); have q27 := (fun (q25 : NSA.Obj.El q20.obj) => @HEquiv.eval._proof_1 I I (ieval p qi3) (q21 q25) :); have q28 := (Transfer.Prog.plot_push _
                                         (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q8 q9 q20) q22 :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ (lA q20) (fun i => HEquiv.eval (ieval p qi3) (q21 i))
                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q28) :); (Plot.app (@Scale.legal_pow G 2 q20) (Plot.app q24 q29) :)
                                       have q32 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                         (fun i => Flag.d (A i) (A (HEquiv.eval (ieval p qi3) i)) ^ 2 :) q31
                                       have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q16) (fun i => Flag.d (A i) (A (HEquiv.eval (ieval p qi3) i)) ^ 2 :) q32
                                       have q34 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR d 1
                                       have q35 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q17 q18 _ (@instSupportSupp I q16)
                                       have q36 := @Scale.instIsStrictOrderedRingR G
                                       have q37 := @instDisplayRElRexpectOfNat _ G _ q17
                                       exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay ravg false d) _ _ _ _ q19 q33 q34 q0)); intro; exact k _ _
  unfold price; (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1 qi2 qi3 qi4
                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                 let q3 := variance F - 100 * edge p F
                 let q4 := 100 * edge p A
                 let q5 := variance A - q4
                 have q7 := @Scale.instIsStrictOrderedRingR G
                 let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
                 let q9 := Tropic.Step.two q8
                 let q10 := q3 - q5
                 let q11 := edge p F - edge p A
                 have q12 := Tropic.Op.scaleMul q8 100 (edge p A) q4 1 100 rfl (Tropic.Op.castRow q8 100)
                 let q13 := Tropic.Step.one q8
                 let q14 := variance F - variance A
                 let q15 : (Tropic.Basis q8) := { base := 617, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q13) fun h => q10)) (Tropic.fork q8 3 (fun h => 100 * edge p F)
                                                    (Tropic.fork q8 4 (fun h => edge p F) fun h => q3))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => variance F) (Tropic.fork q8 7 (fun h => q4) fun h => edge p A)) (Tropic.fork q8 9
                   (fun h => q5) (Tropic.fork q8 10 (fun h => variance A) fun h => q14))) }
                 have q16 := Tropic.spot_intro q8 q15 8 (edge p A) 617 rfl rfl
                 have q17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q15 7 q4 617 rfl rfl) _ _ q16 _ _ q12
                 have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ q3 _ (@Tropic.spot_intro q8 _ 5 q3 617 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 3 _ 617 rfl rfl) _ _
                   (@Tropic.spot_intro q8 _ 6 _ 617 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ (Tropic.Lin.rzNeg _ _ _ q17)
                 have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q8 _ _ _ (@Tropic.spot_intro q8 _ 3 _ 617 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 4 _ 617 rfl rfl) 1 100 (@Tropic.Op.scaleMul q8 _ _ _ 1 100 rfl
                   (@Tropic.Op.castRow q8 100))) _ q18
                 have q20 := Tropic.spot_intro q8 q15 10 (variance A) 617 rfl rfl
                 have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 9 q5 617 rfl rfl) _ _ (Tropic.spot_intro q8 q15 7 q4 617 rfl rfl) _ _ q20 (Tropic.Op.subRow q8 (variance A) q4)
                 have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 q10 _ (@Tropic.spot_intro q8 q15 2 q10 617 rfl rfl) q5 _ (Tropic.spot_intro q8 q15 9 q5 617 rfl rfl) q3 _
                   (@Tropic.spot_intro q8 q15 5 q3 617 rfl rfl) (@Tropic.Op.subRow q8 q3 q5)))
                 have q23 := Tropic.spot_intro q8 q15 6 (variance F) 617 rfl rfl
                 have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 11 q14 617 rfl rfl) _ _ q20 _ _ q23 (Tropic.Op.subRow q8 (variance F) (variance A))
                 have q25 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 q11 _ (@Tropic.spot_intro q8 q15 0 q11 617 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q8 q15 4 _ 617 rfl rfl)
                   (@Tropic.Op.subRow q8 _ _))) 100
                 have q26 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
                 have q27 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q26)
                 have q31 := @Iff.mp _ (¬Tropic.Cmp q8 d q13 q11) (@Iff.refl _) ee
                 have q33 := @Iff.mp _ (¬Tropic.Cmp q8 d q13 q14) (@Iff.refl _) ev
                 have q36 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 617 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 617 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 617 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 617 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 617 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 617 2)))))) 617 rfl rfl
                 have q47 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 617 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 617 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 617 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 617 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 617 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 617 2)))))) 617 rfl rfl
                 have q49 := fun (q1 : ¬AlmostEq d q3 q5) => have q30 := (fun (q29 : ¬Tropic.Cmp q8 d q13 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30)
                   (Tropic.Step.cmp_z _ _ _ _ q31) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 1 q13 617 rfl rfl) _ _ (Tropic.spot_intro q8 q15 2 q10 617 rfl rfl) (Classical.byContradiction q30)
                   (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q8 d) :); have q38 := (fun (q28 : Tropic.Cmp q8 q9 q10 q14) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 2 q10 617 rfl rfl) _ _
                   (Tropic.spot_intro q8 q15 11 q14 617 rfl rfl) q28 q32 (Tropic.Mag.twoMark q8 d) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 11 q14 617 rfl rfl) _ _
                   (Tropic.spot_intro q8 q15 1 q13 617 rfl rfl) q33 (Tropic.Step.cmp_link _ _ _ _ q28 q32) _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) q36 :); (Tropic.Mag.finish _ _ q37 :) :);
                   have q39 := (Tropic.Lin.ofSmall q8 q15 false q10 true q14 (Tropic.Pack.spot (Nat.pow 617 11)) (Tropic.spot_intro q8 q15 11 q14 617 rfl rfl) q38 :); have q44 := (fun (q6 : ¬Tropic.Cmp q8 q9 q10 q11) =>
                   have q40 := (Tropic.Lin.ofSmall q8 q15 false q10 false q11 (Tropic.Pack.spot (Nat.pow 617 0)) (Tropic.spot_intro q8 q15 0 q11 617 rfl rfl) q6 :); have q41 := (Tropic.Lin.times q8 q15 false q10 (Tropic.Pack.spot
                   (Nat.pow 617 0)) q40 100 :); have q42 := (Tropic.Lin.plus q8 q15 false q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 617 11))) q39 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 617 0)) 100) q41 :);
                   (Tropic.Lin.finish q8 q15 false q10 true (Tropic.Pack.spot (Nat.pow 617 2)) (@Tropic.spot_intro q8 _ 2 q10 617 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                   (Tropic.Pack.spot (Nat.pow 617 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 617 4)) 100))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 617 5)) (Tropic.Pack.spot (Nat.pow 617 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 617 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 617 7)) 1) (Tropic.Pack.swap
                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 617 8)) 100)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 617 9)) (Tropic.Pack.spot (Nat.pow 617 7)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 617 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 617 2)) (Tropic.Pack.spot (Nat.pow 617 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 617 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 617 11)) (Tropic.Pack.spot (Nat.pow 617 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 617 6)))) (Tropic.Pack.times
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 617 0)) (Tropic.Pack.spot (Nat.pow 617 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 617 4))))) 100)))) (Tropic.Pack.plus
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 617 11))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 617 0)) 100))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q42) 0 (@Tropic.checked q8 q15 _ 617 rfl rfl) q32 :) :);
                   have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q32 :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 2 q10 617 rfl rfl) _ _ (Tropic.spot_intro q8 q15 0 q11 617 rfl rfl)
                   (Classical.byContradiction q44) q32 (Tropic.Mag.twoMark q8 d) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q11 617 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q13 617 rfl rfl) q31 q45 _
                   (Tropic.Mag.plus _ _ _ _ q34 _ q46) q47 :); (Tropic.Mag.finish _ _ q48 :)
                 exact Classical.byContradiction q49)

theorem gap_shift (e : HPerm I) (A B : I → V.Flag) (lA : Legal A) (lB : Legal B) :
    gap A (fun z => A (e z)) ≤ 6 * gap A B + 4 * gap B (fun z => B (e z)) := by
  let X z := A (e z); let Y z := B (e z)
  have h : gap X Y = gap A B := ravg_equiv (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (Plot.app (lA J) ‹Plot x›)) (Plot.app
    (lB J) ‹Plot x›))) e (fun z => (A z).d (B z) ^ 2)
  change gap A X ≤ _ + 4 * gap B Y
  linarith only [gap_tri (lF := by exact fun I => lA I) (lH := by exact fun I => lB I) (lA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (lA J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) I) e) J) ‹Plot x›))) A B X, gap_tri (lF := by exact fun I => lB I) (lH := by exact fun I_1 => plot_fun fun J r x a => Plot.app (lB J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) I) e) J) ‹Plot x›))) (lA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (lA J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) I) e) J) ‹Plot x›))) B Y X, gap_comm Y X, h]

end OAI.NumberTheory.EllipticRank.SAM
