-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Place
public import OAI.NumberTheory.RankCircuits.NSA.StdPart
public import OAI.NumberTheory.RankCircuits.Grid.Matrix
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits NSA Growth

/-- Spectator size requirement: log size infinitesimal compared with precision. -/
class Fits (S : NSA.Obj.{0}) (n : ℕˢ) : Prop where
  large : 1 ≺ (n : ℝˢ)
  small : hlog (hcard S) ≺ (n : ℝˢ)

def opObj (S : NSA.Obj.{0}) (K G : Type) [Field K] : NSA.Obj :=
  HMatrix S S (MonoidAlgebra K G)

abbrev Op (S : NSA.Obj.{0}) (K G : Type) [Field K] := (opObj S K G).El

namespace Op

variable {S : NSA.Obj.{0}} {K G : Type} [Field K]

def coeff (A : Op S K G) (i j : S) (g : Hy G) : Hy K :=
  Transfer.Prog.read ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) × (delta% (delta% ρ.1).2)) × (delta% (delta% (delta% ρ.1).1).2)) × G) (fun ρ => K) (fun ρ => DFunLike.coe
    ((delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)).coeff (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2)
    (MonoidAlgebra K G)) × (delta% (delta% ρ.1).2)) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => G) (fixed G) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2)
    (MonoidAlgebra K G)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) S (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (fun ρ =>
    (delta% (delta% ρ.1).2)) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty S) A) i) j) g) (fixed K) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
         (MonoidAlgebra K G)) _ _ q5 :); have q30 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q28 := (fun (q10 : Reidx q7.stage)
         (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : Rep q10.stage i q11) => have q26 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run (q13.run i)))) (q15 : Rep q13.stage j q14) =>
         have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q13) :);
         have q19 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8 (q10.run (q13.run i))) q18 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q8 q9 q10) q13) :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q11 (q13.run i)) q19 (Rep.reidx q12 q13) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q14 q20 q15 :); have q24 := (fun
         (q16 : ShelfModel.Sample → G) (q17 : Rep q13.stage g q16) => have q22 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q16 q21 q17 :); have q23 := (Transfer.Prog.fits _ (fun ρ => K) (fun ρ => DFunLike.coe
         (ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2) _ (fixed K) _ q22 (@Transfer.tr_std q13.stage Type K) :); (Transfer.doneBase q13.stage _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type G) q24 :) :);
         (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q26 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q28 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q30 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q31 :)
       exact Transfer.doneClose _ _ q33))

theorem ext {A B : Op S K G} : (∀ i j g, A.coeff i j g = B.coeff i j g) → A = B := by
  (suffices q0 : ∀ {S : Type} {A B : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), DFunLike.coe (A i j).coeff g = DFunLike.coe (B i j).coeff g) → A = B from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q10 := opObj S K G
      have q125 := fun (q1 : ShelfModel.Stage) => have q123 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q122 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i =>
        q2 (q7.run i)) q11 (Rep.reidx q3 q7) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q12 :); have q121 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Matrix (q2
        (q7.run (q14.run i))) (q2 (q7.run (q14.run i))) (MonoidAlgebra K G)) (q16 : Rep q14.stage B q15) => have q114 := (fun (q17 : Obj.El S) (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q18.run i))))
        (q20 : Rep q18.stage q17 q19) => have q112 := (fun (q21 : Obj.El S) (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q18.run (q22.run i))))) (q24 : Rep q22.stage q21 q23) => have q110 := (fun
        (q25 : Hy G) (q26 : Reidx q22.stage) (q27 : ShelfModel.Sample → G) (q28 : Rep q26.stage q25 q27) => have q62 := (fun (q29 : ShelfModel.Stage) => have q60 := (fun (q30 : ShelfModel.Sample → Type) (q31 : Rep q29 S q30) =>
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q30 (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ q30 q32 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q33 :); have q59 := (fun (q35 : Reidx q29) (q36 : (i : ShelfModel.Sample) → Matrix (q30
        (q35.run i)) (q30 (q35.run i)) (MonoidAlgebra K G)) (q37 : Rep q35.stage A q36) => have q57 := (fun (q38 : Reidx q35.stage) (q39 : (i : ShelfModel.Sample) → q30 (q35.run (q38.run i))) (q40 : Rep q38.stage q17 q39) =>
        have q55 := (fun (q41 : Reidx q38.stage) (q42 : (i : ShelfModel.Sample) → q30 (q35.run (q38.run (q41.run i)))) (q43 : Rep q41.stage q21 q42) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q35) q38) q41 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q30 (q35.run (q38.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) q46 :); have q48 := (Transfer.Prog.models_push _
        (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ (fun i => q36 (q38.run (q41.run i))) q47 (@Rep.reidx _ q10 _ A _ (@Rep.reidx _ q10 _ A q36 q37 q38) q41) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q17 _
        (fun i => q39 (q41.run i)) q48 (Rep.reidx q40 q41) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q21 _ q42 q49 q43 :); have q53 := (fun (q44 : ShelfModel.Sample → G) (q45 : Rep q41.stage q25 q44) =>
        have q51 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q25 _ q44 q50 q45 :); have q52 := (Transfer.Prog.fits _ (fun ρ => K) (fun ρ => DFunLike.coe (ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2) _ (fixed K) _ q51
        (@Transfer.tr_std q41.stage Type K) :); (Transfer.doneBase q41.stage _ q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage Type G) q53 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
        (Rep.reidx q31 q35) q38) q55 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q31 q35) q57 :) :); (Transfer.discharge _ _ q10 _ _ q34 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 1) Type) q60 :) :);
        have q63 := (Rep.reidx (@Rep.reidx _ q10 _ A _ (@Rep.reidx _ q10 _ A _ (@Rep.reidx _ q10 _ A q8 q9 q14) q18) q22) q26 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run
        (q14.run (q18.run (q22.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q18) q22) q26) :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ (fun i => q8 (q14.run (q18.run (q22.run (q26.run i))))) q64 q63 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q17 _ (fun i => q19 (q22.run (q26.run i))) q65
        (@Rep.reidx _ S _ q17 _ (@Rep.reidx _ S _ q17 q19 q20 q22) q26) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q21 _ (fun i => q23 (q26.run i)) q66 (@Rep.reidx _ S _ q21 q23 q24 q26) :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q25 _ q27 q67 q28 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q68 :); have q103 := (fun (q70 : ShelfModel.Stage) =>
        have q101 := (fun (q71 : ShelfModel.Sample → Type) (q72 : Rep q70 S q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q71 (@Transfer.Prog.models_empty q70) q72 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q71 q73 q72 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q74 :); have q100 := (fun
        (q76 : Reidx q70) (q77 : (i : ShelfModel.Sample) → Matrix (q71 (q76.run i)) (q71 (q76.run i)) (MonoidAlgebra K G)) (q78 : Rep q76.stage B q77) => have q98 := (fun (q79 : Reidx q76.stage) (q80 : (i : ShelfModel.Sample) → q71 (q76.run
        (q79.run i))) (q81 : Rep q79.stage q17 q80) => have q96 := (fun (q82 : Reidx q79.stage) (q83 : (i : ShelfModel.Sample) → q71 (q76.run (q79.run (q82.run i)))) (q84 : Rep q82.stage q21 q83) => have q87 := (Rep.reidx (Rep.reidx
        (Rep.reidx q72 q76) q79) q82 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q71 (q76.run (q79.run (q82.run i)))) (@Transfer.Prog.models_empty q82.stage) q87 :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ B _ (fun i => q77 (q79.run (q82.run i))) q88 (@Rep.reidx _ q10 _ B _ (@Rep.reidx _ q10 _ B q77 q78 q79) q82) :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q17 _ (fun i => q80 (q82.run i)) q89 (Rep.reidx q81 q82) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q21 _ q83 q90 q84 :); have q94 := (fun
        (q85 : ShelfModel.Sample → G) (q86 : Rep q82.stage q25 q85) => have q92 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q25 _ q85 q91 q86 :); have q93 := (Transfer.Prog.fits _ (fun ρ => K) (fun ρ => DFunLike.coe
        (ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2) _ (fixed K) _ q92 (@Transfer.tr_std q82.stage Type K) :); (Transfer.doneBase q82.stage _ q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q82.stage Type G) q94 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q72 q76) q79) q96 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q72 q76) q98 :) :); (Transfer.discharge _ _ q10 _ _ q75 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q70 (Type 1) Type) q101 :) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ B _ (fun i => q15 (q18.run (q22.run (q26.run i)))) q64 (@Rep.reidx _ q10 _ B _
        (@Rep.reidx _ q10 _ B _ (@Rep.reidx _ q10 _ B q15 q16 q18) q22) q26) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q17 _ (fun i => q19 (q22.run (q26.run i))) q104 (@Rep.reidx _ S _ q17 _
        (@Rep.reidx _ S _ q17 q19 q20 q22) q26) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q21 _ (fun i => q23 (q26.run i)) q105 (@Rep.reidx _ S _ q21 q23 q24 q26) :); have q107 := (Transfer.Prog.models_push _
        (fun ρ => G) (fixed G) _ q25 _ q27 q106 q28 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q103) _ q107 :); (Transfer.tr_eq _ _ (coeff A q17 q21 q25) (coeff B q17 q21 q25) _ _ q69 q108 :) :);
        (@Transfer.tr_all q22.stage (fixed G) (fun i => G) (fun g => coeff A q17 q21 g = coeff B q17 q21 g) (fun i g => DFunLike.coe (q8 (q14.run (q18.run (q22.run i))) (q19 (q22.run i)) (q23 i)).coeff g = DFunLike.coe (q15 (q18.run
        (q22.run i)) (q19 (q22.run i)) (q23 i)).coeff g) (@Transfer.tr_std q22.stage Type G) q110 :) :); (Transfer.tr_all _ _ (fun j => ∀ (g : Hy G), coeff A q17 j g = coeff B q17 j g) (fun i j => ∀ (g : G), DFunLike.coe (q8 (q14.run
        (q18.run i)) (q19 i) j).coeff g = DFunLike.coe (q15 (q18.run i) (q19 i) j).coeff g) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q18) q112 :) :); have q115 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S)
        (g : Hy G), coeff A i j g = coeff B i j g) (fun i i_1 => ∀ (j : q2 (q7.run (q14.run i))) (g : G), DFunLike.coe (q8 (q14.run i) i_1 j).coeff g = DFunLike.coe (q15 i i_1 j).coeff g) (Rep.reidx (Rep.reidx q3 q7) q14) q114 :);
        have q116 := (Transfer.tr_arrow _ _ _ _ q115 (@Transfer.tr_eq _ q10 _ A B _ q15 (@Rep.reidx _ q10 _ A q8 q9 q14) q16) :); have q119 := (fun (q117 : ShelfModel.Sample) => @q0 (q2 (q7.run (q14.run q117))) (q8 (q14.run q117))
        (q15 q117) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q116 q119) :) :); (Transfer.discharge _ _ q10 _ _ q13 q121 :) :); (Transfer.discharge _ _ q10 _ _ q6 q122 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q123 :)
      exact Transfer.doneClose _ _ q125); clear S ext A B; intro S A B)
  intro h
  ext
  exact h ..

instance [HIdx S] [Group G] : Ring (Op S K G) :=
  show Ring (HMatrix S S (MonoidAlgebra K G)) from inferInstance

/-- Integral at all finite places. -/
def Integral (A : Op S K G) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (fun ρ => ∀ (i j : (delta% (delta% ρ.1).2)) (g : G), IsIntegral ℤ (DFunLike.coe ((delta% ρ.2) i j).coeff g)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A)

/-- Integral at one finite place. -/
def IntegralAt {p : Nat.Primes} (v : FinEmb K p) (A : Op S K G) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (fun ρ => ∀ (i j : (delta% (delta% ρ.1).2)) (g : G), ‖DFunLike.coe v (DFunLike.coe ((delta% ρ.2) i j).coeff g)‖ ≤ 1)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A)

/-- Log house bound. -/
def Bdd (A : Op S K G) (c : ℝˢ) : Prop :=
  Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : (delta% (delta% (delta% ρ.1).1).2)) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
    ((delta% (delta% ρ.1).2) i j).coeff g)‖ ≤ Real.exp (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) c)

/-- Least nonnegative log house bound. -/
def logHouse (A : Op S K G) : ℝˢ :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (fun ρ => ℝ) (fun ρ =>
    sInf {c | 0 ≤ c ∧ ∀ (i j : (delta% (delta% ρ.1).2)) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe ((delta% ρ.2) i j).coeff g)‖ ≤ Real.exp c}) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2)
    (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
         (MonoidAlgebra K G)) _ _ q5 :); have q13 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
         (opObj S K G) _ A _ q8 q10 q9 :); have q12 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fun ρ =>
         sInf {c | 0 ≤ c ∧ ∀ (i j : ρ.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.2 i j).coeff g)‖ ≤ Real.exp c}) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (fixed ℝ) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q11 (@Transfer.tr_std q7.stage Type ℝ) :);
         (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q14 :)
       exact Transfer.doneClose _ _ q16))

def cost (n : ℕˢ) (A : Op S K G) : ℝ := sts (A.logHouse / (n : ℝˢ))

/-- All gate coefficients supported on a given (standard) set. -/
def Supported (A : Op S K G) (s : Set G) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (fun ρ => ∀ (i j : (delta% (delta% ρ.1).2)) (g : G), DFunLike.coe ((delta% ρ.2) i j).coeff g ≠ 0 → g ∈ s) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A)

def FiniteSupport (A : Op S K G) : Prop := ∃ s : Set G, s.Finite ∧ A.Supported s

structure Good (n : ℕˢ) (A : Op S K G) : Prop where
  supp : A.FiniteSupport
  integral : A.Integral
  bound : A.logHouse ≼ (n : ℝˢ)

structure Local {p : Nat.Primes} (v : FinEmb K p) (A : Op S K G) : Prop where
  supp : A.FiniteSupport
  integral : A.IntegralAt v

def rename {G' : Type} (f : G → G') (A : Op S K G) : Op S K G' :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra K G')) (fun ρ => Matrix.map (delta% ρ.2)
    (MonoidAlgebra.mapDomain f)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty S) A) (opObj S K G') (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
         (MonoidAlgebra K G)) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
         (fun i => q2 (q7.run i)) q10 (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G')) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
         (MonoidAlgebra K G)) (opObj S K G) _ A _ q8 q10 q9 :); have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G')) (fun ρ =>
         Matrix.map ρ.2 (MonoidAlgebra.mapDomain f)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty S) A) (opObj S K G') (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q13 q12 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q15 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :)
       exact Transfer.doneClose _ _ q18))

variable [Group G]

/-- No gates. -/
def Pure (A : Op S K G) : Prop := A.Supported {1}

def ofMatrix (M : HMatrix S S K) : Op S K G :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) K) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra K G)) (fun ρ => Matrix.map (delta% ρ.2) (MonoidAlgebra.single 1))
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) K) (HMatrix S S K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) M) (opObj S K G) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q5 :);
         have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) K) (q9 : Rep q7.stage M q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
         (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) q10 (Rep.reidx q3 q7) :);
         have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 K) (HMatrix S S K) _ M _ q8 q10 q9 :);
         have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 K) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix.map ρ.2 (MonoidAlgebra.single 1)) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 K) (HMatrix S S K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) M) (opObj S K G) (fun i => ⟨⟨PUnit.unit, q2
         (q7.run i)⟩, q8 i⟩) q13 q12 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (HMatrix S S K) _ _ q6 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
       exact Transfer.doneClose _ _ q19))

def matrix (A : Op S K G) : HMatrix S S K :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) (fun ρ => Matrix.map (delta% ρ.2) fun a =>
    DFunLike.coe a.coeff 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty S) A) (HMatrix S S K) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
         (MonoidAlgebra K G)) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
         (fun i => q2 (q7.run i)) q10 (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
         (opObj S K G) _ A _ q8 q10 q9 :); have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.2 ρ.1.2 K) (fun ρ => Matrix.map ρ.2 fun a =>
         DFunLike.coe a.coeff 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A)
         (HMatrix S S K) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q13 q12 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q15 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :)
       exact Transfer.doneClose _ _ q18))

variable [HIdx S]

def rawRank (A : Op S K G) : ℕˢ :=
  @Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra K G)) (fun ρ => ℕ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype
    (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra K G)) => @Matrix.rank (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) K (delta% (delta% ρ.1).2) _ (Matrix.map (delta% ρ.2)
    fun a => DFunLike.coe a.coeff 1)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Fintype (delta% ρ.2)) (FintObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxFin) A) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3
       have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
         (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q8 :); have q17 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i)))
         (MonoidAlgebra K G)) (q12 : Rep q10.stage A q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
         (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
         Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) =>
         @Matrix.rank ρ.1.1.2 ρ.1.1.2 K ρ.1.2 _ (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1)) _ (fixed ℕ) _ q15 (@Transfer.tr_std q10.stage Type ℕ) :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _
         (opObj S K G) _ _ q9 q17 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q18 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :)
       exact Transfer.doneClose _ _ q22))

/-- Relative rank for pure operators (standard part). -/
def rank (A : Op S K G) : ℝ :=
  sts ((A.rawRank : ℝˢ) / hcard S)

def scalar (x : Hy K) : Op S K G :=
  @Transfer.Prog.read ((_ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) × K) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra K G)) (fun
    (ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) × K) => @Matrix.diagonal (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra K G) (delta% (delta% ρ.1).2) _ (fun x => MonoidAlgebra.single 1 (delta% ρ.2)))
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) (fun ρ => K) (fixed K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq (delta% ρ.2)) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) x) (opObj S K G) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3
       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
         (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q9 q6 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q9 (Rep.reidx q3 q4) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q12 :); have q15 := (fun (q7 : ShelfModel.Sample → K)
         (q8 : Rep q4.stage x q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q7 q10 q8 :); have q14 := (@Transfer.Prog.fits q4.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × K) (fun ρ =>
         Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × K) => @Matrix.diagonal ρ.1.1.2 (MonoidAlgebra K G) ρ.1.2 _ (fun x => MonoidAlgebra.single 1 ρ.2)) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => K) (fixed K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) x) (opObj S K G) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩, q7 i⟩) q11 q13 :); (Transfer.doneBase q4.stage _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q4.stage Type K) q15 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q19 :)
       exact Transfer.doneClose _ _ q21))

def gate (g : G) : Op S K G :=
  @Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra K G)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) =>
    @Matrix.diagonal (delta% (delta% ρ.1).2) (MonoidAlgebra K G) (delta% ρ.2) _ (fun x => MonoidAlgebra.single g 1)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq (delta% ρ.2)) (DecEqObj S)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) (opObj S K G) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3
       have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q12 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
         (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q7 q6 :);
         have q11 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) => @Matrix.diagonal ρ.1.2
         (MonoidAlgebra K G) ρ.2 _ (fun x => MonoidAlgebra.single g 1)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) (opObj S K G) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q10 q9 :); (Transfer.doneBase q4.stage _ q11 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q14 :)
       exact Transfer.doneClose _ _ q16))

def mask (f : IPred S) : Op S K G :=
  @Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → Prop)) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra K G)) (fun
    (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → Prop)) => @Matrix.diagonal (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra K G) (delta% (delta% ρ.1).2) _ (fun
    (i : (delta% (delta% (delta% ρ.1).1).2)) => @ite (MonoidAlgebra K G) ((delta% ρ.2) i) (Classical.propDecidable ((delta% ρ.2) i)) 1 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) (fun ρ =>
    (delta% (delta% ρ.1).2) → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq (delta% ρ.2)) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) f) (opObj S K G) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
         (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7 (@Transfer.tr_std q4.stage Type Prop) :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q19 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) → Prop) (q12 : Rep q10.stage f q11) =>
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
         (IPred S) _ f _ q11 q14 q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q3 q4) q10) :);
         have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q16 :); have q18 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Prop)) (fun ρ =>
         Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Prop)) => @Matrix.diagonal ρ.1.1.2 (MonoidAlgebra K G) ρ.1.2 _ (fun (i : ρ.1.1.2) => @ite (MonoidAlgebra K G)
         (ρ.2 i) (Classical.propDecidable (ρ.2 i)) 1 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2)
         (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) f) (opObj S K G) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩) q15 q17 :);
         (Transfer.doneBase q10.stage _ q18 :) :); (Transfer.discharge _ _ (IPred S) _ _ q9 q19 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2
         (@Transfer.Prog.models_empty q1) q3)) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
       exact Transfer.doneClose _ _ q24))

def Scalar (A : Op S K G) : Prop := ∃ x : Hy K, A = scalar x

def Rat (n : ℕˢ) (A : Op S K G) : Prop :=
  ∃ x : Hy K, x ≠ 0 ∧ Good n (scalar x : Op S K G) ∧ Good n (scalar x * A)

end Op
end OAI.NumberTheory.ShaFiniteness
