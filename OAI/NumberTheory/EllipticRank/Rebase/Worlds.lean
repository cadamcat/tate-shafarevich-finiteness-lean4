-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.TreeZero
public import OAI.NumberTheory.EllipticRank.Rebase.Count
public import OAI.NumberTheory.EllipticRank.Rebase.Budget
public import OAI.NumberTheory.EllipticRank.Down.Pencil

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Params
variable (z : Params) {p}

open Classical

set_option maxHeartbeats 4000000 in
theorem mul_assocL (a b c : z.localMat p) : a*b*c = a*(b*c) := by
  (suffices q0 : ∀ (fld : StationField) (kit : Kit fld.K) (L : Type) (T n : ℕ), 0 < n → ∀ (K0 : ℝ), 1 ≤ K0 → ∀ (hx : NumberField.IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L) {p : Nat.Primes} (capture : Finite L)
     (a b c : FinEmb fld.K p → Gal(fld.K/ℚ) → Matrix L L fld.K), let this := hx; let this := hf; let this := Fintype.ofFinite L; let this := he; a * b * c = a * (b * c) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      let q15 := GermKit.U.standard Type
      let q16 := z.L
      let q65 := NF.fin q5 p
      let q71 := NF.Gal q5
      have q114 := Settings.finite z.toSettings
      have q115 := @NF.instMulElArrMatOfHFinite_1._proof_2 q5 q65 q71 _ (Settings.finite z.toSettings) (a * b) c
      have q126 := @NF.instMulElArrMatOfHFinite_1._proof_2 q5 q65 q71 _ q114 a b
      let q127 := Arr q65 (Arr q71 (NF.mat q5 q16 q16))
      have q132 := @NF.instMulElArrMatOfHFinite_1._proof_2 q5 q65 q71 _ q114 a (b * c)
      have q133 := @NF.instMulElArrMatOfHFinite_1._proof_2 q5 q65 q71 _ q114 b c
      have q191 := fun (q1 : ShelfModel.Stage) => have q189 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q187 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q185 := (fun (q8 : Reidx q6.stage) (q9 : (i : ShelfModel.Sample) → Kit (q2 (q6.run (q8.run i))).K) (q10 : Rep q8.stage z.kit q9) => have q183 := (fun (q11 : Reidx q8.stage) (q12 : ∀ (i : ShelfModel.Sample), q9 (q11.run i) = q9
        (q11.run i)) => have q181 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q11.stage q16 q13) => have q179 := (fun (q17 : Reidx q11.stage) (q18 : ∀ (i : ShelfModel.Sample), q13 (q17.run i) = q13 (q17.run i)) =>
        have q41 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q11) q17 :); have q177 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q17.stage z.T q19) => have q175 := (fun (q21 : Reidx q17.stage)
        (q22 : ∀ (i : ShelfModel.Sample), q19 (q21.run i) = q19 (q21.run i)) => have q173 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q21.stage z.n q23) => have q171 := (fun (q25 : Reidx q21.stage) (q26 : ∀ (i : ShelfModel.Sample), q23
        (q25.run i) = q23 (q25.run i)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℕ 0) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q23 (q25.run i)) q27 (Rep.reidx q24 q25) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q28 :); have q47 := (Rep.reidx
        (Rep.reidx (Rep.reidx q14 q17) q21) q25 :); have q169 := (fun (q30 : Reidx q25.stage) (q31 : ∀ (i : ShelfModel.Sample), 0 < q23 (q25.run (q30.run i))) => have q42 := (Rep.reidx (Rep.reidx (Rep.reidx q41 q21) q25) q30 :);
        have q167 := (fun (q32 : ShelfModel.Sample → ℝ) (q33 : Rep q30.stage z.K0 q32) => have q165 := (fun (q34 : Reidx q30.stage) (q35 : ∀ (i : ShelfModel.Sample), q32 (q34.run i) = q32 (q34.run i)) =>
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std q34.stage ℝ 1) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.K0 _
        (fun i => q32 (q34.run i)) q36 (Rep.reidx q33 q34) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q163 := (fun (q39 : Reidx q34.stage) (q40 : ∀ (i : ShelfModel.Sample), 1 ≤ q32 (q34.run
        (q39.run i))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run i))))))))))
        (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q42 q34) q39) :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => NumberField.IsTotallyComplex ρ.2.K) _ _ q43 :); have q48 := (Rep.reidx (Rep.reidx
        (Rep.reidx q47 q30) q34) q39 :); have q161 := (fun (q45 : Reidx q39.stage) (q46 : ∀ (i : ShelfModel.Sample), NumberField.IsTotallyComplex (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run i))))))))))).K) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run i)))))))) (@Transfer.Prog.models_empty q45.stage)
        (Rep.reidx q48 q45) :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q49 :); have q159 := (fun (q51 : Reidx q45.stage) (q52 : ∀ (i : ShelfModel.Sample), Finite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run i)))))))))) => have q157 := (fun (q53 : Reidx q51.stage) (q54 : ∀ (i : ShelfModel.Sample), Nonempty (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run i))))))))))) =>
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run i)))))))))) (@Transfer.Prog.models_empty q53.stage)
        (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51) q53) :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q57 :); have q155 := (fun (q55 : ShelfModel.Sample → Nat.Primes)
        (q56 : Rep q53.stage p q55) => have q153 := (fun (q59 : Reidx q53.stage) (q60 : ∀ (i : ShelfModel.Sample), Finite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))) =>
        have q61 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q42 q34) q39) q45) q51) q53) q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _
        (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))))) (@Transfer.Prog.models_empty q59.stage) q61 :); have q63 := (Transfer.Prog.models_push _
        (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q55 (q59.run i)) q62 (Rep.reidx q56 q59) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q63 :); have q66 := (Transfer.Prog.models_push _
        (fun ρ => Type) q15 _ q65 _ (fun i => FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))))).K (q55 (q59.run i)))
        (@Transfer.Prog.models_empty q59.stage) q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q59.run i))))))))))) (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51) q53) q59) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i))))))))))) q67 (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _
        (Rep.reidx q48 q45) q51) q53) q59) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q59.run i)))))))))))))) q68 q61 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q71 _ (fun i => Gal((q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q59.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q62) :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (mat z) _ (fun i => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i))))))))))) (q13 (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))))).K) q72 q70 :);
        have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (branch z) _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))))).K) q66 q74 :);
        have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q75 :); have q151 := (fun (q77 : Reidx q59.stage) (q78 : (i : ShelfModel.Sample) → FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i))))))))))))))).K (q55 (q59.run (q77.run i))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run i))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q59.run (q77.run i)))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i))))))))))))))).K) (q79 : Rep q77.stage a q78) =>
        have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))))))
        (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ q4 _ _ _ q61 q77) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q55 (q59.run (q77.run i))) q80 (Rep.reidx
        (Rep.reidx q56 q59) q77) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q65 _ (fun i => FinEmb (q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i))))))))))))))).K (q55 (q59.run (q77.run i)))) (@Transfer.Prog.models_empty q77.stage) q82 :); have q84 := (Rep.reidx
        (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51) q53) q59) q77 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))) (@Transfer.Prog.models_empty q77.stage) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))) q85 q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i))))))))))))))) q86 (@Rep.reidx _ q4 _ _ _ q61 q77) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q71 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q59.run (q77.run i))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q77.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q80) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (mat z) _ (fun i => Matrix (q13 (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))) (q2
        (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i))))))))))))))).K) q89 q88 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q90 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (branch z) _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run i))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q59.run (q77.run i)))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i))))))))))))))).K) q83 q91 :);
        have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q92 :); have q149 := (fun (q94 : Reidx q77.stage) (q95 : (i : ShelfModel.Sample) → FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i)))))))))))))))).K (q55 (q59.run (q77.run (q94.run i)))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q59.run (q77.run (q94.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (q13 (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run
        (q94.run i)))))))))))))))).K) (q96 : Rep q94.stage b q95) => have q97 := (Rep.reidx (Rep.reidx (Rep.reidx q56 q59) q77) q94 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i)))))))))))))))) (@Transfer.Prog.models_empty q94.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q61 q77) q94) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q55 (q59.run (q77.run (q94.run i)))) q98 q97 :); have q100 := (Transfer.Prog.rep_readType _
        (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q65 _ (fun i => FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q59.run (q77.run (q94.run i)))))))))))))))).K (q55 (q59.run (q77.run (q94.run i))))) (@Transfer.Prog.models_empty q94.stage) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (@Transfer.Prog.models_empty q94.stage) (@Rep.reidx _ q15 _ _ _ q84 q94) :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) q102
        (Rep.reidx q84 q94) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run (q94.run i)))))))))))))))) q103 (Rep.reidx (@Rep.reidx _ q4 _ _ _ q61 q77) q94) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q104 :); have q106 := (Transfer.Prog.models_push _
        (fun ρ => Type) q15 _ q71 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i)))))))))))))))).K/ℚ))
        (@Transfer.Prog.models_empty q94.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q98) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (mat z) _ (fun i => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i)))))))))))))))).K) q106 q105 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q107 :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (branch z) _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run
        (q94.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run
        (q94.run i)))))))))))))))).K) q101 q108 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q109 :); have q147 := (fun (q111 : Reidx q94.stage) (q112 : (i : ShelfModel.Sample) → FinEmb (q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (q113 : Rep q111.stage c q112) => have q117 := (fun (q116 : ShelfModel.Sample) => q60
        (q77.run (q94.run (q111.run q116))) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))) (@Transfer.Prog.models_empty q111.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (@Rep.reidx _ q4 _ _ _ q61 q77) q94) q111) :); have q119 := (Transfer.Prog.models_push _
        (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q55 (q59.run (q77.run (q94.run (q111.run i))))) q118 (Rep.reidx q97 q111) :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q119 :);
        have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q65 _ (fun i => FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i)))))) (@Transfer.Prog.models_empty q111.stage) q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q71 _ (fun i => Gal((q2 (q6.run
        (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ)) q121 (@Transfer.Prog.rep_readType _ _ _ _ _ q118) :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) q122
        (@Rep.reidx _ q15 _ _ _ (Rep.reidx q84 q94) q111) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))) q123 (@Rep.reidx _ q4 _ _ _ (Rep.reidx (@Rep.reidx _ q4 _ _ _ q61 q77) q94) q111) :); have q125 := (@Transfer.Prog.models_assumeProof q111.stage
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q15 Transfer.Prog.empty q65) q71) q16) q5) q114 (fun i =>
        ⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run
        (q111.run i)))))⟩, Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ)⟩, q13 (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))⟩, q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run (q94.run (q111.run i))))))))))))))))⟩) q117 q124 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q127 _ a _ (fun i => q78 (q94.run (q111.run i))) q125
        (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q78 q79 q94) q111) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q127 _ b _ (fun i => q95 (q111.run i)) q128
        (Rep.reidx q96 q111) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q127 _ (a * b) _ (fun (i : ShelfModel.Sample) => @HMul.hMul (FinEmb (q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K) (@instHMul (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run
        (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (@Pi.instMul
        (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))))
        (fun a => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (fun (x136 : FinEmb (q2 (q6.run
        (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i)))))) => @Pi.instMul (Gal((q2
        (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ)) (fun a => Matrix (q13 (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (fun (x137 : Gal((q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q13 (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) ((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run (q94.run (q111.run i))))))))))))))))).K) (Fintype.ofFinite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))) _ _)))) (q78 (q94.run
        (q111.run i))) (q95 (q111.run i))) q125 (Transfer.Prog.rep_read _ _ _ _ _ q126 _ q129) :); have q131 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q127 _ c _ q112 q130 q113 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ q133 _ (@Transfer.Prog.models_push _ _ _ q127 _ c _ q112
        (@Transfer.Prog.models_push _ _ _ q127 _ b _ _ q125 (Rep.reidx q96 q111)) q113) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q127 _ (b * c) _ (fun
        (i : ShelfModel.Sample) => @HMul.hMul (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run
        (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (FinEmb (q2 (q6.run
        (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (@instHMul (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run (q94.run (q111.run i))))))))))))))))).K) (@Pi.instMul (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i)))))) (fun a => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K) (fun (x141 : FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55
        (q59.run (q77.run (q94.run (q111.run i)))))) => @Pi.instMul (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K/ℚ)) (fun a => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run
        (q94.run (q111.run i))))))))))))))))).K) (fun (x142 : Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ)) =>
        @Matrix.instMulOfFintypeOfAddCommMonoid (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) ((q2 (q6.run (q8.run (q11.run (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (Fintype.ofFinite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q59.run (q77.run (q94.run (q111.run i))))))))))))))) _ _)))) (q95 (q111.run i)) (q112 i)) q128 q134 :); have q136 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q115 _ q131)
        (Transfer.Prog.rep_read _ _ _ _ _ q132 _ q135) :); have q145 : (∀ (q137 : ShelfModel.Sample), let this := q46 (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run q137)))))); let this := q52 (q53.run (q59.run (q77.run (q94.run
                                                             (q111.run q137))))); let this := Fintype.ofFinite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
                                                             (q111.run q137)))))))))))))); let this := q54 (q59.run (q77.run (q94.run (q111.run q137)))); q78 (q94.run (q111.run q137)) * q95 (q111.run q137) * q112 q137 = q78 (q94.run
                                                             (q111.run q137)) * (q95 (q111.run q137) * q112 q137)) := (fun (q137 : ShelfModel.Sample) => let q138 := (q59.run (q77.run (q94.run (q111.run q137))) :);
        let q139 := (q53.run q138 :); let q140 := (q51.run q139 :); let q141 := (q45.run q140 :); let q142 := (q34.run (q39.run q141) :); let q143 := (q21.run (q25.run (q30.run q142)) :); (@q0 _ (q9 (q11.run (q17.run q143))) _ (q19 q143) _
        (q31 q142) _ (q40 q141) (q46 q140) (q52 q139) (q54 q138) (q55 q138) (q60 (q77.run (q94.run (q111.run q137)))) (q78 (q94.run (q111.run q137))) (q95 (q111.run q137)) (q112 q137) :) :); (Transfer.doneBase q111.stage _
        (Transfer.finish _ _ q136 q145) :) :); (Transfer.discharge _ _ (localMat z p) _ _ q110 q147 :) :); (Transfer.discharge _ _ (localMat z p) _ _ q93 q149 :) :); (Transfer.discharge _ _ (localMat z p) _ _ q76 q151 :) :);
        (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ (Transfer.tr_fact (IsHFinite q16) _ q58) q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53.stage Type Nat.Primes) q155 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ q16 _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51)) q157 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _
        (Transfer.tr_fact (IsHFinite q16) _ q50) q159 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q44 q161 :) :); (Transfer.dischargeProof _ _ _ (@And.left _ _ (@Ambient.bound_K0 _)) _ q38 q163 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q33 q33) q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30.stage Type ℝ) q167 :) :); (Transfer.dischargeProof _ _ _
        (Settings.n_pos z.toSettings) _ q29 q169 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q24 q24) q171 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type ℕ) q173 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q20 q20) q175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type ℕ) q177 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q14 q14) q179 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage (Type 1) Type) q181 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q9 q9 q10 q10) q183 :) :);
        (Transfer.discharge _ _ (NF.kits q5) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q6))) q185 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q187 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q189 :)
      exact Transfer.doneClose _ _ q191); clear p mul_assocL a b c; intro fld kit L T n hn K0 hK _ _ _ p capture a b c _ _ _ _); exact mul_assoc ..

set_option maxHeartbeats 4000000 in
theorem mul_addL (a b c : z.localMat p) : a*(b+c) = a*b+a*c := by
  (suffices q0 : ∀ (fld : StationField) (kit : Kit fld.K) (L : Type) (T n : ℕ), 0 < n → ∀ (K0 : ℝ), 1 ≤ K0 → ∀ (hx : NumberField.IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L) {p : Nat.Primes} (capture : Finite L)
     (a b c : FinEmb fld.K p → Gal(fld.K/ℚ) → Matrix L L fld.K), let this := hx; let this := hf; let this := Fintype.ofFinite L; let this := he; a * (b + c) = a * b + a * c from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      let q15 := GermKit.U.standard Type
      let q16 := z.L
      let q65 := NF.fin q5 p
      let q71 := NF.Gal q5
      have q114 := @NF.instMulElArrMatOfHFinite_1._proof_2 q5 q65 q71 _ (Settings.finite z.toSettings) a (b + c)
      let q125 := Arr q65 (Arr q71 (NF.mat q5 q16 q16))
      have q129 := Settings.finite z.toSettings
      have q130 := NF.instAddElArrMat_1._proof_1 q5 q65 q71 q16 (a * b) (a * c)
      have q131 := @NF.instMulElArrMatOfHFinite_1._proof_2 q5 q65 q71 _ q129 a b
      have q134 := @NF.instMulElArrMatOfHFinite_1._proof_2 q5 q65 q71 _ q129 a c
      have q192 := fun (q1 : ShelfModel.Stage) => have q190 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q188 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q186 := (fun (q8 : Reidx q6.stage) (q9 : (i : ShelfModel.Sample) → Kit (q2 (q6.run (q8.run i))).K) (q10 : Rep q8.stage z.kit q9) => have q184 := (fun (q11 : Reidx q8.stage) (q12 : ∀ (i : ShelfModel.Sample), q9 (q11.run i) = q9
        (q11.run i)) => have q182 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q11.stage q16 q13) => have q180 := (fun (q17 : Reidx q11.stage) (q18 : ∀ (i : ShelfModel.Sample), q13 (q17.run i) = q13 (q17.run i)) =>
        have q41 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q11) q17 :); have q178 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q17.stage z.T q19) => have q176 := (fun (q21 : Reidx q17.stage)
        (q22 : ∀ (i : ShelfModel.Sample), q19 (q21.run i) = q19 (q21.run i)) => have q174 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q21.stage z.n q23) => have q172 := (fun (q25 : Reidx q21.stage) (q26 : ∀ (i : ShelfModel.Sample), q23
        (q25.run i) = q23 (q25.run i)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℕ 0) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q23 (q25.run i)) q27 (Rep.reidx q24 q25) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q28 :); have q47 := (Rep.reidx
        (Rep.reidx (Rep.reidx q14 q17) q21) q25 :); have q170 := (fun (q30 : Reidx q25.stage) (q31 : ∀ (i : ShelfModel.Sample), 0 < q23 (q25.run (q30.run i))) => have q42 := (Rep.reidx (Rep.reidx (Rep.reidx q41 q21) q25) q30 :);
        have q168 := (fun (q32 : ShelfModel.Sample → ℝ) (q33 : Rep q30.stage z.K0 q32) => have q166 := (fun (q34 : Reidx q30.stage) (q35 : ∀ (i : ShelfModel.Sample), q32 (q34.run i) = q32 (q34.run i)) =>
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std q34.stage ℝ 1) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.K0 _
        (fun i => q32 (q34.run i)) q36 (Rep.reidx q33 q34) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q164 := (fun (q39 : Reidx q34.stage) (q40 : ∀ (i : ShelfModel.Sample), 1 ≤ q32 (q34.run
        (q39.run i))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run i))))))))))
        (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q42 q34) q39) :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => NumberField.IsTotallyComplex ρ.2.K) _ _ q43 :); have q48 := (Rep.reidx (Rep.reidx
        (Rep.reidx q47 q30) q34) q39 :); have q162 := (fun (q45 : Reidx q39.stage) (q46 : ∀ (i : ShelfModel.Sample), NumberField.IsTotallyComplex (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run i))))))))))).K) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run i)))))))) (@Transfer.Prog.models_empty q45.stage)
        (Rep.reidx q48 q45) :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q49 :); have q160 := (fun (q51 : Reidx q45.stage) (q52 : ∀ (i : ShelfModel.Sample), Finite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run i)))))))))) => have q158 := (fun (q53 : Reidx q51.stage) (q54 : ∀ (i : ShelfModel.Sample), Nonempty (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run i))))))))))) =>
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run i)))))))))) (@Transfer.Prog.models_empty q53.stage)
        (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51) q53) :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q57 :); have q156 := (fun (q55 : ShelfModel.Sample → Nat.Primes)
        (q56 : Rep q53.stage p q55) => have q154 := (fun (q59 : Reidx q53.stage) (q60 : ∀ (i : ShelfModel.Sample), Finite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))) =>
        have q61 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q42 q34) q39) q45) q51) q53) q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _
        (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))))) (@Transfer.Prog.models_empty q59.stage) q61 :); have q63 := (Transfer.Prog.models_push _
        (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q55 (q59.run i)) q62 (Rep.reidx q56 q59) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q63 :); have q66 := (Transfer.Prog.models_push _
        (fun ρ => Type) q15 _ q65 _ (fun i => FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))))).K (q55 (q59.run i)))
        (@Transfer.Prog.models_empty q59.stage) q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q59.run i))))))))))) (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51) q53) q59) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i))))))))))) q67 (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _
        (Rep.reidx q48 q45) q51) q53) q59) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q59.run i)))))))))))))) q68 q61 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q71 _ (fun i => Gal((q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q59.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q62) :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (mat z) _ (fun i => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i))))))))))) (q13 (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))))).K) q72 q70 :);
        have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (branch z) _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run i)))))))))))))).K) q66 q74 :);
        have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q75 :); have q152 := (fun (q77 : Reidx q59.stage) (q78 : (i : ShelfModel.Sample) → FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i))))))))))))))).K (q55 (q59.run (q77.run i))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run i))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q59.run (q77.run i)))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i))))))))))))))).K) (q79 : Rep q77.stage a q78) =>
        have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))))))
        (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ q4 _ _ _ q61 q77) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q55 (q59.run (q77.run i))) q80 (Rep.reidx
        (Rep.reidx q56 q59) q77) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q65 _ (fun i => FinEmb (q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i))))))))))))))).K (q55 (q59.run (q77.run i)))) (@Transfer.Prog.models_empty q77.stage) q82 :); have q84 := (Rep.reidx
        (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51) q53) q59) q77 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))) (@Transfer.Prog.models_empty q77.stage) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))) q85 q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i))))))))))))))) q86 (@Rep.reidx _ q4 _ _ _ q61 q77) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q71 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q59.run (q77.run i))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q77.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q80) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (mat z) _ (fun i => Matrix (q13 (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))) (q2
        (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i))))))))))))))).K) q89 q88 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q90 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (branch z) _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run i))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i)))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q59.run (q77.run i)))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run i))))))))))))))).K) q83 q91 :);
        have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q92 :); have q150 := (fun (q94 : Reidx q77.stage) (q95 : (i : ShelfModel.Sample) → FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i)))))))))))))))).K (q55 (q59.run (q77.run (q94.run i)))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q59.run (q77.run (q94.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (q13 (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run
        (q94.run i)))))))))))))))).K) (q96 : Rep q94.stage b q95) => have q97 := (Rep.reidx (Rep.reidx (Rep.reidx q56 q59) q77) q94 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i)))))))))))))))) (@Transfer.Prog.models_empty q94.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q61 q77) q94) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q55 (q59.run (q77.run (q94.run i)))) q98 q97 :); have q100 := (Transfer.Prog.rep_readType _
        (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q65 _ (fun i => FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q59.run (q77.run (q94.run i)))))))))))))))).K (q55 (q59.run (q77.run (q94.run i))))) (@Transfer.Prog.models_empty q94.stage) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (@Transfer.Prog.models_empty q94.stage) (@Rep.reidx _ q15 _ _ _ q84 q94) :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) q102
        (Rep.reidx q84 q94) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run (q94.run i)))))))))))))))) q103 (Rep.reidx (@Rep.reidx _ q4 _ _ _ q61 q77) q94) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q104 :); have q106 := (Transfer.Prog.models_push _
        (fun ρ => Type) q15 _ q71 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i)))))))))))))))).K/ℚ))
        (@Transfer.Prog.models_empty q94.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q98) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (mat z) _ (fun i => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i)))))))))))))))).K) q106 q105 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q107 :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (branch z) _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run
        (q94.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run
        (q94.run i)))))))))))))))).K) q101 q108 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q109 :); have q148 := (fun (q111 : Reidx q94.stage) (q112 : (i : ShelfModel.Sample) → FinEmb (q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (q113 : Rep q111.stage c q112) => have q116 := (fun (q115 : ShelfModel.Sample) => q60
        (q77.run (q94.run (q111.run q115))) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))) (@Transfer.Prog.models_empty q111.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (@Rep.reidx _ q4 _ _ _ q61 q77) q94) q111) :); have q118 := (Transfer.Prog.models_push _
        (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q55 (q59.run (q77.run (q94.run (q111.run i))))) q117 (Rep.reidx q97 q111) :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q118 :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q65 _ (fun i => FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i)))))) (@Transfer.Prog.models_empty q111.stage) q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q71 _ (fun i => Gal((q2 (q6.run
        (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ)) q120 (@Transfer.Prog.rep_readType _ _ _ _ _ q117) :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) q121
        (@Rep.reidx _ q15 _ _ _ (Rep.reidx q84 q94) q111) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))) q122 (@Rep.reidx _ q4 _ _ _ (Rep.reidx (@Rep.reidx _ q4 _ _ _ q61 q77) q94) q111) :); have q124 := (@Transfer.Prog.models_assumeProof q111.stage
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q15 Transfer.Prog.empty q65) q71) q16) q5)
        (Settings.finite z.toSettings) (fun i => ⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K
        (q55 (q59.run (q77.run (q94.run (q111.run i)))))⟩, Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ)⟩, q13
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))⟩, q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))⟩) q116 q123 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q125 _ a _ (fun i => q78 (q94.run
        (q111.run i))) q124 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q78 q79 q94) q111) :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElArrMat_1._proof_1 q5 q65 q71 q16 b c) _
        (@Transfer.Prog.models_push _ _ _ q125 _ c _ q112 (@Transfer.Prog.models_push _ _ _ q125 _ b _ _ q123 (@Rep.reidx _ _ _ b q95 q96 q111)) q113) :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q125 _ (b + c) _ (fun i => q95 (q111.run i) + q112 i) q126 q127 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ q131 _
        (@Transfer.Prog.models_push _ _ _ q125 _ b _ _ q126 (@Rep.reidx _ _ _ b q95 q96 q111)) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q125 _ (a * b) _ (fun
        (i : ShelfModel.Sample) => @HMul.hMul (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run
        (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (FinEmb (q2 (q6.run
        (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (@instHMul (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run
        (q77.run (q94.run (q111.run i))))))))))))))))).K) (@Pi.instMul (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i)))))) (fun a => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K) (fun (x139 : FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55
        (q59.run (q77.run (q94.run (q111.run i)))))) => @Pi.instMul (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K/ℚ)) (fun a => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run
        (q94.run (q111.run i))))))))))))))))).K) (fun (x140 : Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ)) =>
        @Matrix.instMulOfFintypeOfAddCommMonoid (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) ((q2 (q6.run (q8.run (q11.run (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (Fintype.ofFinite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q59.run (q77.run (q94.run (q111.run i))))))))))))))) _ _)))) (q78 (q94.run (q111.run i))) (q95 (q111.run i))) q123 q132 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ q134 _
        (@Transfer.Prog.models_push _ _ _ q125 _ c _ q112 q126 q113) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q125 _ (a * c) _ (fun (i : ShelfModel.Sample) =>
        @HMul.hMul (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run
        (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (FinEmb (q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (@instHMul (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K (q55 (q59.run (q77.run (q94.run (q111.run i))))) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K) (@Pi.instMul (FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55
        (q59.run (q77.run (q94.run (q111.run i)))))) (fun a => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K) (fun (x142 : FinEmb (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K (q55
        (q59.run (q77.run (q94.run (q111.run i)))))) => @Pi.instMul (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
        (q111.run i))))))))))))))))).K/ℚ)) (fun a => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run
        (q94.run (q111.run i))))))))))))))))).K) (fun (x143 : Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K/ℚ)) =>
        @Matrix.instMulOfFintypeOfAddCommMonoid (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i)))))))))))))) ((q2 (q6.run (q8.run (q11.run (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run i))))))))))))))))).K) (Fintype.ofFinite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q59.run (q77.run (q94.run (q111.run i))))))))))))))) _ _)))) (q78 (q94.run (q111.run i))) (q112 i)) q133 q135 :); have q137 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q114 _ q128)
        (Transfer.Prog.rep_read _ _ _ _ _ q130 _ q136) :); have q146 : (∀ (q138 : ShelfModel.Sample), let this := q46 (q51.run (q53.run (q59.run (q77.run (q94.run (q111.run q138)))))); let this := q52 (q53.run (q59.run (q77.run (q94.run
                                                             (q111.run q138))))); let this := Fintype.ofFinite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q59.run (q77.run (q94.run
                                                             (q111.run q138)))))))))))))); let this := q54 (q59.run (q77.run (q94.run (q111.run q138)))); q78 (q94.run (q111.run q138)) * (q95 (q111.run q138) + q112 q138) = q78 (q94.run
                                                             (q111.run q138)) * q95 (q111.run q138) + q78 (q94.run (q111.run q138)) * q112 q138) := (fun (q138 : ShelfModel.Sample) => let q139 := (q59.run (q77.run (q94.run
        (q111.run q138))) :); let q140 := (q53.run q139 :); let q141 := (q51.run q140 :); let q142 := (q45.run q141 :); let q143 := (q34.run (q39.run q142) :); let q144 := (q21.run (q25.run (q30.run q143)) :); (@q0 _ (q9 (q11.run
        (q17.run q144))) _ (q19 q144) _ (q31 q143) _ (q40 q142) (q46 q141) (q52 q140) (q54 q139) (q55 q139) (q60 (q77.run (q94.run (q111.run q138)))) (q78 (q94.run (q111.run q138))) (q95 (q111.run q138)) (q112 q138) :) :);
        (Transfer.doneBase q111.stage _ (Transfer.finish _ _ q137 q146) :) :); (Transfer.discharge _ _ (localMat z p) _ _ q110 q148 :) :); (Transfer.discharge _ _ (localMat z p) _ _ q93 q150 :) :); (Transfer.discharge _ _
        (localMat z p) _ _ q76 q152 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ (Transfer.tr_fact (IsHFinite q16) _ q58) q154 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q53.stage Type Nat.Primes) q156 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ q16 _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51)) q158 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite q16) _ q50) q160 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q44 q162 :) :); (Transfer.dischargeProof _ _ _
        (@And.left _ _ (@Ambient.bound_K0 _)) _ q38 q164 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q33 q33) q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30.stage Type ℝ) q168 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q29 q170 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q24 q24) q172 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q21.stage Type ℕ) q174 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q20 q20) q176 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type ℕ) q178 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q14 q14) q180 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage (Type 1) Type) q182 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q9 q9 q10 q10) q184 :) :); (Transfer.discharge _ _ (NF.kits q5) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ _ q2 q3 q6))) q186 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q188 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q190 :)
      exact Transfer.doneClose _ _ q192); clear p mul_addL a b c; intro fld kit L T n hn K0 hK _ _ _ p capture a b c _ _ _ _); exact mul_add ..

end Params

open OAI.NumberTheory.RankCircuits.HX.Obj Arbor

namespace Plates
variable (z : Plates true) [Rooted z]

/-- Action of local matrix after paying separation. -/
def cleared (s p) (a : z.localMat p) :=
  z.air.fly₂ s p (z.vertical p (z.powMat p (z.sepBill s p)) * a)

set_option maxRecDepth 100000 in
theorem legal_cleared : Legal z.cleared := by unfold cleared; (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1
                                                                        let q6 := internalSpace Dyn
                                                                        let q14 := z.toParams
                                                                        let q21 := q14.toSettings
                                                                        let q22 := q14.k
                                                                        let q23 := NF.Gal q22
                                                                        let q29 := fun (ρ : PUnit.{1}) => StationField
                                                                        let q30 := Transfer.Prog.push PUnit.{1} q29 (fixed StationField) Transfer.Prog.empty q22
                                                                        let q32 := fun (ρ : Sigma q29) => Nat.Primes
                                                                        let q38 := q21.L
                                                                        let q47 := Transfer.Prog.push PUnit.{1} q29 (fixed StationField) Transfer.Prog.empty q22
                                                                        have q54 := NSA.instAllLegalEl (fixed (Option ((_ : Sigma q29) × Type)))
                                                                        have q64 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : Sigma q29) × Type) × Type)))
                                                                        let q70 := q21.n
                                                                        have q77 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                                        let q97 := fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) =>
                                                                          ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K
                                                                        have q102 := Settings.finite q21
                                                                        let q105 := Space.hom q6 (Chassis.H z.toChassis).zoneSpace
                                                                        exact fun (q1 : Probe) => have q107 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) => have q104 := (fun
                                                                          (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : Plot q9) => have q101 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                          (Arr q11.obj q7.obj)) (q13 : (j : NSA.Obj.El q11.obj) → NSA.Obj.El (Params.localMat q14 (q9 (ieval q12 j)))) (q15 : Plot q13) => have q16 := (Plot.app
                                                                          (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :); have q18 := (Plot.app
                                                                          (@Air.legal_fly₂ z (air z) q11) (Plot.app (Plot.asLegal q5 q11) q17) :); have q19 := (Plot.app q18 (Plot.app (Plot.asLegal q10 q11) q16) :); have q25 := (fun
                                                                          (q20 : NSA.Obj.El q11.obj) => @NF.instMulElArrMatOfHFinite_1._proof_2 q22 (NF.fin q22 (q9 (ieval q12 q20))) q23 _ (Settings.finite q21) (Params.vertical q14 (q9
                                                                          (ieval q12 q20)) (Params.powMat q14 (q9 (ieval q12 q20)) (hnatCast (Params.sepBill q14 (q4 (ieval q8 (ieval q12 q20))) (q9 (ieval q12 q20)))))) (q13 q20) :);
                                                                          have q27 := (fun (q26 : NSA.Obj.El q11.obj) => Settings.finite q21 :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                          (Option Unit))) Transfer.Prog.empty q11 :); have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q29)))) q30 q11 :);
                                                                          have q33 := (Transfer.Prog.plot_push _ q32 q31 (Plot.app (Plot.asLegal q10 q11) q16) :); have q34 := (Transfer.Prog.plot_readType _ (fun ρ =>
                                                                          FinEmb ρ.1.2.K ρ.2) q33 :); have q35 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => NF.fin q22 (q9 (ieval q12 i))) q28 q34 :);
                                                                          have q36 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q23 q11 :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => Type) q35 q36 :);
                                                                          have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q38 q11 :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => Type) q37 q39 :);
                                                                          have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed StationField)) q22 q11 :); have q42 := (Transfer.Prog.plot_push _ (fun ρ => StationField) q40 q41 :);
                                                                          have q43 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.1.2) _ _ q27 q42 :); have q46 := (fun (q44 : NSA.Obj.El q11.obj) => Params.atPrime._proof_1 q14
                                                                          (q9 (ieval q12 q44)) (Params.vert q14 (Params.powMat q14 (q9 (ieval q12 q44)) (hnatCast (Params.sepBill q14 (q4 (ieval q8 (ieval q12 q44))) (q9
                                                                          (ieval q12 q44)))))) :); have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q29)))) q47 q11 :); have q49 := (Transfer.Prog.plot_push _ q32 q48
                                                                          (Plot.app (Plot.asLegal q10 q11) q16) :); have q50 := (Transfer.Prog.plot_push _ (fun ρ => Type) q49 q39 :); have q53 := (fun (q51 : NSA.Obj.El q11.obj) =>
                                                                          Params.vert._proof_1 q14 (Params.powMat q14 (q9 (ieval q12 q51)) (hnatCast (Params.sepBill q14 (q4 (ieval q8 (ieval q12 q51))) (q9 (ieval q12 q51))))) :);
                                                                          have q55 := (@legal_auto _ _ _ q54 (Transfer.Prog.push (Sigma q29) (fun ρ => Type) (GermKit.U.standard Type) q47 q38) q11 :); have q62 := (fun
                                                                          (q60 : NSA.Obj.El q11.obj) => Params.powMat._proof_1 q14 (q9 (ieval q12 q60)) (hnatCast (Params.sepBill q14 (q4 (ieval q8 (ieval q12 q60))) (q9 (ieval q12 q60)))) :);
                                                                          have q63 : (∀ (q56 : NSA.Obj.El q11.obj), Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : Sigma q29) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)
                                                                            (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : Sigma q29) × Type) × Type) × ρ.1.1.2.K) (fun ρ =>
                                                                            Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (NF.mat q22 q38 q38) (Transfer.Prog.push ((_ : (_ : Sigma q29) × Type) × Type) (fun ρ => ρ.1.1.2.K) (NF.K q22) (Transfer.Prog.push
                                                                            ((_ : Sigma q29) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push (Sigma q29) (fun ρ => Type) (GermKit.U.standard Type)
                                                                            (Transfer.Prog.push PUnit.{1} q29 (fixed StationField) Transfer.Prog.empty q22) q38) q38) (Transfer.Prog.read ((_ : Sigma q32) × ℤ) (fun ρ => ρ.fst.fst.snd.K)
                                                                            (fun ρ => Nat.cast ρ.fst.snd.val ^ ρ.snd) (Transfer.Prog.push (Sigma q32) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push (Sigma q29) q32 hPrimes q47 (q9
                                                                            (ieval q12 q56))) (hnatCast (Params.sepBill q14 (q4 (ieval q8 (ieval q12 q56))) (q9 (ieval q12 q56))))) (NF.K q22) (q62 q56))) 1) (NF.mat q22 q38 q38)) := (fun
                                                                          (q56 : NSA.Obj.El q11.obj) => let q57 : (Hy ℤ) := hnatCast (Params.sepBill q14 (q4 (ieval q8 (ieval q12 q56))) (q9 (ieval q12 q56)));
                                                                          have q58 := (Params.powMat._proof_1 q14 (q9 (ieval q12 q56)) q57 :); (NF.instSMulElKMat._proof_1 q22 q38 q38 (Transfer.Prog.read ((_ : Sigma q32) × ℤ) (fun ρ =>
                                                                          ρ.1.1.2.K) (fun ρ => Nat.cast ρ.1.2.val ^ ρ.2) (Transfer.Prog.push (Sigma q32) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push (Sigma q29) q32 hPrimes q47 (q9
                                                                          (ieval q12 q56))) q57) (NF.K q22) q58 :) 1 :) :); have q65 := (@legal_auto _ _ _ q64 (Transfer.Prog.push ((_ : Sigma q29) × Type) (fun ρ => Type)
                                                                          (GermKit.U.standard Type) (Transfer.Prog.push (Sigma q29) (fun ρ => Type) (GermKit.U.standard Type) q30 q38) q38) q11 :); have q68 := (fun
                                                                          (q66 : NSA.Obj.El q11.obj) => @hnatCast._proof_1 ℤ instNatCastInt (Params.sepBill q14 (q4 (ieval q8 (ieval q12 q66))) (q9 (ieval q12 q66))) :); have q73 := (fun
                                                                          (q69 : NSA.Obj.El q11.obj) => have q71 := (Params.sepBill._proof_2 q14 (q9 (ieval q12 q69)) :); (@instMulHy._proof_1 ℕ instMulNat (2 * Slot.m (q4 (ieval q8
                                                                          (ieval q12 q69))) q70) (Transfer.Prog.read (Sigma q32) (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) (Transfer.Prog.push
                                                                          (Sigma q29) q32 hPrimes q47 (q9 (ieval q12 q69))) (fixed ℕ) q71) :) :); have q76 := (fun (q74 : NSA.Obj.El q11.obj) => @instMulHy._proof_1 ℕ instMulNat 2 (Slot.m (q4
                                                                          (ieval q8 (ieval q12 q74))) q70) :); have q78 := (@legal_auto _ _ _ q77 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty 2) q11 :);
                                                                          have q81 := (fun (q79 : NSA.Obj.El q11.obj) => Slot.m._proof_1 (q4 (ieval q8 (ieval q12 q79))) q70 :); have q82 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q28
                                                                          (Plot.app (Plot.asLegal q5 q11) q17) :); have q83 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) q70 q11 :);
                                                                          have q84 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q81 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q82 q83) :); have q85 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _
                                                                          (fun i => Slot.m (q4 (ieval q8 (ieval q12 i))) q70) q78 q84 :); have q86 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q28
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q76 q85) :); have q88 := (fun (q87 : NSA.Obj.El q11.obj) => Params.sepBill._proof_2 q14 (q9 (ieval q12 q87)) :);
                                                                          have q89 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q86 (@Transfer.Prog.plot_read _ _ _ _ _ _ q88 q49) :); have q90 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _
                                                                          (fun i => Params.sepBill q14 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))) q28 (@Transfer.Prog.plot_read _ _ _ _ _ _ q73 q89) :);
                                                                          have q91 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => hnatCast (Params.sepBill q14 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)))) q49
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q68 q90) :); have q92 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2.K) q65 (@Transfer.Prog.plot_read _ _ _ _ _ _ q62 q91) :);
                                                                          have q93 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Params.mat q14)) 1 q11 :); have q94 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                          Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q92 q93 :); have q95 := (@Transfer.Prog.plot_push _ _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) _ _ (fun i => Params.powMat q14 (q9
                                                                          (ieval q12 i)) (hnatCast (Params.sepBill q14 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))))) q55 (@Transfer.Prog.plot_read _ _ _ _ _ _ q63 q94) :);
                                                                          have q96 := (@Transfer.Prog.plot_push _ _ (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) _ _ (fun i => Params.vert q14 (Params.powMat q14 (q9 (ieval q12 i))
                                                                          (hnatCast (Params.sepBill q14 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)))))) q50 (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 q95) :);
                                                                          have q98 := (@Transfer.Prog.plot_push _ _ q97 _ _ (fun i => Params.vertical q14 (q9 (ieval q12 i)) (Params.powMat q14 (q9 (ieval q12 i)) (hnatCast (Params.sepBill q14
                                                                          (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)))))) q43 (@Transfer.Prog.plot_read _ _ _ _ _ _ q46 q96) :); have q99 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                          ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q98 q15 :); (Plot.app q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q99) :) :); (@plot_fun q7
                                                                          (fun i => NSA.Obj.El (Params.localMat q14 (q9 i))) (fun i x => Hom (Y₂ z (q4 (ieval q8 i)) (q9 i)) (Y₂ z (q4 (ieval q8 i)) (q9 i))) q6
                                                                          ((Chassis.H z.toChassis).zoneSpace) (fun i => instLawElInternalSpaceDyn (Params.localMat q14 (q9 i))) (fun i x => Hom.instLawZoneSpace) (fun i a => (air z).fly₂ (q4
                                                                          (ieval q8 i)) (q9 i) (Params.vertical q14 (q9 i) (Params.powMat q14 (q9 i) (hnatCast (Params.sepBill q14 (q4 (ieval q8 i)) (q9 i)))) * a)) q101 :) :); (@plot_fun q2
                                                                          (fun i => HPrime) (fun i x => NSA.Obj.El (Params.localMat q14 x) → Hom (Y₂ z (q4 i) x) (Y₂ z (q4 i) x)) q6 q105 (fun i => instLawElInternalSpaceDyn hPrimes)
                                                                          (fun i x => instLawForallHom) (fun i p a => (air z).fly₂ (q4 i) p (Params.vertical q14 p (Params.powMat q14 p (hnatCast (Params.sepBill q14
                                                                          (q4 i) p))) * a)) q104 :) :); (@plot_fun q1 (fun i => Slot) (fun i x => (p : HPrime) → NSA.Obj.El (Params.localMat q14 p) → Hom (Y₂ z x p) (Y₂ z x p)) q6
                                                                                                           (Space.hom q6 q105) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s p a => (air z).fly₂ s p
                                                                                                           (Params.vertical q14 p (Params.powMat q14 p (hnatCast (Params.sepBill q14 s p))) * a)) q107 :))

variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem cleared_line {a b c} (ha : z.OkLocal a) (hb : z.OkLocal b)
    (hc : z.Flies s p .canon .canon c) :
    z.cleared s p (a + c*b) =
      z.cleared s p a + (z.air.fly₂ s p c).comp (z.cleared s p b) := by
  unfold cleared
  rw [z.mul_addL, ← z.mul_assocL,z.powComm _ c,z.mul_assocL,
    z.breeze.fly₂_add hs hp (z.flies_cleared ha s) (z.flies_mul hc (z.flies_cleared hb s)),
    z.breeze.fly₂_mul hs hp hc (z.flies_cleared hb s)]

end Plates

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs hp

theorem cleared_branch {a} (h : z.OkB a) :
    (z.cleared s p (z.atPrime p a)).image (z.knot₂ U s p) ≤ z.knot₂ U s p := by
  rw [Plates.cleared,Params.vertical,← z.atPrime_mul]
  apply u.branch₂ hs hp
  · exact Params.OkB.mul ((z.okB_vert _).mpr (z.ok_powMat ..)) h
  rw [Plates.FliesB,z.atPrime_mul]
  exact z.flies_cleared (h.okLocal p) s

/-- Interpolating in embedding index, act on double-bar binding by
cleared integral families allowed to vary with embedding. -/
theorem cleared_worlds {g} (h : z.OKs g) :
    (z.cleared s p g).image (z.knot₂ U s p) ≤ z.knot₂ U s p := by
  have := small z
  have md (t : Fork) : z.G.Mod (hval t) := by
    have : 0 ≤ (hval t : ℝˢ) ∧ (hval t : ℝˢ) < degree := by
      (suffices q0 : ∀ (capture : ℕ), ∀ (x14 : Fin capture), @And (@LE.le ℝ _ 0 (Nat.cast x14.val)) (@LT.lt ℝ _ (Nat.cast x14.val) (Nat.cast capture)) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (SlackN 3) q2) => have q22 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
            (q6 : Rep q4.stage t q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q8 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ degree _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin degree) _ t _ q5 q8 q6 :);
            have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 degree t) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q10 :);
            have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval t)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval t)) _ (fun i => Nat.cast
            (q5 i).val) q7 q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval t)) _ (fun i => Nat.cast (q5 i).val)
            (@Transfer.Prog.models_empty q4.stage) q12 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast degree) _ q8 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
            (hnatCast degree) _ (fun i => Nat.cast (q2 (q4.run i))) q15 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q17 :); have q20 := (fun (q19 : ShelfModel.Sample) => q0 (q2 (q4.run q19)) (q5 q19) :);
            have q21 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q14 q18) q20 :); (Transfer.doneBase q4.stage _ q21 :) :); (Transfer.discharge _ _ Fork _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
            (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
          exact Transfer.doneClose _ _ q26); clear t; intro capture t); exact_mod_cast And.intro (Nat.zero_le _) t.isLt
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := z.toSettings
     let q3 := q2.G
     let q4 : (Hy ℝ) := hnatCast (hval t)
     have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.one q7
     have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (Params.d z.toParams)) q2.bar q8) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
     have q10 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q8 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9)
     have q12 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => hnatCast degree) fun h => Tropic.Op.sub q7 (hnatCast degree) q4) }) 3 (Tropic.Op.sub q7
       (hnatCast degree) q4) 7 rfl rfl
     have q13 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => hnatCast degree) fun h => Tropic.Op.sub q7 (hnatCast degree) q4) }) 1 q4 7 rfl rfl
     have q14 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => hnatCast degree) fun h => Tropic.Op.sub q7 (hnatCast degree) q4) }) 2
       (hnatCast degree) 7 rfl rfl
     have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.subRow q7 (hnatCast degree) q4)
     have q16 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzNeg _ _ _ q15)
     have q19 := fun (q17 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (hnatCast degree) q4)) => Iff.mp (Tropic.Op.ltNot q7 q4 (hnatCast degree)) (And.right this) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q4)
       (@Tropic.Step.sign_cover q7 _ q17))
     have q20 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q12 (Classical.byContradiction q19)
     have q28 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => hnatCast degree) fun h => Tropic.Op.sub q7 (hnatCast degree) q4) }) 0 q8 7 rfl rfl
     have q31 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => hnatCast degree) fun h => Tropic.Op.sub q7 (hnatCast degree) q4) }) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have q33 := fun (q1 : ¬Scale.Mod q3 q4) => have q24 := (fun (q22 : Tropic.Good q7 true true q4) => have q23 := (Tropic.Step.sign_zero q7 q4 (trop_hnatCast (hval t)) q22 :); (Tropic.Step.cmp_z q7 (Scale.v q3) q4 q8 q1 q23 :) :);
       have q26 := (fun (q11 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q4 (hnatCast degree)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q11)
       (Tropic.Pack.spot (Nat.pow 7 3)) q20 :); (Tropic.Lin.finish q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => hnatCast degree) fun h => Tropic.Op.sub q7
       (hnatCast degree) q4) }) true q4 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q7 _ 1 q4 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
       (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q21) 0
       (@Tropic.checked q7 _ _ 7 rfl rfl) q24 :) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (@Tropic.Step.cmp_z q7 _ q4 q8 q1) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q28 (@modest _ qi1) q27
       (Tropic.Mag.rootMark q7 (Scale.v q3)) :); have q30 := (Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q7 _ _ _ q4 _ q13 _ _ q14 (Classical.byContradiction q26) (@Tropic.Step.cmp_z q7 _ q4 q8 q1) (@Tropic.Mag.twoMark q7 _)) :);
       have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q13 q1 q10 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
     exact Classical.byContradiction q33)
  obtain ⟨f,⟨i,rfl⟩,step⟩ := z.grow depth degree (room z p) h
  let X := z.knot₂ U s p
  rw [← Sub.leak_eq_zero]
  refine le_antisymm (Arbor.zero (lf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto (Plates.Y₂ z s p) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto
                                             (Plates.Y₂ z s p) J)) (legal_auto (Plates.Y₂ z s p) J)) (Plot.app (Plot.app (Plot.app (Plates.legal_cleared z J) (legal_auto s J)) (legal_auto p J)) (Plot.app (legal_ieval_const f J) ‹Plot x›)))
                                             (legal_auto X J))) (legal_auto X J)) z (fun j => ((z.cleared s p (f j)).image X).leak X) ?_ i)
    (Sub.leak_nonneg _ _)
  intro j
  rcases step j with ⟨a,ha,e⟩|⟨a,b,m,ha,hb,e,c,H⟩
  · rw [e]; exact .inl (Sub.leak_eq_zero.mpr (u.cleared_branch hs hp ha)).le
  refine .inr ⟨c,fun t => (H t).1,?_⟩
  have line := @Plates.cleared_line z _ s p hs hp a b
  rw [e, line ha.okLocal hb.okLocal (z.flies_mask ..)]
  simpa only [sub_zero] using Pencil.eval (lp := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plates.legal_cleared z J) (legal_auto s J)) (legal_auto p J)) (Plot.app (legal_ieval_const f J) (Plot.app
    (legal_ieval_const c J) ‹Plot x›))) X X (z.cleared s p a) (z.cleared s p b)
    (fun t : Fork => z.count₂ s p (hval t))
    (fun t => z.count₂_stable hs hp (md t))
    (fun i j ne => z.count₂_sub_inj hs hp (md i) (md j)
      (by (suffices q0 : ∀ (capture : ℕ) (i j : Fin capture), ¬i = j → ¬i.val = j.val from (by
              set_option backward.isDefEq.respectTransparency false in
              have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (SlackN 3) q2) => have q24 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                (q6 : Rep q4.stage i q5) => have q22 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage j q8) => have q10 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _
                (Rep.reidx q6 q7) q9) :); have q21 := (fun (q11 : Reidx q7.stage) (q12 : ∀ (i : ShelfModel.Sample), ¬q5 (q7.run (q11.run i)) = q8 (q11.run i)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ degree _
                (fun i => q2 (q4.run (q7.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q11) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin degree) _ i _
                (fun i => q5 (q7.run (q11.run i))) q13 (Rep.reidx (Rep.reidx q6 q7) q11) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 degree i) _ q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                (@hval._proof_1 degree j) _ (@Transfer.Prog.models_push _ _ _ _ _ j _ _ q13 (@Rep.reidx _ _ _ j q8 q9 q11)) :); have q17 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ (hval i) (hval j) _ _ q15 q16) :); have q19 := (fun
                (q18 : ShelfModel.Sample) => q0 _ _ _ (q12 q18) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeProof _ _ _ ne _ q10 q21 :) :); (Transfer.discharge _ _ Fork _ _
                (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q22 :) :); (Transfer.discharge _ _ Fork _ _
                (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
              exact Transfer.doneClose _ _ q28); clear i j ne; intro capture i j ne); exact fun e => ne (Fin.ext e)))
    (fun t => z.cleared s p (f (c t))) (fun t => by
      rw [(H t).2]; exact line ha.okLocal hb.okLocal (z.flies_nat ..))
    (z.air.fly₂ s p (z.mask m)) 0
    (fun _ _ => (Sub.leak_eq_zero.mpr (z.breeze.fly₂_mask hs hp _ m)).le)

end Sync

end OAI.NumberTheory.RankCircuits.Square
