-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Offer
public import OAI.NumberTheory.RankCircuits.Rectangle.Standard
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Params
variable (z : Params)

open Classical

theorem OkB.mul {z : Params} {A B} (h : z.OkB A) (k : z.OkB B) : z.OkB (A*B) := by
  (suffices q0 : ∀ (fld : StationField) (kit : Kit fld.K) (L : Type) (T n : ℕ), 0 < n → ∀ (K0 : ℝ), 1 ≤ K0 → ∀ (hx : NumberField.IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) {A : Gal(fld.K/ℚ) → Matrix L L fld.K}, (∀ (σ : Gal(fld.K/ℚ)), Integral (A σ)) → ∀ {B : Gal(fld.K/ℚ) → Matrix L L fld.K}, (∀ (σ : Gal(fld.K/ℚ)), Integral (B σ)) → ∀ (capture : Finite L), let this := hx; let this := hf;
     let this := Fintype.ofFinite L; let this := he; ∀ (σ : Gal(fld.K/ℚ)), Integral ((A * B) σ) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      let q15 := GermKit.U.standard Type
      let q16 := z.L
      let q57 := NF.Gal q5
      let q64 := mat z
      let q86 := Arr q57 q64
      let q90 := NF.mat q5 q16 q16
      have q147 := Settings.finite z.toSettings
      have q154 := @NF.instMulElArrMatOfHFinite._proof_2 q5 q57 _ q147 A B
      let q159 := Arr q57 q90
      have q219 := fun (q1 : ShelfModel.Stage) => have q217 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q215 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q213 := (fun (q8 : Reidx q6.stage) (q9 : (i : ShelfModel.Sample) → Kit (q2 (q6.run (q8.run i))).K) (q10 : Rep q8.stage z.kit q9) => have q211 := (fun (q11 : Reidx q8.stage) (q12 : ∀ (i : ShelfModel.Sample), q9 (q11.run i) = q9
        (q11.run i)) => have q209 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q11.stage q16 q13) => have q207 := (fun (q17 : Reidx q11.stage) (q18 : ∀ (i : ShelfModel.Sample), q13 (q17.run i) = q13 (q17.run i)) =>
        have q41 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q11) q17 :); have q205 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q17.stage z.T q19) => have q203 := (fun (q21 : Reidx q17.stage)
        (q22 : ∀ (i : ShelfModel.Sample), q19 (q21.run i) = q19 (q21.run i)) => have q201 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q21.stage z.n q23) => have q199 := (fun (q25 : Reidx q21.stage) (q26 : ∀ (i : ShelfModel.Sample), q23
        (q25.run i) = q23 (q25.run i)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℕ 0) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q23 (q25.run i)) q27 (Rep.reidx q24 q25) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q28 :); have q47 := (Rep.reidx
        (Rep.reidx (Rep.reidx q14 q17) q21) q25 :); have q197 := (fun (q30 : Reidx q25.stage) (q31 : ∀ (i : ShelfModel.Sample), 0 < q23 (q25.run (q30.run i))) => have q42 := (Rep.reidx (Rep.reidx (Rep.reidx q41 q21) q25) q30 :);
        have q195 := (fun (q32 : ShelfModel.Sample → ℝ) (q33 : Rep q30.stage z.K0 q32) => have q193 := (fun (q34 : Reidx q30.stage) (q35 : ∀ (i : ShelfModel.Sample), q32 (q34.run i) = q32 (q34.run i)) =>
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std q34.stage ℝ 1) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.K0 _
        (fun i => q32 (q34.run i)) q36 (Rep.reidx q33 q34) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q191 := (fun (q39 : Reidx q34.stage) (q40 : ∀ (i : ShelfModel.Sample), 1 ≤ q32 (q34.run
        (q39.run i))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run i))))))))))
        (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q42 q34) q39) :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => NumberField.IsTotallyComplex ρ.2.K) _ _ q43 :); have q48 := (Rep.reidx (Rep.reidx
        (Rep.reidx q47 q30) q34) q39 :); have q189 := (fun (q45 : Reidx q39.stage) (q46 : ∀ (i : ShelfModel.Sample), NumberField.IsTotallyComplex (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run i))))))))))).K) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run i)))))))) (@Transfer.Prog.models_empty q45.stage)
        (Rep.reidx q48 q45) :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q49 :); have q187 := (fun (q51 : Reidx q45.stage) (q52 : ∀ (i : ShelfModel.Sample), Finite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run i)))))))))) => have q185 := (fun (q53 : Reidx q51.stage) (q54 : ∀ (i : ShelfModel.Sample), Nonempty (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run i))))))))))) =>
        have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run i)))))))))))))
        (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q42 q34) q39) q45) q51) q53) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Gal(ρ.2.K/ℚ)) _ _ q55 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q57 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run i))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q53.stage) q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run i)))))))))) (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51) q53) :); have q60 := (Rep.reidx (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51) q53 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run i)))))))))) q59 q60 :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run i))))))))))))) q61 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q42 q34) q39) q45) q51) q53) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q62 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q15 _ q64 _ (fun i => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run i)))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run i))))))))))
        (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run i))))))))))))).K) q58 q63 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :);
        have q184 := (fun (q67 : Reidx q53.stage) (q68 : (i : ShelfModel.Sample) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run i)))))))))))))).K/ℚ) → Matrix (q13
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run i))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run i))))))))))) (q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run i)))))))))))))).K) (q69 : Rep q67.stage A q68) => have q70 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q42 q34) q39) q45) q51) q53) q67 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run i)))))))))))))) (@Transfer.Prog.models_empty q67.stage) q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q71 :); have q93 := (fun
        (q73 : NSA.Obj.El q57) (q74 : Reidx q67.stage) (q75 : (i : ShelfModel.Sample) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run
        (q74.run i))))))))))))))).K/ℚ)) (q76 : Rep q74.stage q73 q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q67.run (q74.run i))))))))))))))) (@Transfer.Prog.models_empty q74.stage) (@Rep.reidx _ q4 _ _ _ q70 q74) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q74.run i)))))))))))) q77 (Rep.reidx (@Rep.reidx _ q15 _ _ _ q60 q67) q74) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _
        (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q74.run i)))))))))))) q78 (Rep.reidx (@Rep.reidx _ q15 _ _ _ q60 q67) q74) :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q74.run i)))))))))))) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx
        (@Rep.reidx _ q15 _ _ _ q60 q67) q74) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run
        (q74.run i)))))))))))) q80 (Rep.reidx (@Rep.reidx _ q15 _ _ _ q60 q67) q74) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q74.run i))))))))))))))) q81 (Rep.reidx q70 q74) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q82 :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q57 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run
        (q74.run i))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q74.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q77) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q64 _ (fun i => Matrix (q13 (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q74.run i)))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q74.run i)))))))))))) (q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q74.run i))))))))))))))).K) q84 q83 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q86 _ A _ (fun i => q68
        (q74.run i)) q85 (@Rep.reidx _ _ _ A q68 q69 q74) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q57 _ q73 _ q75 q87 q76 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q57 q64 A q73) _ q88 :);
        have q91 := (@Transfer.Prog.models_push q74.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q90 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
        Type) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) q16) q16) (ieval A q73) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q74.run i))))))))))))))⟩, q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run
        (q74.run i)))))))))))⟩, q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q74.run i)))))))))))⟩) (fun i => q68 (q74.run i) (q75 i)) q79 q89 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
        Integral ρ.2) _ _ q91 :) :); have q94 := (@Transfer.tr_all q67.stage q57 (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run i)))))))))))))).K/ℚ))
        (fun σ => OK z (ieval A σ)) (fun i σ => Integral (q68 i σ)) q72 q93 :); have q183 := (fun (q95 : Reidx q67.stage) (q96 : ∀ (i : ShelfModel.Sample) (σ : Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run i))))))))))))))).K/ℚ)), Integral (q68 (q95.run i) σ)) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q57 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run i))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q95.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ q4 _ _ _ q70 q95))) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run i)))))))))))) (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ q60 q67) q95) :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run i)))))))))))) q98 (Rep.reidx (@Rep.reidx _ q15 _ _ _ q60 q67) q95) :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run
        (q95.run i))))))))))))))) q99 (@Rep.reidx _ q4 _ _ _ q70 q95) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q64 _
        (fun i => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run i)))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run
        (q95.run i)))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run i))))))))))))))).K) q97 q101 :); have q103 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q102 :); have q182 := (fun (q104 : Reidx q95.stage) (q105 : (i : ShelfModel.Sample) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q67.run (q95.run (q104.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run
        (q104.run i)))))))))))))))).K) (q106 : Rep q104.stage B q105) => have q107 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run i)))))))))))))))) (@Transfer.Prog.models_empty q104.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q70 q95) q104) :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Gal(ρ.2.K/ℚ)) _ _ q107 :); have q128 := (fun (q109 : NSA.Obj.El q57) (q110 : Reidx q104.stage) (q111 : (i : ShelfModel.Sample) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q67.run (q95.run (q104.run (q110.run i))))))))))))))))).K/ℚ)) (q112 : Rep q110.stage q109 q111) => have q113 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q110.run i))))))))))))))))) (@Transfer.Prog.models_empty q110.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q70 q95) q104) q110) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run
        (q104.run (q110.run i)))))))))))))) q113 (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx (@Rep.reidx _ q15 _ _ _ q60 q67) q95) q104) q110) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _
        (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q110.run i)))))))))))))) q114 (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx
        (@Rep.reidx _ q15 _ _ _ q60 q67) q95) q104) q110) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run
        (q95.run (q104.run (q110.run i)))))))))))))) (@Transfer.Prog.models_empty q110.stage) (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx (@Rep.reidx _ q15 _ _ _ q60 q67) q95) q104) q110) :); have q117 := (Rep.reidx
        (@Rep.reidx _ q15 _ _ _ (Rep.reidx (@Rep.reidx _ q15 _ _ _ q60 q67) q95) q104) q110 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q110.run i)))))))))))))) q116 q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q110.run i))))))))))))))))) q118 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q70 q95) q104) q110) :);
        have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q57 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q110.run i))))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q110.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q113) :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q64 _ (fun i => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q110.run i)))))))))))))) (q13
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q110.run i)))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q67.run (q95.run (q104.run (q110.run i))))))))))))))))).K) q121 q120 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q86 _ B _ (fun i => q105 (q110.run i)) q122
        (@Rep.reidx _ _ _ B q105 q106 q110) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q57 _ q109 _ q111 q123 q112 :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q57 q64 B q109) _ q124 :);
        have q126 := (@Transfer.Prog.models_push q110.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q90 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
        Type) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) q16) q16) (ieval B q109) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q110.run i))))))))))))))))⟩, q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q67.run (q95.run (q104.run (q110.run i)))))))))))))⟩, q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q110.run i)))))))))))))⟩) (fun i => q105 (q110.run i)
        (q111 i)) q115 q125 :); (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q126 :) :); have q129 := (@Transfer.tr_all q104.stage q57 (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run i)))))))))))))))).K/ℚ)) (fun σ => OK z (ieval B σ)) (fun i σ => Integral (q105 i σ)) q108 q128 :); have q181 := (fun (q130 : Reidx q104.stage)
        (q131 : ∀ (i : ShelfModel.Sample) (σ : Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run i))))))))))))))))).K/ℚ)), Integral (q105
        (q130.run i) σ)) => have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run
        (q130.run i)))))))))))))) (@Transfer.Prog.models_empty q130.stage) (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx (@Rep.reidx _ q15 _ _ _ q60 q67) q95) q104) q130) :); have q133 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Finite ρ.2) _ _ q132 :); have q179 := (fun (q134 : Reidx q130.stage) (q135 : ∀ (i : ShelfModel.Sample), Finite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run
        (q130.run (q134.run i)))))))))))))))) => have q136 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q70 q95) q104) q130) q134 :); have q137 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i))))))))))))))))))
        (@Transfer.Prog.models_empty q134.stage) q136 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q137 :); have q158 := (Rep.reidx (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _
        (@Rep.reidx _ _ _ A q68 q69 q95) q104) q130) q134 :); have q167 := (fun (q139 : NSA.Obj.El q57) (q140 : Reidx q134.stage) (q141 : (i : ShelfModel.Sample) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K/ℚ)) (q142 : Rep q140.stage q139 q141) => have q143 := (Rep.reidx (@Rep.reidx _ q15 _ _ _
        (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx (@Rep.reidx _ q15 _ _ _ q60 q67) q95) q104) q130) q134) q140 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))) (@Transfer.Prog.models_empty q140.stage)
        (@Rep.reidx _ q4 _ _ _ q136 q140) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run
        (q130.run (q134.run (q140.run i)))))))))))))))) q144 q143 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) q145 q143 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (@Transfer.Prog.models_empty q140.stage) q143 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i =>
        q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) q148 q143 :); have q150 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))) q149
        (Rep.reidx q136 q140) :); have q151 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q57 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q140.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q144) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q64 _ (fun i => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run
        (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q2
        (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K) q152 q151 :); have q156 := (fun
        (q155 : ShelfModel.Sample) => q135 (q140.run q155) :); have q157 := (@Transfer.Prog.models_assumeProof q140.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q15 Transfer.Prog.empty q57) q16) q5) q147 (fun i =>
        ⟨⟨⟨PUnit.unit, Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K/ℚ)⟩, q13 (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))⟩, q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))⟩) q156 (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _ _ _ q15 _ q16 _ _ q152 q143)
        (Rep.reidx q136 q140)) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q159 _ A _ (fun i => q68 (q95.run (q104.run (q130.run (q134.run (q140.run i)))))) q157
        (Rep.reidx q158 q140) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q159 _ B _ (fun i => q105 (q130.run (q134.run (q140.run i)))) q160 (@Rep.reidx _ _ _ B _
        (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q105 q106 q130) q134) q140) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q86 _ (A * B) _ (fun (i : ShelfModel.Sample) => @HMul.hMul (Gal((q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run
        (q134.run (q140.run i)))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K)
        (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run
        (q134.run (q140.run i))))))))))))))))))).K) (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run
        (q140.run i))))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q13 (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K) (@instHMul (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run
        (q140.run i)))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K) (@Pi.instMul (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K/ℚ)) (fun a => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run
        (q140.run i)))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K) (fun
        (x131 : Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K/ℚ)) =>
        @Matrix.instMulOfFintypeOfAddCommMonoid (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) ((q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K) (Fintype.ofFinite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))) _ _))) (q68 (q95.run (q104.run (q130.run (q134.run (q140.run i)))))) (q105 (q130.run (q134.run (q140.run i))))) q153
        (Transfer.Prog.rep_read _ _ _ _ _ q154 _ q161) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q57 _ q139 _ q141 q162 q142 :); have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q57 q64
        (A * B) q139) _ q163 :); have q165 := (@Transfer.Prog.models_push q140.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q90 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) q16) q16)
        (ieval (A * B) q139) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run
        (q140.run i))))))))))))))))))⟩, q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))⟩, q13 (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))⟩) (fun (i : ShelfModel.Sample) => @HMul.hMul (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run
        (q140.run i)))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K) (Gal((q2
        (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run
        (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run
        (q140.run i))))))))))))))))))).K) (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run
        (q140.run i))))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q13 (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K) (@instHMul (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run
        (q140.run i)))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K) (@Pi.instMul (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K/ℚ)) (fun a => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run
        (q140.run i)))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K) (fun
        (x134 : Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K/ℚ)) =>
        @Matrix.instMulOfFintypeOfAddCommMonoid (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i)))))))))))))))) ((q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))))).K) (Fintype.ofFinite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run (q140.run i))))))))))))))))) _ _))) (q68 (q95.run (q104.run (q130.run (q134.run (q140.run i)))))) (q105 (q130.run (q134.run (q140.run i))))
        (q141 i)) q146 q164 :); (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q165 :) :); have q168 := (@Transfer.tr_all q134.stage q57 (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K/ℚ)) (fun σ => OK z (ieval (A * B) σ)) (fun (i : ShelfModel.Sample) => fun (σ : Gal((q2 (q6.run (q8.run (q11.run (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K/ℚ)) => @Integral ((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run
        (q130.run (q134.run i))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i))))))))))))))) _ (@HMul.hMul (Gal((q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run
        (q134.run i))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K) (Gal((q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run
        (q134.run i))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K) (Gal((q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run
        (q134.run i))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K) (@instHMul (Gal((q2
        (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run
        (q130.run (q134.run i))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K) (@Pi.instMul
        (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K/ℚ)) (fun a => Matrix (q13 (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i))))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run
        (q104.run (q130.run (q134.run i))))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K) (fun
        (x115 : Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K/ℚ)) =>
        @Matrix.instMulOfFintypeOfAddCommMonoid (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i))))))))))))))) ((q2 (q6.run (q8.run (q11.run (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))))).K) (Fintype.ofFinite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run i)))))))))))))))) _ _))) (q68 (q95.run (q104.run (q130.run (q134.run i))))) (q105 (q130.run (q134.run i))) σ)) q138 q167 :);
        have q177 : (∀ (q169 : ShelfModel.Sample), let this := q46 (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run q169))))))); let this := q52 (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run q169))))));
          let this := Fintype.ofFinite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run (q134.run q169))))))))))))))); let this := q54 (q67.run (q95.run (q104.run
          (q130.run (q134.run q169))))); ∀ (σ : Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q67.run (q95.run (q104.run (q130.run
          (q134.run q169)))))))))))))))))).K/ℚ)), Integral ((q68 (q95.run (q104.run (q130.run (q134.run q169)))) * q105 (q130.run (q134.run q169))) σ)) := (fun (q169 : ShelfModel.Sample) => let q170 := (q67.run (q95.run (q104.run (q130.run
        (q134.run q169)))) :); let q171 := (q53.run q170 :); let q172 := (q51.run q171 :); let q173 := (q45.run q172 :); let q174 := (q34.run (q39.run q173) :); let q175 := (q21.run (q25.run (q30.run q174)) :); (q0 _ (q9 (q11.run
        (q17.run q175))) _ (q19 q175) _ (q31 q174) _ (q40 q173) (q46 q172) (q52 q171) (q54 q170) (q96 (q104.run (q130.run (q134.run q169)))) (q131 (q134.run q169)) (q135 q169) :) :); (Transfer.doneBase q134.stage _ (Transfer.finish (OkB z
        (A * B)) _ q168 q177) :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ (Transfer.tr_fact (IsHFinite q16) _ q133) q179 :) :); (Transfer.dischargeProof _ _ _ k _ q129 q181 :) :); (Transfer.discharge _ _
        (branch z) _ _ q103 q182 :) :); (Transfer.dischargeProof _ _ _ h _ q94 q183 :) :); (Transfer.discharge _ _ (branch z) _ _ q66 q184 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _
        (@Transfer.tr_nonempty _ q16 _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51)) q185 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite q16) _ q50) q187 :) :);
        (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q44 q189 :) :); (Transfer.dischargeProof _ _ _ (@And.left _ _ (@Ambient.bound_K0 _)) _ q38 q191 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q33 q33) q193 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30.stage Type ℝ) q195 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q29 q197 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q24 q24) q199 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type ℕ) q201 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q20 q20) q203 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type ℕ) q205 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q14 q14) q207 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage (Type 1) Type) q209 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q9 q9 q10 q10) q211 :) :); (Transfer.discharge _ _ (NF.kits q5) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q6))) q213 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q215 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q217 :)
      exact Transfer.doneClose _ _ q219); clear A B h k; intro fld kit L T n hn K0 hK _ _ _ A h B k capture _ _ _ _)
  intro σ
  exact (h σ).mul (k σ)

theorem OkB.booked {z : Params} {A} (h : z.OkB A) : z.OkB (z.booked A) :=
  OkB.mul ((okB_vert ..).mpr (ok_natMat ..)) h

theorem htB_mul (A B) : z.htB (A*B) ≤ z.htB A + z.htB B := by
  rw [htB,htB,htB,← add_div]
  apply div_le_div_of_nonneg_right _ (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Hy ℝ) := hnatCast z.n
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (q2 > 0) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Settings.on_n _))
                                            (Tropic.Step.sign_cover _ _ q3)
                                          exact byContradiction (fun (q1 : ¬0 ≤ q2) => q1 (byContradiction q7))))
  (suffices q0 : ∀ (fld : StationField) (kit : Kit fld.K) (L : Type) (T n : ℕ), 0 < n → ∀ (K0 : ℝ), 1 ≤ K0 → ∀ (hx : NumberField.IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L) (capture : Finite L)
     (A B : Gal(fld.K/ℚ) → Matrix L L fld.K), let this := hx; let this := hf; let this := Fintype.ofFinite L; let this := he; ⨆ i, rowHt ((A * B) i) ≤ (⨆ i, rowHt (A i)) + ⨆ i, rowHt (B i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      let q15 := GermKit.U.standard Type
      let q16 := z.L
      let q62 := NF.Gal q5
      have q84 := Settings.finite z.toSettings
      have q87 := @NF.instMulElArrMatOfHFinite._proof_2 q5 q62 _ q84 A B
      let q96 := Arr q62 (NF.mat q5 q16 q16)
      let q101 := Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) q16
      have q102 := htB._proof_1 z (A * B)
      have q104 := htB._proof_1 z A
      let q105 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt (ρ.2 i)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (branch z) q101 A) (fixed ℝ) q104
      have q106 := htB._proof_1 z B
      let q107 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt (ρ.2 i)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (branch z) q101 B) (fixed ℝ) q106
      have q108 := @instAddHy._proof_1 ℝ Real.instField.toDivisionRing.toAdd q105 q107
      have q161 := fun (q1 : ShelfModel.Stage) => have q159 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q157 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q155 := (fun (q8 : Reidx q6.stage) (q9 : (i : ShelfModel.Sample) → Kit (q2 (q6.run (q8.run i))).K) (q10 : Rep q8.stage z.kit q9) => have q153 := (fun (q11 : Reidx q8.stage) (q12 : ∀ (i : ShelfModel.Sample), q9 (q11.run i) = q9
        (q11.run i)) => have q151 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q11.stage q16 q13) => have q149 := (fun (q17 : Reidx q11.stage) (q18 : ∀ (i : ShelfModel.Sample), q13 (q17.run i) = q13 (q17.run i)) =>
        have q41 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q11) q17 :); have q147 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q17.stage z.T q19) => have q145 := (fun (q21 : Reidx q17.stage)
        (q22 : ∀ (i : ShelfModel.Sample), q19 (q21.run i) = q19 (q21.run i)) => have q143 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q21.stage z.n q23) => have q141 := (fun (q25 : Reidx q21.stage) (q26 : ∀ (i : ShelfModel.Sample), q23
        (q25.run i) = q23 (q25.run i)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℕ 0) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q23 (q25.run i)) q27 (Rep.reidx q24 q25) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q28 :); have q47 := (Rep.reidx
        (Rep.reidx (Rep.reidx q14 q17) q21) q25 :); have q139 := (fun (q30 : Reidx q25.stage) (q31 : ∀ (i : ShelfModel.Sample), 0 < q23 (q25.run (q30.run i))) => have q42 := (Rep.reidx (Rep.reidx (Rep.reidx q41 q21) q25) q30 :);
        have q137 := (fun (q32 : ShelfModel.Sample → ℝ) (q33 : Rep q30.stage z.K0 q32) => have q135 := (fun (q34 : Reidx q30.stage) (q35 : ∀ (i : ShelfModel.Sample), q32 (q34.run i) = q32 (q34.run i)) =>
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std q34.stage ℝ 1) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.K0 _
        (fun i => q32 (q34.run i)) q36 (Rep.reidx q33 q34) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q133 := (fun (q39 : Reidx q34.stage) (q40 : ∀ (i : ShelfModel.Sample), 1 ≤ q32 (q34.run
        (q39.run i))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run i))))))))))
        (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q42 q34) q39) :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => NumberField.IsTotallyComplex ρ.2.K) _ _ q43 :); have q48 := (Rep.reidx (Rep.reidx
        (Rep.reidx q47 q30) q34) q39 :); have q131 := (fun (q45 : Reidx q39.stage) (q46 : ∀ (i : ShelfModel.Sample), NumberField.IsTotallyComplex (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run i))))))))))).K) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run i)))))))) (@Transfer.Prog.models_empty q45.stage)
        (Rep.reidx q48 q45) :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q49 :); have q129 := (fun (q51 : Reidx q45.stage) (q52 : ∀ (i : ShelfModel.Sample), Finite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run i)))))))))) => have q127 := (fun (q53 : Reidx q51.stage) (q54 : ∀ (i : ShelfModel.Sample), Nonempty (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run i))))))))))) =>
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run i)))))))))) (@Transfer.Prog.models_empty q53.stage)
        (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51) q53) :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q55 :); have q125 := (fun (q57 : Reidx q53.stage)
        (q58 : ∀ (i : ShelfModel.Sample), Finite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run i)))))))))))) => have q59 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q42 q34) q39) q45) q51) q53) q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run i)))))))))))))) (@Transfer.Prog.models_empty q57.stage) q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q60 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q62 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run i)))))))))))))).K/ℚ))
        (@Transfer.Prog.models_empty q57.stage) q61 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q57.run i))))))))))) (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51) q53) q57) :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run i))))))))))) q64 (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _
        (Rep.reidx q48 q45) q51) q53) q57) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q57.run i)))))))))))))) q65 q59 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (mat z) _ (fun i => Matrix (q13 (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run i))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run i))))))))))) (q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run i)))))))))))))).K) q63 q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :); have q124 := (fun
        (q70 : Reidx q57.stage) (q71 : (i : ShelfModel.Sample) → Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run i))))))))))))))).K/ℚ) → Matrix (q13
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run i)))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run i))))))))))))
        (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run i))))))))))))))).K) (q72 : Rep q70.stage A q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q15 _ q62 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run i))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q70.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q70.stage) (@Rep.reidx _ q4 _ _ _ q59 q70))) :); have q74 := (Rep.reidx (@Rep.reidx _ q15 _ _ _
        (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51) q53) q57) q70 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q57.run (q70.run i)))))))))))) (@Transfer.Prog.models_empty q70.stage) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run
        (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run i)))))))))))) q75 q74 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run i))))))))))))))) q76 (@Rep.reidx _ q4 _ _ _ q59 q70) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q77 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (mat z) _ (fun i => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run i)))))))))))) (q13 (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run i)))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run
        (q70.run i))))))))))))))).K) q73 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q123 := (fun (q81 : Reidx q70.stage) (q82 : (i : ShelfModel.Sample) → Gal((q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q57.run (q70.run (q81.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K) (q83 : Rep q81.stage B q82) => have q85 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q6.run
        (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))) (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q59 q70) q81) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ z.L _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run
        (q81.run i))))))))))))) q85 (Rep.reidx q74 q81) :); have q89 := (fun (q88 : ShelfModel.Sample) => q58 (q70.run (q81.run q88)) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run
        (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))) (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q59 q70) q81) :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q62 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q81.stage) q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q15 _ q16 _ (fun i => q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) q92 (Rep.reidx q74 q81) :); have q94 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))) q93 (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q59 q70) q81) :); have q95 := (@Transfer.Prog.models_assumeProof q81.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q15 Transfer.Prog.empty q62) q16) q5) q84 (fun i =>
        ⟨⟨⟨PUnit.unit, Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ)⟩, q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))⟩, q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run
        (q81.run i)))))))))))))))⟩) q89 q94 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q96 _ A _ (fun i => q71 (q81.run i)) q95 (@Rep.reidx _ _ _ A q71 q72 q81) :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q96 _ B _ q82 q97 q83 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)
        (branch z) _ (A * B) _ (fun (i : ShelfModel.Sample) => @HMul.hMul (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run
        (q81.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K)
        (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K) (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q13 (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run
        (q81.run i)))))))))))))))).K) (@instHMul (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run
        (q81.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K) (@Pi.instMul (Gal((q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ)) (fun a => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K) (fun (x103 : Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))
        ((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K) (Fintype.ofFinite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))) _ _))) (q71 (q81.run i)) (q82 i)) q86 (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q98) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (htB._proof_1 z
        (A * B)) _ q99 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => ℝ) (fun ρ =>
        ⨆ i, rowHt (ρ.2 i)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (branch z) q101 (A * B)) (fixed ℝ) q102) _ (fun (i : ShelfModel.Sample) => @iSup ℝ (Gal((q2
        (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ)) _ (fun (x107 : Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run
        (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ)) => @rowHt ((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run
        (q57.run (q70.run (q81.run i)))))))))))))))).K) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) _ (@HMul.hMul (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run
        (q81.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K)
        (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run
        (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K) (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run
        (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q13 (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run
        (q81.run i)))))))))))))))).K) (@instHMul (Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ) → Matrix (q13 (q17.run
        (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run
        (q81.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K) (@Pi.instMul (Gal((q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ)) (fun a => Matrix (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i))))))))))))) (q2 (q6.run (q8.run (q11.run (q17.run (q21.run
        (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K) (fun (x108 : Gal((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run
        (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q13 (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))
        ((q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))))).K) (Fintype.ofFinite (q13 (q17.run (q21.run (q25.run (q30.run (q34.run
        (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run i)))))))))))))) _ _))) (q71 (q81.run i)) (q82 i) x107))) (@Transfer.Prog.models_empty q81.stage) q100 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q105 _ (fun i => ⨆ i_1, rowHt (q71 (q81.run i) i_1)) (@Transfer.Prog.models_empty q81.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q104 _ (@Transfer.Prog.models_push _ _ _ _ q101 A _ _ q86
        (@Rep.reidx _ _ _ A q71 q72 q81))) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ q106 _ (@Transfer.Prog.models_push _ _ _ _ q101 B _ q82 q86 q83) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q107 _
        (fun i => ⨆ i_1, rowHt (q82 i i_1)) q109 q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q105 + q107) _ (fun i => (⨆ i_1, rowHt (q71 (q81.run i) i_1)) + ⨆ i_1, rowHt (q82 i i_1)) q103
        (Transfer.Prog.rep_read _ _ _ _ _ q108 _ q111) :); have q113 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q112 :);
        have q121 : (∀ (q114 : ShelfModel.Sample), let this := q46 (q51.run (q53.run (q57.run (q70.run (q81.run q114))))); let this := q52 (q53.run (q57.run (q70.run (q81.run q114)))); let this := Fintype.ofFinite (q13 (q17.run (q21.run
          (q25.run (q30.run (q34.run (q39.run (q45.run (q51.run (q53.run (q57.run (q70.run (q81.run q114))))))))))))); let this := q54 (q57.run (q70.run (q81.run q114))); ⨆ i, rowHt ((q71 (q81.run q114) * q82 q114) i) ≤ (⨆ i, rowHt (q71
          (q81.run q114) i)) + ⨆ i, rowHt (q82 q114 i)) := (fun (q114 : ShelfModel.Sample) => let q115 := (q57.run (q70.run (q81.run q114)) :); let q116 := (q51.run (q53.run q115) :); let q117 := (q45.run q116 :); let q118 := (q34.run
        (q39.run q117) :); let q119 := (q21.run (q25.run (q30.run q118)) :); (q0 _ (q9 (q11.run (q17.run q119))) _ (q19 q119) _ (q31 q118) _ (q40 q117) (q46 q116) (q52 (q53.run q115)) (q54 q115) (q58 (q70.run (q81.run q114))) (q71
        (q81.run q114)) (q82 q114) :) :); (Transfer.doneBase q81.stage _ (Transfer.finish _ _ q113 q121) :) :); (Transfer.discharge _ _ (branch z) _ _ q80 q123 :) :); (Transfer.discharge _ _ (branch z) _ _ q69 q124 :) :);
        (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ (Transfer.tr_fact (IsHFinite q16) _ q56) q125 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ q16 _
        (@Rep.reidx _ q15 _ _ _ (Rep.reidx q48 q45) q51)) q127 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite q16) _ q50) q129 :) :); (Transfer.dischargeProof _ _ _
        (Ambient.complex z.toAmbient) _ q44 q131 :) :); (Transfer.dischargeProof _ _ _ (@And.left _ _ (@Ambient.bound_K0 _)) _ q38 q133 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q33 q33) q135 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30.stage Type ℝ) q137 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q29 q139 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q24 q24) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type ℕ) q143 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q20 q20) q145 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type ℕ) q147 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q14 q14) q149 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage
        (Type 1) Type) q151 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q9 q9 q10 q10) q153 :) :); (Transfer.discharge _ _ (NF.kits q5) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q6))) q155 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q157 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q159 :)
      exact Transfer.doneClose _ _ q161); clear A B; intro fld kit L T n hn K0 hK _ _ _ capture A B _ _ _ _)
  apply ciSup_le
  intro σ
  change rowHt (A σ * B σ) ≤ _
  exact (rowHt_mul ..).trans (add_le_add
    (le_ciSup (Set.finite_range (fun i => rowHt (A i))).bddAbove σ)
    (le_ciSup (Set.finite_range (fun i => rowHt (B i))).bddAbove σ))

theorem booking_ht (A) :
    z.htB (z.booked A) ≤ z.logSize z.bookingNum + z.htB A := by
  refine (z.htB_mul ..).trans ?_
  rw [z.htB_vert]
  gcongr
  exact z.ht_natMat _

theorem logSize_nn (n) : 0 ≤ z.logSize n :=
  (z.ht_nonneg _).trans (z.ht_natMat n)

theorem ledge_gaps :
    (1 < z.ledge) ∧
    (1 ≺ₐ[z.floorWide] z.basic.v) ∧
    (1 ≺ₐ[z.basic.v] z.ledge) ∧
    (1 ≺ₐ[z.ledge] z.loft) := by
  unfold floorWide ledge loft; (set_option backward.isDefEq.respectTransparency false in
                                let q2 := Scale.mid (basic z) (bigger z)
                                let q3 := Scale.v (Scale.mid (basic z) q2)
                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                let q6 := Tropic.Step.one q5
                                have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                have q8 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 q6) fun h => q6) (Tropic.fork q5 2 (fun h => q3) (Tropic.fork q5 3 (fun h => 2) fun h =>
                                  Tropic.Op.sub q5 2 q3)) }) 0 (Tropic.Op.sub q5 q3 q6) 13 rfl rfl
                                have q9 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 q6) fun h => q6) (Tropic.fork q5 2 (fun h => q3) (Tropic.fork q5 3 (fun h => 2) fun h =>
                                  Tropic.Op.sub q5 2 q3)) }) 1 q6 13 rfl rfl
                                have q10 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 q6) fun h => q6) (Tropic.fork q5 2 (fun h => q3) (Tropic.fork q5 3 (fun h => 2) fun h =>
                                  Tropic.Op.sub q5 2 q3)) }) 2 q3 13 rfl rfl
                                have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q5 q3 q6)
                                have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) q6 _ q9 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 _ _ _
                                  (@Tropic.spot_intro q5 _ 4 _ 13 rfl rfl) q3 _ q10 _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) (@Tropic.Op.subRow q5 _ q3))
                                have q13 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
                                have q15 := And.left (@Tropic.Op.impApp _ _ (@gaps_mid _ _) (@And.left _ _ (@gaps_basic z)))
                                have q16 := And.right (@Tropic.Op.impApp _ _ (@gaps_mid _ _) (@And.left _ _ (@gaps_bigger z)))
                                have q17 := Tropic.Op.impApp _ _ (@gaps_mid (basic z) q2) q16
                                have q18 := And.intro q15 (And.intro (And.right q17) (@And.left _ _ q17))
                                have q22 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 q6) fun h => q6) (Tropic.fork q5 2 (fun h => q3) (Tropic.fork q5 3 (fun h => 2) fun h =>
                                  Tropic.Op.sub q5 2 q3)) }) 4 (Tropic.Op.sub q5 2 q3) 13 rfl rfl
                                have q23 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q3)) (Tropic.Op.leSub q5 2 q3) (@Scale.two_le _)
                                have q26 := fun (q1 : ¬(1 < q3 ∧ Much (Scale.v (Scale.mid z.u (basic z))) 1 (Scale.v (basic z)) ∧ Much (Scale.v (basic z)) 1 q3 ∧ Much q3 1 (Scale.v q2))) => have q20 := (fun (q14 : ¬Tropic.Op.le q5 q3 q6) =>
                                  have q19 := (@Iff.mpr (1 < q3) _ (Tropic.Op.ltNot q5 q6 q3) q14 :); (q1 (And.intro q19 q18) :) :); have q21 := (@Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q3 q6)) (Tropic.Op.leSub q5 q3 q6)
                                  (byContradiction q20) :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q8 q21) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q22 q23) :);
                                  (Tropic.Lin.finish q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 q6) fun h => q6) (Tropic.fork q5 2 (fun h => q3) (Tropic.fork q5 3 (fun h => 2) fun h =>
                                     Tropic.Op.sub q5 2 q3)) }) true q6 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 1)
                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q24) 0
                                     (@Tropic.checked q5 _ _ 13 rfl rfl) (Tropic.Step.pos_one q5) :)
                                exact byContradiction q26)

theorem loft_gaps :
    1 < z.loft ∧ (1 ≺ₐ[z.basic.v] z.loft) ∧ (1 ≺ₐ[z.loft] z.bigger.v) := by
  unfold loft; (set_option backward.isDefEq.respectTransparency false in
                let q2 := Scale.v (Scale.mid (basic z) (bigger z))
                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                let q5 := Tropic.Step.one q4
                have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                have q7 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q5) fun h => q5) (Tropic.fork q4 2 (fun h => q2) (Tropic.fork q4 3 (fun h => 2) fun h =>
                  Tropic.Op.sub q4 2 q2)) }) 0 (Tropic.Op.sub q4 q2 q5) 13 rfl rfl
                have q8 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q5) fun h => q5) (Tropic.fork q4 2 (fun h => q2) (Tropic.fork q4 3 (fun h => 2) fun h =>
                  Tropic.Op.sub q4 2 q2)) }) 1 q5 13 rfl rfl
                have q9 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q5) fun h => q5) (Tropic.fork q4 2 (fun h => q2) (Tropic.fork q4 3 (fun h => 2) fun h =>
                  Tropic.Op.sub q4 2 q2)) }) 2 q2 13 rfl rfl
                have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q4 q2 q5)
                have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) q5 _ q8 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _
                  (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) q2 _ q9 _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ q2))
                have q12 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                have q14 := And.right (@Tropic.Op.impApp _ _ (@gaps_mid _ _) (@And.left _ _ (@gaps_bigger z)))
                have q15 := And.left (@Tropic.Op.impApp _ _ (@gaps_mid _ _) (@And.left _ _ (@gaps_bigger z)))
                have q19 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q5) fun h => q5) (Tropic.fork q4 2 (fun h => q2) (Tropic.fork q4 3 (fun h => 2) fun h =>
                  Tropic.Op.sub q4 2 q2)) }) 4 (Tropic.Op.sub q4 2 q2) 13 rfl rfl
                have q20 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q2)) (Tropic.Op.leSub q4 2 q2) (Scale.two_le (Scale.mid (basic z) (bigger z)))
                have q23 := fun (q1 : ¬(1 < q2 ∧ Much (Scale.v (basic z)) 1 q2 ∧ Much q2 1 (Scale.v (bigger z)))) => have q17 := (fun (q13 : ¬Tropic.Op.le q4 q2 q5) => have q16 := (@Iff.mpr (1 < q2) _ (Tropic.Op.ltNot q4 q5 q2) q13 :); (q1
                  (And.intro q16 (And.intro q14 q15)) :) :); have q18 := (@Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q2 q5)) (Tropic.Op.leSub q4 q2 q5) (byContradiction q17) :); have q21 := (Tropic.Lin.plus _ _ _ _
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q7 q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q19 q20) :);
                  (Tropic.Lin.finish q4 ({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q5) fun h => q5) (Tropic.fork q4 2 (fun h => q2) (Tropic.fork q4 3 (fun h => 2) fun h =>
                     Tropic.Op.sub q4 2 q2)) }) true q5 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                     (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                     (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q21) 0 (@Tropic.checked q4 _ _ 13 rfl rfl) (Tropic.Step.pos_one q4) :)
                exact byContradiction q23)

theorem d_roomy (r : z.roomy = true) : z.d = z.bigger := by rw [d,r]; rfl
theorem d_small (r : z.roomy = false) : z.d = z.basic := by rw [d,r]; rfl

variable {z} {c : Quote} {A : z.branch}

theorem Client.live (h : z.Client c) : z.Live c.s := h.1


theorem Client.wide (h : z.Client c) (r : z.roomy = true) : z.Wide c.x ∧ z.Wide c.y := by
  unfold Wide Width
  rw [z.d_roomy r]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := bigger z
   let q3 := floorWide z
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   let q10 := HB.ell (Slot.I (Quote.s c))
   let q11 := ledge z
   let q12 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Quote.y c) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) fun h => q11))
                                      (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => loft z) fun h => Tropic.Step.cost q6 (loft z)) (Tropic.fork q6 6 (fun h => Scale.v q2) fun h => Tropic.Step.cost q6 (Scale.v q2)))) (Tropic.fork q6 11
     (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 q3 (Quote.y c)) fun h => q3) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q3 q7) fun h => Tropic.Op.sub q6 q7 q10)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q10)
     fun h => Tropic.Op.sub q6 q3 (Quote.x c)) (Tropic.fork q6 14 (fun h => Quote.x c) (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 (Quote.x c) q11) fun h => Tropic.Op.sub q6 (Quote.y c) q11)))) }
   have q13 := Tropic.spot_intro q6 q12 10 (Tropic.Op.sub q6 q3 q7) 15 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q6 q12 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 9 q3 15 rfl rfl) (Tropic.Op.subRow q6 q3 q7)
   have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 11 _ 15 rfl rfl) q10 _ (@Tropic.spot_intro q6 q12 12 q10 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q12 0 q7 15 rfl rfl)
     (@Tropic.Op.subRow q6 q7 q10))
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 13 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 14 _ 15 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 9 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 _)) _ q16
   have q18 := Tropic.spot_intro q6 q12 14 (Quote.x c) 15 rfl rfl
   have q20 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (Quote.x c))) (Tropic.Op.leSub q6 q3 (Quote.x c)) (@And.left _ _ (@And.right _ _ (@And.right _ _ h)))
   have q21 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q12 13 _ 15 rfl rfl) q20
   have q24 := fun (q22 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 q7)) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q6 q7 q3) (@And.left _ _ (@gaps_floorWide z)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 q7)
     (@Tropic.Step.sign_cover q6 _ q22))
   have q25 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q13 (byContradiction q24)
   have q28 := fun (q26 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q7 q10)) => @Iff.mp (q10 < 1) _ (Tropic.Op.ltNot q6 q10 q7) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q7 q10) (@Tropic.Step.sign_cover q6 _ q26))
   have q29 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q12 11 _ 15 rfl rfl) (byContradiction q28)
   have q30 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 10)) q25 (Tropic.Pack.spot (Nat.pow 15 11)) q29
   have q31 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q21 _ q30
   have q33 := fun (q9 : ¬Tropic.Promo q6 true q10 (Quote.x c)) => have q19 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q9) :); (Tropic.Lin.finish q6 q12 true q10 true (Tropic.Pack.spot (Nat.pow 15 12)) (@Tropic.spot_intro q6 _ 12 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))
                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10))
                                                       (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q31) 0 (@Tropic.checked q6 q12 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q10) (@HB.ell_pos _)) :)
   have q35 := fun (q8 : ¬Tropic.Good q6 true false (Quote.x c)) => Tropic.Step.promo_sign _ _ _ _ (byContradiction q33) (Tropic.Step.sign_cover _ _ q8)
   let q37 := Tropic.Step.two q6
   have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q37 (Scale.v z.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q39 := Tropic.Step.cmp_link q6 (Scale.v z.sharp) (Scale.v z.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q38)
   have q40 := Tropic.spot_intro q6 q12 2 (Tropic.Step.cost q6 q11) 15 rfl rfl
   have q41 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2) q11) (loft z))
   have q42 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41)
   have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q12 _ _ (@Tropic.Mag.ofOne q6 q12 _ (Tropic.spot_intro q6 q12 0 q7 15 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q40 q42)
   have q44 := And.left (@And.right _ _ (@And.right _ _ (@ledge_gaps z)))
   have q45 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (basic z)) q11 q7) (@Iff.refl _) q44
   have q46 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2) q11) (loft z))
   have q47 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q12 3 q11 15 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q6 q11) (Tropic.Step.cmp_z _ _ _ _ q45) q46
   have q50 := And.left (@And.right _ _ (@And.right _ _ (@And.right _ _ h)))
   have q51 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Quote.x c) q11)) (Tropic.Op.leSub q6 (Quote.x c) q11) q50
   have q52 := Tropic.Lin.ofGood _ _ _ (Quote.x c) _ _ _ (@Tropic.spot_intro q6 q12 15 _ 15 rfl rfl) q51
   have q55 := Tropic.Step.promo_sign _ _ _ _ (byContradiction q33)
   have q57 := fun (q48 : ¬Tropic.Promo q6 true (Quote.x c) q11) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q12 3 q11 15 rfl rfl) q48 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 3))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q12 _ _ _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 15 _ 15 rfl rfl) q11 _
     (Tropic.spot_intro q6 q12 3 q11 15 rfl rfl) _ _ q18 (@Tropic.Op.subRow q6 _ q11))) _ q53 :);
     (Tropic.Lin.finish q6 q12 true (Quote.x c) true (Tropic.Pack.spot (Nat.pow 15 14)) q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))))) q54 0 (@Tropic.checked q6 q12 _ 15 rfl rfl) q55 :)
   have q58 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q57)
   have q59 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q33)
   have q62 := fun (q60 : Tropic.Good q6 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (HB.ell_pos (Slot.I (Quote.s c))) (Tropic.Step.of_zero q6 q10 true q60)
   have q63 := Tropic.Mag.weak _ _ _ q37 _ _ q18 _ _ (Tropic.spot_intro q6 q12 3 q11 15 rfl rfl) q58 (Tropic.Step.cmp_link _ q37 _ _ q59 q62) q46
   have q64 := Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q47 _ q63)
   have q66 := And.right (@And.right _ _ (@And.right _ _ (@ledge_gaps z)))
   have q67 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (loft z) q7) (@Iff.refl _) q66
   have q68 := Tropic.spot_intro q6 q12 5 (Tropic.Step.cost q6 (loft z)) 15 rfl rfl
   have q69 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (basic z)) (loft z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@loft_gaps z)))
   have q70 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q12 4 (loft z) 15 rfl rfl) _ _ q68 (Tropic.Step.cost_lb q6 (loft z)) (Tropic.Step.cmp_z _ _ _ _ q69) q46
   have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q12 _ _ _ (@Tropic.spot_intro q6 q12 5 _ 15 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q41)) _ q70
   have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q12 _ _ (@Tropic.Mag.ofOne q6 q12 _ (Tropic.spot_intro q6 q12 0 q7 15 rfl rfl))) _ q71
   have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 4 (loft z) 15 rfl rfl) q67 q39 _ q72 (@Tropic.checked q6 q12 _ 15 rfl rfl)
   have q74 := Tropic.spot_intro q6 q12 6 (Scale.v q2) 15 rfl rfl
   have q75 := @Iff.mp _ (¬Tropic.Cmp q6 (loft z) (Scale.v q2) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@loft_gaps z)))
   have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q12 _ _ (@Tropic.Mag.ofOne q6 q12 _ (Tropic.spot_intro q6 q12 0 q7 15 rfl rfl))) _ (@Tropic.Mag.plus q6 q12 _ _ (@Tropic.Mag.marked q6 q12 _ _ _
     (@Tropic.spot_intro q6 q12 7 _ 15 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q41))) _ (@Tropic.Mag.weak q6 q12 _ q37 _ _ q74 _ _ (@Tropic.spot_intro q6 q12 7 _ 15 rfl rfl) (@Tropic.Step.cost_lb q6 _)
     (@Tropic.Step.cmp_z q6 _ _ q7 q75) q46))
   have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 15 rfl rfl) _ _ q74 q75 q39 _ q76 (@Tropic.checked q6 q12 _ 15 rfl rfl)
   have q79 := fun (q36 : ¬Tropic.Cmp q6 (Scale.v q2) (Quote.x c) q7) => have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 15 rfl rfl) _ _ q18 q36 q39 _ q64 (@Tropic.checked q6 q12 _ 15 rfl rfl) :);
     have q78 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q73) q77 :); (Tropic.Mag.finish _ _ q78 :)
   have q80 := @And.intro (0 ≤ Quote.x c) (Scale.Mod q2 (Quote.x c)) (byContradiction q35) (byContradiction q79)
   have q81 := And.intro q80 (@And.left _ _ (@And.right _ _ (@And.right _ _ h)))
   have q84 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 8 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 1 _ 15 rfl rfl) q3 _
     (Tropic.spot_intro q6 q12 9 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 _)) _ q16)
   have q85 := Tropic.spot_intro q6 q12 1 (Quote.y c) 15 rfl rfl
   have q87 := And.right (@And.right _ _ (@And.right _ _ (@And.right _ _ h)))
   have q88 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (Quote.y c))) (Tropic.Op.leSub q6 q3 (Quote.y c)) (And.left q87)
   have q89 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q12 8 _ 15 rfl rfl) q88
   have q90 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q89 _ q30
   have q92 := fun (q83 : ¬Tropic.Promo q6 true q10 (Quote.y c)) => have q86 := (Tropic.Lin.plus _ _ _ _ _ q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q85 q83) :);
     (Tropic.Lin.finish q6 q12 true q10 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q6 q12 12 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot
        (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot
        (Nat.pow 15 11))))) (Tropic.Lin.plus _ _ _ _ _ q86 _ q90) 0 (@Tropic.checked q6 q12 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (HB.ell_pos (Slot.I (Quote.s c)))) :)
   have q94 := fun (q82 : ¬Tropic.Good q6 true false (Quote.y c)) => Tropic.Step.promo_sign _ _ _ _ (byContradiction q92) (Tropic.Step.sign_cover _ _ q82)
   have q100 := Tropic.spot_intro q6 q12 16 (Tropic.Op.sub q6 (Quote.y c) q11) 15 rfl rfl
   have q101 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Quote.y c) q11)) (Tropic.Op.leSub q6 (Quote.y c) q11) (And.right q87)
   have q102 := Tropic.Lin.ofGood _ _ _ (Quote.y c) _ _ _ q100 q101
   have q105 := Tropic.Step.promo_sign _ _ _ _ (byContradiction q92)
   have q107 := fun (q98 : ¬Tropic.Cmp q6 q37 (Quote.y c) q11) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q12 3 q11 15 rfl rfl) q98 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 3))) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q12 _ _ _ (@Tropic.Lin.radd q6 q12 _ _
     (@Tropic.spot_intro q6 q12 16 _ 15 rfl rfl) q11 _ (Tropic.spot_intro q6 q12 3 q11 15 rfl rfl) _ _ q85 (@Tropic.Op.subRow q6 _ q11))) _ q103 :);
     (Tropic.Lin.finish q6 q12 true (Quote.y c) true (Tropic.Pack.spot (Nat.pow 15 1)) q85 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) q104 0 (@Tropic.checked q6 q12 _ 15 rfl rfl) q105 :)
   have q108 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q92)
   have q109 := Tropic.Mag.weak _ _ _ _ _ _ q85 _ _ (Tropic.spot_intro q6 q12 3 q11 15 rfl rfl) (byContradiction q107) (Tropic.Step.cmp_link _ q37 _ _ q108 q62) q46
   have q110 := Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q47 _ q109)
   have q113 := fun (q1 : ¬(((0 ≤ Quote.x c ∧ Scale.Mod q2 (Quote.x c)) ∧ q3 ≤ Quote.x c) ∧ (0 ≤ Quote.y c ∧ Scale.Mod q2 (Quote.y c)) ∧ q3 ≤ Quote.y c)) => have q97 := (fun (q4 : Tropic.Cmp q6 (Scale.v q2) (Quote.y c) q7) =>
     have q95 := (@And.intro (0 ≤ Quote.y c) (Scale.Mod q2 (Quote.y c)) (byContradiction q94) q4 :); (q1 (And.intro q81 (And.intro q95 (And.left q87))) :) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q97 q39 _ q110 (@Tropic.checked q6 q12 _ 15 rfl rfl) :); have q112 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q73) q77 :);
     (Tropic.Mag.finish _ _ q112 :)
   exact byContradiction q113)

theorem Buys.ok (a : z.Buys c A) : z.OkB A := by
  rcases a with rfl | ⟨_,rfl,_,h,_⟩
  · exact z.vert_zero ▸ (okB_vert ..).mpr z.ok_zero
  · exact h.booked

theorem Buys.ht (a : z.Buys c A) (h : z.Client c) : z.htB A ≤ c.y := by
  rcases a with rfl | ⟨B,rfl,_,_,_⟩
  · rw [z.htB_zero]; (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                      let q4 := Tropic.Step.one q3
                      let q5 := HB.ell (Slot.I (Quote.s c))
                      have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.y c)) (Tropic.fork q3 1 (fun h => Quote.y c) fun h => floorWide z))
                                                           (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3 (floorWide z) q4)) }) 3
                        (Tropic.Op.sub q3 q4 q5) 15 rfl rfl
                      have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.y c)) (Tropic.fork q3 1 (fun h => Quote.y c) fun h => floorWide z))
                                                           (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3 (floorWide z) q4)) }) 4 q5 15 rfl rfl
                      have q8 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.y c)) (Tropic.fork q3 1 (fun h => Quote.y c) fun h => floorWide z))
                                                           (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3 (floorWide z) q4)) }) 5 q4 15 rfl rfl
                      have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q3 q4 q5)
                      have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 6 _ 15 rfl rfl) q4 _ q8 _ _ (@Tropic.spot_intro q3 _ 2 _ 15 rfl rfl) (@Tropic.Op.subRow q3 _ q4))
                      have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                      have q12 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.y c)) (Tropic.fork q3 1 (fun h => Quote.y c) fun h => floorWide z))
                                                            (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3 (floorWide z) q4)) }) 0
                        (Tropic.Op.sub q3 (floorWide z) (Quote.y c)) 15 rfl rfl
                      have q13 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.y c)) (Tropic.fork q3 1 (fun h => Quote.y c) fun h => floorWide z))
                                                            (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3 (floorWide z) q4)) }) 1
                        (Quote.y c) 15 rfl rfl
                      have q14 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.y c)) (Tropic.fork q3 1 (fun h => Quote.y c) fun h => floorWide z))
                                                            (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3 (floorWide z) q4)) }) 2
                        (floorWide z) 15 rfl rfl
                      have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.subRow q3 (floorWide z) (Quote.y c))
                      have q16 := Tropic.Lin.ofZero _ _ true (Quote.y c) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q11)
                      have q19 := fun (q17 : ¬Tropic.Good q3 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q3 true true q5) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q5) (HB.ell_pos (Slot.I (Quote.s c))) (Tropic.Step.sign_cover _ _ q17)
                      have q20 := Tropic.Lin.ofGood _ _ _ (Quote.y c) _ _ _ q7 (byContradiction q19)
                      have q21 := Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.spot (Nat.pow 15 4)) q20
                      have q22 := And.right (@And.right _ _ (@And.right _ _ (@And.right _ _ h)))
                      have q23 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (floorWide z) (Quote.y c))) (Tropic.Op.leSub q3 (floorWide z) (Quote.y c)) (And.left q22)
                      have q24 := Tropic.Lin.ofGood _ _ _ (Quote.y c) _ _ _ q12 q23
                      have q27 := fun (q25 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q4 q5)) => @Iff.mp (q5 < 1) _ (Tropic.Op.ltNot q3 q5 q4) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q4 q5)
                        (@Tropic.Step.sign_cover q3 _ q25))
                      have q28 := Tropic.Lin.ofGood _ _ _ (Quote.y c) _ _ _ q6 (byContradiction q27)
                      have q31 := fun (q29 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (floorWide z) q4)) => @Iff.mp (1 < floorWide z) _ (Tropic.Op.ltNot q3 q4 (floorWide z)) (@And.left _ _ (@gaps_floorWide z)) (@Iff.mpr _ _
                        (@Tropic.Op.leSub q3 _ q4) (@Tropic.Step.sign_cover q3 _ q29))
                      have q32 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.y c)) (Tropic.fork q3 1 (fun h => Quote.y c) fun h => floorWide z))
                                                            (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3 (floorWide z) q4)) }) 6
                        (Tropic.Op.sub q3 (floorWide z) q4) 15 rfl rfl
                      have q33 := Tropic.Lin.ofGood _ _ _ (Quote.y c) _ _ _ q32 (byContradiction q31)
                      have q34 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q28 (Tropic.Pack.spot (Nat.pow 15 6)) q33
                      have q35 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q24 _ q34
                      have q37 := fun (q1 : ¬0 ≤ Quote.y c) => Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.y c)) (Tropic.fork q3 1 (fun h => Quote.y c)
                                                                                         fun h => floorWide z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h =>
                        Tropic.Op.sub q3 (floorWide z) q4)) }) true (Quote.y c) false (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                        (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q35) 0 (@Tropic.checked q3 _ _ 15 rfl rfl) q1
                      exact byContradiction q37)
  · linarith [z.booking_ht B, show 0 ≤ c.x by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                               let q4 := Tropic.Step.one q3
                                               let q5 := HB.ell (Slot.I (Quote.s c))
                                               have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.x c)) (Tropic.fork q3 1 (fun h => Quote.x c) fun h =>
                                                                                    floorWide z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3
                                                 (floorWide z) q4)) }) 3 (Tropic.Op.sub q3 q4 q5) 15 rfl rfl
                                               have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.x c)) (Tropic.fork q3 1 (fun h => Quote.x c) fun h =>
                                                                                    floorWide z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3
                                                 (floorWide z) q4)) }) 4 q5 15 rfl rfl
                                               have q8 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.x c)) (Tropic.fork q3 1 (fun h => Quote.x c) fun h =>
                                                                                    floorWide z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3
                                                 (floorWide z) q4)) }) 5 q4 15 rfl rfl
                                               have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q3 q4 q5)
                                               have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 6 _ 15 rfl rfl) q4 _ q8 _ _ (@Tropic.spot_intro q3 _ 2 _ 15 rfl rfl) (@Tropic.Op.subRow q3 _ q4))
                                               have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                                               have q12 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.x c)) (Tropic.fork q3 1 (fun h => Quote.x c) fun h =>
                                                                                     floorWide z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3
                                                 (floorWide z) q4)) }) 0 (Tropic.Op.sub q3 (floorWide z) (Quote.x c)) 15 rfl rfl
                                               have q13 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.x c)) (Tropic.fork q3 1 (fun h => Quote.x c) fun h =>
                                                                                     floorWide z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3
                                                 (floorWide z) q4)) }) 1 (Quote.x c) 15 rfl rfl
                                               have q14 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.x c)) (Tropic.fork q3 1 (fun h => Quote.x c) fun h =>
                                                                                     floorWide z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3
                                                 (floorWide z) q4)) }) 2 (floorWide z) 15 rfl rfl
                                               have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.subRow q3 (floorWide z) (Quote.x c))
                                               have q16 := Tropic.Lin.ofZero _ _ true (Quote.x c) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q11)
                                               have q19 := fun (q17 : ¬Tropic.Good q3 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q3 true true q5) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q5) (HB.ell_pos (Slot.I (Quote.s c)))
                                                 (Tropic.Step.sign_cover _ _ q17)
                                               have q20 := Tropic.Lin.ofGood _ _ _ (Quote.x c) _ _ _ q7 (byContradiction q19)
                                               have q21 := Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.spot (Nat.pow 15 4)) q20
                                               have q22 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (floorWide z) (Quote.x c))) (Tropic.Op.leSub q3 (floorWide z) (Quote.x c)) (@And.left _ _ (@And.right _ _ (@And.right _ _ h)))
                                               have q23 := Tropic.Lin.ofGood _ _ _ (Quote.x c) _ _ _ q12 q22
                                               have q26 := fun (q24 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q4 q5)) => @Iff.mp (q5 < 1) _ (Tropic.Op.ltNot q3 q5 q4) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q4 q5)
                                                 (@Tropic.Step.sign_cover q3 _ q24))
                                               have q27 := Tropic.Lin.ofGood _ _ _ (Quote.x c) _ _ _ q6 (byContradiction q26)
                                               have q30 := fun (q28 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (floorWide z) q4)) => @Iff.mp (1 < floorWide z) _ (Tropic.Op.ltNot q3 q4 (floorWide z)) (@And.left _ _ (@gaps_floorWide z))
                                                 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ q4) (@Tropic.Step.sign_cover q3 _ q28))
                                               have q31 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.x c)) (Tropic.fork q3 1 (fun h => Quote.x c) fun h =>
                                                                                     floorWide z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3
                                                 (floorWide z) q4)) }) 6 (Tropic.Op.sub q3 (floorWide z) q4) 15 rfl rfl
                                               have q32 := Tropic.Lin.ofGood _ _ _ (Quote.x c) _ _ _ q31 (byContradiction q30)
                                               have q33 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q27 (Tropic.Pack.spot (Nat.pow 15 6)) q32
                                               have q34 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q23 _ q33
                                               have q36 := fun (q1 : ¬0 ≤ Quote.x c) => Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (floorWide z) (Quote.x c)) (Tropic.fork q3 1
                                                                                                                  (fun h => Quote.x c) fun h => floorWide z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5)
                                                 (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3 (floorWide z) q4)) }) true (Quote.x c) false (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 5)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q34) 0 (@Tropic.checked q3 _ _ 15 rfl rfl) q1
                                               exact byContradiction q36), show 0 < (Ej 0)⁻¹ by (set_option backward.isDefEq.respectTransparency false in
                                                                                                 let q2 := Ej 0
                                                                                                 let q3 := Q 510000000
                                                                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                 have q6 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q2 q3) (Tropic.fork q5 1 (fun h => q3)
                                                                                                   fun h => q2) }) 0 (Tropic.Op.sub q5 q2 q3) 7 rfl rfl
                                                                                                 have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q2 q3) (Tropic.fork q5 1 (fun h => q3)
                                                                                                   fun h => q2) }) 1 q3 7 rfl rfl
                                                                                                 have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q2 q3) (Tropic.fork q5 1 (fun h => q3)
                                                                                                   fun h => q2) }) 2 q2 7 rfl rfl
                                                                                                 have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q5 q2 q3)
                                                                                                 have q10 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                                                                 have q14 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q2 q3)) (Tropic.Op.eqSub q5 q2 q3) (And.left (And.right (Ej_trigger 0)))
                                                                                                 have q15 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ q6 (Tropic.Step.of_zero _ _ false q14)
                                                                                                 have q18 := fun (q1 : ¬0 < q2⁻¹) => have q12 := (fun (q11 : ¬Tropic.Good q5 true true q2⁻¹) => q1 (@Iff.mpr _ _
                                                                                                   (@Tropic.Op.ltNot q5 _ _) q11) :); have q13 := (Iff.mp (Tropic.Step.inv_good q5 q2 (q2⁻¹) rfl true true) (byContradiction q12) :);
                                                                                                   have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q8 q13)
                                                                                                   (Tropic.Pack.spot (Nat.pow 7 0)) q15 :);
                                                                                                   (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q2 q3) (Tropic.fork q5 1 (fun h => q3) fun h =>
                                                                                                      q2) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                                                      (Tropic.Lin.plus _ _ _ _ _ q10 _ q16) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q3) (@And.left _ _
                                                                                                   (@Q_large _))) :)
                                                                                                 exact byContradiction q18)]

theorem Buys.cheap (a : z.Buys c A) (h : z.Client c) (w : z.Wide c.y) :
    z.CheapB A := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Tropic.Step.one q3
   have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v z.G) q4) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q6 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) q4 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
   let q8 := priceB z A
   have q9 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => q8) fun h => Quote.y c)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q8 (htB z A)) (Tropic.fork q3 4
     (fun h => htB z A) fun h => Tropic.Op.sub q3 (htB z A) (Quote.y c))) }) 3 (Tropic.Op.sub q3 q8 (htB z A)) 11 rfl rfl
   have q10 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => q8) fun h => Quote.y c)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q8 (htB z A)) (Tropic.fork q3 4
     (fun h => htB z A) fun h => Tropic.Op.sub q3 (htB z A) (Quote.y c))) }) 4 (htB z A) 11 rfl rfl
   have q11 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => q8) fun h => Quote.y c)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q8 (htB z A)) (Tropic.fork q3 4
     (fun h => htB z A) fun h => Tropic.Op.sub q3 (htB z A) (Quote.y c))) }) 1 q8 11 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q3 q8 (htB z A))
   have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ q10 (Tropic.Op.subRow q3 (htB z A) (Quote.y c))
   have q14 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
   have q15 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q8 (htB z A))) (Tropic.Op.leSub q3 q8 (htB z A)) (priceB_le _ (ok a))
   have q16 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q9 q15)
   have q17 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => q8) fun h => Quote.y c)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q8 (htB z A)) (Tropic.fork q3 4
     (fun h => htB z A) fun h => Tropic.Op.sub q3 (htB z A) (Quote.y c))) }) 2 (Quote.y c) 11 rfl rfl
   have q18 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => q8) fun h => Quote.y c)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q8 (htB z A)) (Tropic.fork q3 4
     (fun h => htB z A) fun h => Tropic.Op.sub q3 (htB z A) (Quote.y c))) }) 5 (Tropic.Op.sub q3 (htB z A) (Quote.y c)) 11 rfl rfl
   have q19 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (htB z A) (Quote.y c))) (Tropic.Op.leSub q3 (htB z A) (Quote.y c)) (ht a h)
   have q28 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => q8) fun h => Quote.y c)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q8 (htB z A)) (Tropic.fork q3 4
     (fun h => htB z A) fun h => Tropic.Op.sub q3 (htB z A) (Quote.y c))) }) 0 q4 11 rfl rfl
   have q31 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => q8) fun h => Quote.y c)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q8 (htB z A)) (Tropic.fork q3 4
     (fun h => htB z A) fun h => Tropic.Op.sub q3 (htB z A) (Quote.y c))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
   have q33 := fun (q1 : ¬CheapB z A) => have q24 := (fun (q21 : Tropic.Good q3 true true q8) => have q22 := (Tropic.Step.sign_zero q3 q8 (priceB_nonneg z A) q21 :); (Tropic.Step.cmp_z q3 (Scale.v (d z)) q8 q4 q1 q22 :) :); have q26 := (fun
     (q7 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q8 (Quote.y c)) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q7) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q18 q19) :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => q8) fun h => Quote.y c)) (Tropic.fork q3 3
     (fun h => Tropic.Op.sub q3 q8 (htB z A)) (Tropic.fork q3 4 (fun h => htB z A) fun h => Tropic.Op.sub q3 (htB z A) (Quote.y c))) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q3 _ 1 q8 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q20) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) q24 :) :); have q27 := (Tropic.Step.cmp_link _ _ _ _
     (byContradiction q26) (Tropic.Step.cmp_z q3 (Scale.v (d z)) q8 q4 q1) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q28 (And.right (And.left w)) q27 (Tropic.Mag.rootMark q3 (Scale.v (d z))) :);
     have q30 := (Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q3 _ _ _ q8 _ q11 _ _ q17 (byContradiction q26) (Tropic.Step.cmp_z q3 (Scale.v (d z)) q8 q4 q1) (@Tropic.Mag.twoMark q3 _)) :);
     have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q11 q1 q6 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
   exact byContradiction q33)

end Params

end OAI.NumberTheory.RankCircuits.Square
