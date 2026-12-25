-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Pulse

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {A}
def len {I} (X Y : A.Land I) (c : A.Chip) := c.P.len (X c) (Y c)

end Atlas
end


section
-- Even if chip support too large for generic legality, use genuinely
-- internal evaluands. Adapts NSA.{HMeasure,REval}.
open HMeasure

variable {I : Obj} (μ : HMeasure I) {f g : I → ℝˢ}

def Native (f : I → ℝˢ) : Prop :=
  ∃ f' : I ⟶ᵢ ℝˢ, ∀ i, f i = f' i

lemma Native.unpack (hf : Native f) : ∃ f' : I ⟶ᵢ ℝˢ, f = fun i => f' i :=
  let ⟨_,e⟩ := hf; ⟨_,funext e⟩

lemma eval_monoNative (hf : Native f) (hg : Native g) :
    (∀ i, f i ≤ g i) → heval μ f ≤ heval μ g := by
  obtain ⟨_, rfl⟩ := hf.unpack
  obtain ⟨_, rfl⟩ := hg.unpack
  (suffices q0 : ∀ {I : Type u_1} (w w_1 : I → ℝ) (μ : FMeasure I), (∀ (i : I), w i ≤ w_1 i) → (μ.eval fun i => w i) ≤ μ.eval fun i => w_1 i from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q5 := fixed ℝ
      let q11 := Arr I q5
      let q40 := HFinset.pred (supp μ)
      have q41 := @eval._proof_1 I μ (opackOn q40 fun i => ieval qi1 i)
      have q59 := @eval._proof_1 I μ (opackOn q40 fun i => ieval qi2 i)
      have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q6 :); have q82 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ℝ) (q10 : Rep q8.stage qi1 q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q12
        (@Transfer.tr_std q8.stage Type ℝ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q81 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run i)) → ℝ)
        (q17 : Rep q15.stage qi2 q16) => have q79 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → FMeasure (q2 (q8.run (q15.run (q18.run i))))) (q20 : Rep q18.stage μ q19) => have q38 := (fun (q21 : Obj.El I)
        (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q18.run (q22.run i))))) (q24 : Rep q22.stage q21 q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q18) q22 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q15.run (q18.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q26 (@Transfer.tr_std q22.stage Type ℝ) :); have q28 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q15) q18) q22 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _ (fun i => q9 (q15.run (q18.run (q22.run i)))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q21 _ q23 q29 q24 :);
        have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi1 q21) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval qi1 q21) _ (fun i => q9 (q15.run (q18.run (q22.run i))) (q23 i))
        (@Transfer.Prog.models_empty q22.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi2 _ (fun i => q16 (q18.run (q22.run i))) q27 (@Rep.reidx _ q11 _ qi2 _
        (@Rep.reidx _ q11 _ qi2 q16 q17 q18) q22) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q21 _ q23 q33 q24 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi2 q21) _ q34 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval qi2 q21) _ (fun i => q16 (q18.run (q22.run i)) (q23 i)) q32 q35 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :) :);
        have q39 := (Transfer.tr_all _ _ (fun i => ieval qi1 i ≤ ieval qi2 i) (fun i i_1 => q9 (q15.run (q18.run i)) i_1 ≤ q16 (q18.run i) i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q18) q38 :); have q53 := (fun (q42 : Obj.El I)
        (q43 : Reidx q18.stage) (q44 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q18.run (q43.run i))))) (q45 : Rep q43.stage q42 q44) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q18) q43 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q15.run (q18.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q47 (@Transfer.tr_std q43.stage Type ℝ) :); have q49 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q15) q18) q43 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _ (fun i => q9 (q15.run (q18.run (q43.run i)))) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q42 _ q44 q50 q45 :);
        (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi1 q42) _ q51 :) :); have q54 := (opackOn_rep _ _ (fun i => ieval qi1 i) _ _ (fun i i_1 => q9 (q15.run (q18.run i)) i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q18)
        (@Transfer.tr_std q18.stage Type ℝ) q53 q40 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q15.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q18) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ q19 q55 q20 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q11 _
        (opackOn q40 fun i => ieval qi1 i) _ (fun i i_1 => q9 (q15.run (q18.run i)) i_1) q56 q54 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (heval μ fun i => ieval qi1 i) _ (fun i => (q19 i).eval fun i_1 => q9 (q15.run
        (q18.run i)) i_1) (@Transfer.Prog.models_empty q18.stage) (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q57) :); have q70 := (fun (q60 : Obj.El I) (q61 : Reidx q18.stage) (q62 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q18.run
        (q61.run i))))) (q63 : Rep q61.stage q60 q62) => have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q18) q61 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
        (fun i => q2 (q8.run (q15.run (q18.run (q61.run i))))) (@Transfer.Prog.models_empty q61.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q65
        (@Transfer.tr_std q61.stage Type ℝ) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi2 _ (fun i => q16 (q18.run (q61.run i))) q66 (Rep.reidx (Rep.reidx q17 q18) q61) :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q60 _ q62 q67 q63 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi2 q60) _ q68 :) :); have q71 := (opackOn_rep _ _ (fun i => ieval qi2 i) _ _
        (fun i i_1 => q16 (q18.run i) i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q18) (@Transfer.tr_std q18.stage Type ℝ) q70 q40 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q11 _ (opackOn q40 fun i =>
        ieval qi2 i) _ (fun i i_1 => q16 (q18.run i) i_1) q56 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (heval μ fun i => ieval qi2 i) _ (fun i => (q19 i).eval fun i_1 => q16 (q18.run i) i_1) q58
        (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q72) :); have q74 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q73 :); have q77 := (fun (q75 : ShelfModel.Sample) => @q0 (q2 (q8.run (q15.run (q18.run q75)))) (q9 (q15.run
        (q18.run q75))) (q16 (q18.run q75)) (q19 q75) :); have q78 := (Transfer.finish _ _ (Transfer.tr_arrow _ _ _ _ q39 q74) q77 :); (Transfer.doneBase q18.stage _ q78 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q8) q15))) q79 :) :); (Transfer.discharge _ _ q11 _ _ q14 q81 :) :);
        (Transfer.discharge _ _ q11 _ _ q7 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q83 :)
      exact Transfer.doneClose _ _ q85); rename_i qc1 qc0; clear I μ qc1 hf qc0 hg; intro I _ _ μ)
  exact fun h => μ.mono_on (fun i _ => h i)

lemma eval_addNative (hf : Native f) (hg : Native g) :
    heval μ (fun i => f i + g i) = heval μ f + heval μ g := by
  obtain ⟨_, rfl⟩ := hf.unpack
  obtain ⟨_, rfl⟩ := hg.unpack
  (suffices q0 : ∀ {I : Type u_1} (μ : FMeasure I) (w w_1 : I → ℝ), (μ.eval fun i => w i + w_1 i) = (μ.eval fun i => w i) + μ.eval fun i => w_1 i from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q8 := fixed ℝ
      let q14 := Arr I q8
      let q21 := HFinset.pred (supp μ)
      let q22 := opackOn q21 fun i => ieval qi1 i + ieval qi2 i
      have q45 := @instAddHy._proof_1 ℝ Real.instAdd (heval μ fun i => ieval qi1 i) (heval μ fun i => ieval qi2 i)
      have q46 := @eval._proof_1 I μ (opackOn q21 fun i => ieval qi1 i)
      have q61 := @eval._proof_1 I μ (opackOn q21 fun i => ieval qi2 i)
      have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q83 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
        (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q7 (@Transfer.tr_std q4.stage Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :);
        have q82 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run i)) → ℝ) (q13 : Rep q11.stage qi1 q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i =>
        ℝ) q15 (@Transfer.tr_std q11.stage Type ℝ) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q81 := (fun (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run
        (q18.run i))) → ℝ) (q20 : Rep q18.stage qi2 q19) => have q39 := (fun (q23 : Obj.El I) (q24 : Reidx q18.stage) (q25 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run (q18.run (q24.run i))))) (q26 : Rep q24.stage q23 q25) =>
        have q27 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval qi1 q23) (ieval qi2 q23) :); have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run (q18.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _
        (fun i => ℝ) q29 (@Transfer.tr_std q24.stage Type ℝ) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi1 _ (fun i => q12 (q18.run (q24.run i))) q30 (Rep.reidx (Rep.reidx q13 q18) q24) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q31 q26 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi1 q23) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _
        (ieval qi1 q23) _ (fun i => q12 (q18.run (q24.run i)) (q25 i)) (@Transfer.Prog.models_empty q24.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi2 _ (fun i => q19 (q24.run i)) q30
        (@Rep.reidx _ q14 _ qi2 q19 q20 q24) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q35 q26 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi2 q23) _ q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (ieval qi2 q23) _ (fun i => q19 (q24.run i) (q25 i)) q34 q37 :); (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q38 :) :); have q40 := (opackOn_rep _ _ (fun i =>
        ieval qi1 i + ieval qi2 i) _ _ (fun i i_1 => q12 (q18.run i) i_1 + q19 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) (@Transfer.tr_std q18.stage Type ℝ) q39 q21 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q11.run (q18.run i))) q41 (Rep.reidx (Rep.reidx q6 q11) q18) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q14 _ q22 _ (fun i i_1 => q12
        (q18.run i) i_1 + q19 i i_1) q42 q40 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I μ q22) _ q43 :); have q57 := (fun (q47 : Obj.El I) (q48 : Reidx q18.stage) (q49 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run
        (q18.run (q48.run i))))) (q50 : Rep q48.stage q47 q49) => have q51 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) q48 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run (q18.run (q48.run i))))) (@Transfer.Prog.models_empty q48.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q52
        (@Transfer.tr_std q48.stage Type ℝ) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi1 _ (fun i => q12 (q18.run (q48.run i))) q53 (Rep.reidx (Rep.reidx q13 q18) q48) :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q47 _ q49 q54 q50 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi1 q47) _ q55 :) :); have q58 := (opackOn_rep _ _ (fun i => ieval qi1 i) _ _
        (fun i i_1 => q12 (q18.run i) i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) (@Transfer.tr_std q18.stage Type ℝ) q57 q21 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q14 _ (opackOn q21 fun i =>
        ieval qi1 i) _ (fun i i_1 => q12 (q18.run i) i_1) q42 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (heval μ fun i => ieval qi1 i) _ (fun i => (q5 (q11.run (q18.run i))).eval fun i_1 => q12 (q18.run i) i_1)
        (@Transfer.Prog.models_empty q18.stage) (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q59) :); have q72 := (fun (q62 : Obj.El I) (q63 : Reidx q18.stage) (q64 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run (q18.run (q63.run i)))))
        (q65 : Rep q63.stage q62 q64) => have q66 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2
        (q4.run (q11.run (q18.run (q63.run i))))) (@Transfer.Prog.models_empty q63.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q67
        (@Transfer.tr_std q63.stage Type ℝ) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi2 _ (fun i => q19 (q63.run i)) q68 (Rep.reidx q20 q63) :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q62 _ q64 q69 q65 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi2 q62) _ q70 :) :); have q73 := (opackOn_rep _ _ (fun i => ieval qi2 i) _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18)
        (@Transfer.tr_std q18.stage Type ℝ) q72 q21 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q14 _ (opackOn q21 fun i => ieval qi2 i) _ (fun i i_1 => q19 i i_1) q42 q73 :); have q75 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q8 _ (heval μ fun i => ieval qi2 i) _ (fun i => (q5 (q11.run (q18.run i))).eval fun i_1 => q19 i i_1) q60 (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q74) :); have q76 := (Transfer.tr_eq _ _ (heval μ fun i =>
        ieval qi1 i + ieval qi2 i) _ _ _ q44 (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q75) :); have q79 := (fun (q77 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run (q18.run q77)))) (q5 (q11.run (q18.run q77))) (q12 (q18.run q77))
        (q19 q77) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q76 q79) :) :); (Transfer.discharge _ _ q14 _ _ q17 q81 :) :); (Transfer.discharge _ _ q14 _ _ q10 q82 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q83 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q85 :)
      exact Transfer.doneClose _ _ q87); rename_i qc1 qc0; clear I μ qc1 hf qc0 hg; intro I μ _ _)
  exact μ.eval_add ..

lemma eval_subNative (hf : Native f) (hg : Native g) :
    heval μ (fun i => f i - g i) = heval μ f - heval μ g := by
  obtain ⟨_, rfl⟩ := hf.unpack
  obtain ⟨_, rfl⟩ := hg.unpack
  (suffices q0 : ∀ {I : Type u_1} (μ : FMeasure I) (w w_1 : I → ℝ), (μ.eval fun i => w i - w_1 i) = (μ.eval fun i => w i) - μ.eval fun i => w_1 i from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q8 := fixed ℝ
      let q14 := Arr I q8
      let q21 := HFinset.pred (supp μ)
      let q22 := opackOn q21 fun i => ieval qi1 i - ieval qi2 i
      have q45 := @instSubHy._proof_1 ℝ Real.instSub (heval μ fun i => ieval qi1 i) (heval μ fun i => ieval qi2 i)
      have q46 := @eval._proof_1 I μ (opackOn q21 fun i => ieval qi1 i)
      have q61 := @eval._proof_1 I μ (opackOn q21 fun i => ieval qi2 i)
      have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q83 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
        (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q7 (@Transfer.tr_std q4.stage Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :);
        have q82 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run i)) → ℝ) (q13 : Rep q11.stage qi1 q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i =>
        ℝ) q15 (@Transfer.tr_std q11.stage Type ℝ) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q81 := (fun (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run
        (q18.run i))) → ℝ) (q20 : Rep q18.stage qi2 q19) => have q39 := (fun (q23 : Obj.El I) (q24 : Reidx q18.stage) (q25 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run (q18.run (q24.run i))))) (q26 : Rep q24.stage q23 q25) =>
        have q27 := (@instSubHy._proof_1 ℝ Real.instSub (ieval qi1 q23) (ieval qi2 q23) :); have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run (q18.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _
        (fun i => ℝ) q29 (@Transfer.tr_std q24.stage Type ℝ) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi1 _ (fun i => q12 (q18.run (q24.run i))) q30 (Rep.reidx (Rep.reidx q13 q18) q24) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q31 q26 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi1 q23) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _
        (ieval qi1 q23) _ (fun i => q12 (q18.run (q24.run i)) (q25 i)) (@Transfer.Prog.models_empty q24.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi2 _ (fun i => q19 (q24.run i)) q30
        (@Rep.reidx _ q14 _ qi2 q19 q20 q24) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q35 q26 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi2 q23) _ q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (ieval qi2 q23) _ (fun i => q19 (q24.run i) (q25 i)) q34 q37 :); (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q38 :) :); have q40 := (opackOn_rep _ _ (fun i =>
        ieval qi1 i - ieval qi2 i) _ _ (fun i i_1 => q12 (q18.run i) i_1 - q19 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) (@Transfer.tr_std q18.stage Type ℝ) q39 q21 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q11.run (q18.run i))) q41 (Rep.reidx (Rep.reidx q6 q11) q18) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q14 _ q22 _ (fun i i_1 => q12
        (q18.run i) i_1 - q19 i i_1) q42 q40 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I μ q22) _ q43 :); have q57 := (fun (q47 : Obj.El I) (q48 : Reidx q18.stage) (q49 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run
        (q18.run (q48.run i))))) (q50 : Rep q48.stage q47 q49) => have q51 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) q48 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run (q18.run (q48.run i))))) (@Transfer.Prog.models_empty q48.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q52
        (@Transfer.tr_std q48.stage Type ℝ) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi1 _ (fun i => q12 (q18.run (q48.run i))) q53 (Rep.reidx (Rep.reidx q13 q18) q48) :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q47 _ q49 q54 q50 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi1 q47) _ q55 :) :); have q58 := (opackOn_rep _ _ (fun i => ieval qi1 i) _ _
        (fun i i_1 => q12 (q18.run i) i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) (@Transfer.tr_std q18.stage Type ℝ) q57 q21 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q14 _ (opackOn q21 fun i =>
        ieval qi1 i) _ (fun i i_1 => q12 (q18.run i) i_1) q42 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (heval μ fun i => ieval qi1 i) _ (fun i => (q5 (q11.run (q18.run i))).eval fun i_1 => q12 (q18.run i) i_1)
        (@Transfer.Prog.models_empty q18.stage) (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q59) :); have q72 := (fun (q62 : Obj.El I) (q63 : Reidx q18.stage) (q64 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run (q18.run (q63.run i)))))
        (q65 : Rep q63.stage q62 q64) => have q66 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2
        (q4.run (q11.run (q18.run (q63.run i))))) (@Transfer.Prog.models_empty q63.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q67
        (@Transfer.tr_std q63.stage Type ℝ) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi2 _ (fun i => q19 (q63.run i)) q68 (Rep.reidx q20 q63) :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q62 _ q64 q69 q65 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi2 q62) _ q70 :) :); have q73 := (opackOn_rep _ _ (fun i => ieval qi2 i) _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18)
        (@Transfer.tr_std q18.stage Type ℝ) q72 q21 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q14 _ (opackOn q21 fun i => ieval qi2 i) _ (fun i i_1 => q19 i i_1) q42 q73 :); have q75 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q8 _ (heval μ fun i => ieval qi2 i) _ (fun i => (q5 (q11.run (q18.run i))).eval fun i_1 => q19 i i_1) q60 (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q74) :); have q76 := (Transfer.tr_eq _ _ (heval μ fun i =>
        ieval qi1 i - ieval qi2 i) _ _ _ q44 (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q75) :); have q79 := (fun (q77 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run (q18.run q77)))) (q5 (q11.run (q18.run q77))) (q12 (q18.run q77))
        (q19 q77) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q76 q79) :) :); (Transfer.discharge _ _ q14 _ _ q17 q81 :) :); (Transfer.discharge _ _ q14 _ _ q10 q82 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q83 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q85 :)
      exact Transfer.doneClose _ _ q87); rename_i qc1 qc0; clear I μ qc1 hf qc0 hg; intro I μ _ _)
  exact μ.eval_sub ..

lemma eval_mulNative (c) (hf : Native f) :
    heval μ (fun i => c * f i) = c * heval μ f := by
  obtain ⟨_, rfl⟩ := hf.unpack
  (suffices q0 : ∀ {I : Type u_1} (μ : FMeasure I) (c : ℝ) (w : I → ℝ), (μ.eval fun i => c * w i) = c * μ.eval fun i => w i from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q9 := fixed ℝ
      let q16 := Arr I q9
      let q17 := HFinset.pred (supp μ)
      let q18 := opackOn q17 fun i => c * ieval qi1 i
      have q37 := @instMulHy._proof_1 ℝ Real.instMul c (heval μ fun i => ieval qi1 i)
      have q39 := @eval._proof_1 I μ (opackOn q17 fun i => ieval qi1 i)
      have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q61 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
        (q6 : Rep q4.stage μ q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => ℝ) q10 (@Transfer.tr_std q4.stage Type ℝ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
        have q59 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage c q7) => have q58 := (fun (q13 : Reidx q4.stage) (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q13.run i)) → ℝ) (q15 : Rep q13.stage qi1 q14) => have q31 := (fun
        (q19 : Obj.El I) (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → q2 (q4.run (q13.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (@instMulHy._proof_1 ℝ Real.instMul c (ieval qi1 q19) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ c _ (fun i => q7 (q13.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q8 q13) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q13.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q13) q20) :); have q26 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => ℝ) q25 (@Transfer.tr_std q20.stage Type ℝ) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ qi1 _ (fun i => q14 (q20.run i)) q26
        (Rep.reidx q15 q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q27 q22 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q9 qi1 q19) _ q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (ieval qi1 q19) _ (fun i => q14 (q20.run i) (q21 i)) q24 q29 :); (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q30 :) :); have q32 := (opackOn_rep _ _ (fun i =>
        c * ieval qi1 i) _ _ (fun i i_1 => q7 (q13.run i) * q14 i i_1) (Rep.reidx (Rep.reidx q3 q4) q13) (@Transfer.tr_std q13.stage Type ℝ) q31 q17 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q2 (q4.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q4) q13) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5
        (q13.run i)) q33 (Rep.reidx q6 q13) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q16 _ q18 _ (fun i i_1 => q7 (q13.run i) * q14 i i_1) q34 q32 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
        (@eval._proof_1 I μ q18) _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ c _ (fun i => q7 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q8 q13) :); have q49 := (fun (q40 : Obj.El I)
        (q41 : Reidx q13.stage) (q42 : (i : ShelfModel.Sample) → q2 (q4.run (q13.run (q41.run i)))) (q43 : Rep q41.stage q40 q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
        (fun i => q2 (q4.run (q13.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q13) q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _
        (fun i => ℝ) q44 (@Transfer.tr_std q41.stage Type ℝ) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ qi1 _ (fun i => q14 (q41.run i)) q45 (Rep.reidx q15 q41) :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) I _ q40 _ q42 q46 q43 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q9 qi1 q40) _ q47 :) :); have q50 := (opackOn_rep _ _ (fun i => ieval qi1 i) _ _ _ (Rep.reidx (Rep.reidx q3 q4) q13)
        (@Transfer.tr_std q13.stage Type ℝ) q49 q17 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q16 _ (opackOn q17 fun i => ieval qi1 i) _ (fun i i_1 => q14 i i_1) q34 q50 :); have q52 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q9 _ (heval μ fun i => ieval qi1 i) _ (fun i => (q5 (q13.run i)).eval fun i_1 => q14 i i_1) q38 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q51) :); have q53 := (Transfer.tr_eq _ _ (heval μ fun i =>
        c * ieval qi1 i) _ _ _ q36 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q52) :); have q56 := (fun (q54 : ShelfModel.Sample) => @q0 (q2 (q4.run (q13.run q54))) (q5 (q13.run q54)) (q7 (q13.run q54)) (q14 q54) :);
        (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q53 q56) :) :); (Transfer.discharge _ _ q16 _ _ q12 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q59 :) :); (Transfer.discharge _ _
        (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q61 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q63 :)
      exact Transfer.doneClose _ _ q65); rename_i qc0; clear I μ c qc0 hf; intro I μ c _)
  exact μ.eval_mul ..

private theorem bounds_aux (f : I ⟶ᵢ ℝˢ) :
    (mass μ = 0 ∧ heval μ (fun i => f i) = 0) ∨
    (0 < mass μ ∧ ∃ i ∈ supp μ, ∃ j ∈ supp μ,
      mass μ * f i ≤ heval μ (fun i => f i) ∧ heval μ (fun i => f i) ≤ mass μ * f j) := by
  (suffices q0 : ∀ {I : Type u_1} (μ : FMeasure I) (f : I → ℝ), FMeasure.mass μ = 0 ∧ (μ.eval fun i => f i) = 0 ∨ 0 < FMeasure.mass μ ∧ ∃ i ∈ FMeasure.supp μ, ∃ j ∈ FMeasure.supp μ, (FMeasure.mass μ * f i ≤ μ.eval fun i => f i) ∧ (μ.eval
     fun i => f i) ≤ FMeasure.mass μ * f j from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := fixed ℝ
      let q14 := Arr I q8
      let q17 := opackOn (HFinset.pred (supp μ)) fun i => ieval f i
      have q104 := fun (q1 : ShelfModel.Stage) => have q102 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q100 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
        (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q7 (@Transfer.tr_std q4.stage Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :);
        have q99 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run i)) → ℝ) (q13 : Rep q11.stage f q12) => have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 I μ) _
        (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q11)) (@Rep.reidx _ _ _ μ q5 q6 q11)) :);
        have q16 := (Transfer.tr_eq _ _ (mass μ) _ _ _ q15 (@Transfer.tr_std q11.stage ℝ 0) :); have q27 := (fun (q18 : Obj.El I) (q19 : Reidx q11.stage) (q20 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run (q19.run i))))
        (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q11) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q22 (@Transfer.tr_std q19.stage Type ℝ) :); have q24 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) q14 _ f _ (fun i => q12 (q19.run i)) q23 (Rep.reidx q13 q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q18 _ q20 q24 q21 :); (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q8 f q18) _ q25 :) :); have q28 := (opackOn_rep _ _ (fun i => ieval f i) _ _ _ (Rep.reidx (Rep.reidx q3 q4) q11) (@Transfer.tr_std q11.stage Type ℝ) q27 (HFinset.pred (supp μ)) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q11.run i)) q29 (Rep.reidx q6 q11) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q14 _ q17 _ (fun i i_1 =>
        q12 i i_1) q30 q28 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I μ q17) _ q31 :); have q33 := (Transfer.tr_eq _ _ (heval μ fun i => ieval f i) _ _ _ q32 (@Transfer.tr_std q11.stage ℝ 0) :); have q89 := (fun
        (q34 : Obj.El I) (q35 : Reidx q11.stage) (q36 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run (q35.run i)))) (q37 : Rep q35.stage q34 q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q35) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I μ) _
        (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q38 (@Rep.reidx _ _ _ μ _ (Rep.reidx q6 q11) q35)) :); have q40 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q35.run i)))⟩) (fun i => FMeasure.supp (q5 (q11.run
        (q35.run i)))) q38 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q34 _ q36 q40 q37 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q41 :);
        have q53 := (@instMulHy._proof_1 ℝ Real.instMul (mass μ) (ieval f q34) :); have q87 := (fun (q43 : Obj.El I) (q44 : Reidx q35.stage) (q45 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run (q35.run (q44.run i)))))
        (q46 : Rep q44.stage q43 q45) => have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I μ) _ (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q35) q44)) (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ _ (Rep.reidx q6 q11) q35) q44)) :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q11) q35) q44 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run (q35.run (q44.run i)))))
        (@Transfer.Prog.models_empty q44.stage) q48 :); have q50 := (@Transfer.Prog.models_push q44.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q35.run (q44.run i))))⟩) (fun i => FMeasure.supp (q5 (q11.run (q35.run (q44.run i))))) q49 q47 :); have q51 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) I _ q43 _ q45 q50 q46 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q51 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 I μ) _
        (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q49 (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ _ (Rep.reidx q6 q11) q35) q44)) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (mass μ) _ (fun i => FMeasure.mass (q5 (q11.run
        (q35.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q49 (@Transfer.tr_std q44.stage Type ℝ) :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ f _ (fun i => q12 (q35.run (q44.run i))) q56 (Rep.reidx (Rep.reidx q13 q35) q44) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q34 _
        (fun i => q36 (q44.run i)) q57 (Rep.reidx q37 q44) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 f q34) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (ieval f q34) _ (fun i => q12
        (q35.run (q44.run i)) (q36 (q44.run i))) q55 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (mass μ * ieval f q34) _ (fun i => FMeasure.mass (q5 (q11.run (q35.run (q44.run i)))) * q12 (q35.run (q44.run i)) (q36
        (q44.run i))) (@Transfer.Prog.models_empty q44.stage) (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q60) :); have q72 := (fun (q62 : Obj.El I) (q63 : Reidx q44.stage) (q64 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run (q35.run (q44.run
        (q63.run i)))))) (q65 : Rep q63.stage q62 q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run (q35.run (q44.run (q63.run i))))))
        (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ _ _ I _ q48 q63) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q66 (@Transfer.tr_std q63.stage Type ℝ) :);
        have q68 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q35) q44) q63 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ f _ (fun i => q12 (q35.run (q44.run (q63.run i)))) q67 q68 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q62 _ q64 q69 q65 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 f q62) _ q70 :) :); have q73 := (opackOn_rep _ _ (fun i => ieval f i) _ _ (fun i i_1 =>
        q12 (q35.run (q44.run i)) i_1) q48 (@Transfer.tr_std q44.stage Type ℝ) q72 (HFinset.pred (supp μ)) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q11.run (q35.run
        (q44.run i)))) q49 (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ _ (Rep.reidx q6 q11) q35) q44) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q14 _ q17 _ (fun i i_1 => q12 (q35.run (q44.run i)) i_1) q74 q73 :);
        have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I μ q17) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (heval μ fun i => ieval f i) _ (fun i => (q5 (q11.run (q35.run (q44.run i)))).eval
        fun i_1 => q12 (q35.run (q44.run i)) i_1) q61 q76 :); have q78 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q77 :); have q79 := (@instMulHy._proof_1 ℝ Real.instMul (mass μ) (ieval f q43) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q43 _ q45 q57 q46 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 f q43) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _
        (ieval f q43) _ (fun i => q12 (q35.run (q44.run i)) (q45 i)) q55 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (heval μ fun i => ieval f i) _ (fun i => (q5 (q11.run (q35.run (q44.run i)))).eval fun i_1 => q12
        (q35.run (q44.run i)) i_1) (@Transfer.Prog.models_empty q44.stage) q76 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (mass μ * ieval f q43) _ (fun i => FMeasure.mass (q5 (q11.run (q35.run (q44.run i)))) * q12
        (q35.run (q44.run i)) (q45 i)) q83 (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q82) :); have q85 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q84 :); (Transfer.tr_and _ _ _ _ q52 (Transfer.tr_and _ _ _ _ q78 q85) :) :);
        have q88 := (@Transfer.tr_ex q35.stage I (fun i => q2 (q4.run (q11.run (q35.run i)))) (fun j => j ∈ supp μ ∧ (mass μ * ieval f q34 ≤ heval μ fun i => ieval f i) ∧ (heval μ fun i => ieval f i) ≤ mass μ * ieval f j) (fun i j =>
        j ∈ FMeasure.supp (q5 (q11.run (q35.run i))) ∧ (FMeasure.mass (q5 (q11.run (q35.run i))) * q12 (q35.run i) (q36 i) ≤ (q5 (q11.run (q35.run i))).eval fun i_1 => q12 (q35.run i) i_1) ∧ ((q5 (q11.run (q35.run i))).eval fun i_1 => q12
        (q35.run i) i_1) ≤ FMeasure.mass (q5 (q11.run (q35.run i))) * q12 (q35.run i) j) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q35) q87 :); (Transfer.tr_and _ _ _ _ q42 q88 :) :); have q90 := (@Transfer.tr_ex q11.stage I (fun i => q2
        (q4.run (q11.run i))) (fun i => i ∈ supp μ ∧ ∃ j ∈ supp μ, (mass μ * ieval f i ≤ heval μ fun i => ieval f i) ∧ (heval μ fun i => ieval f i) ≤ mass μ * ieval f j) (fun i i_1 => i_1 ∈ FMeasure.supp (q5
        (q11.run i)) ∧ ∃ j ∈ FMeasure.supp (q5 (q11.run i)), (FMeasure.mass (q5 (q11.run i)) * q12 i i_1 ≤ (q5 (q11.run i)).eval fun i_2 => q12 i i_2) ∧ ((q5 (q11.run i)).eval fun i_2 => q12 i i_2) ≤ FMeasure.mass (q5
        (q11.run i)) * q12 i j) (Rep.reidx (Rep.reidx q3 q4) q11) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℝ 0) :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (mass μ) _ (fun i => FMeasure.mass (q5 (q11.run i))) q91 q15 :); have q93 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q92 :);
        have q94 := (Transfer.tr_or _ _ _ _ (Transfer.tr_and _ _ _ _ q16 q33) (Transfer.tr_and _ _ _ _ q93 q90) :); have q97 := (fun (q95 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run q95))) (q5 (q11.run q95)) (q12 q95) :);
        (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q94 q97) :) :); (Transfer.discharge _ _ q14 _ _ q10 q99 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q102 :)
      exact Transfer.doneClose _ _ q104); clear I μ bounds_aux f; intro I μ f)
  rcases μ.mass_nonneg.eq_or_lt with e | e
  · left
    refine ⟨e.symm,?_⟩
    have h : μ.supp = ∅ := Finset.not_nonempty_iff_eq_empty.mp (by rw [μ.supp_nonempty_iff,← e]; simp)
    simp [μ.eval_eq,h]
  · right
    have h := μ.supp_nonempty_iff.mpr e
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image _ f h
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ f h
    refine ⟨e,i,hi,j,hj,?_,?_⟩
    · rw [← μ.eval_const]
      exact μ.mono_on hmin
    · rw [← μ.eval_const]
      exact μ.mono_on hmax

set_option maxHeartbeats 4000000 in
lemma eval_aeqNative {s : ℝˢ} (hm : mass μ ≼ₐ[s] 1)
    (hf : Native f) (hg : Native g) (h : ∀ i ∈ supp μ, f i =ₐ[s] g i) :
    heval μ f =ₐ[s] heval μ g := by
  have : Native (fun i => f i - g i) := by
    obtain ⟨_, rfl⟩ := hf.unpack
    obtain ⟨_, rfl⟩ := hg.unpack
    (suffices q0 : ∀ {I : Type u_1} (w w_1 : I → ℝ), ∃ (f' : I → ℝ), ∀ (i : I), w i - w_1 i = f' i from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q10 := Arr I (fixed ℝ)
        have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q53 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℝ) (q9 : Rep q7.stage qi1 q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
          (Type u_1)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q11
          (@Transfer.tr_std q7.stage Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q52 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run i)) → ℝ)
          (q16 : Rep q14.stage qi2 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
          (Rep.reidx q3 q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q17 (@Transfer.tr_std q14.stage Type ℝ) :); have q19 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q46 := (fun (q20 : Obj.El q10) (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q21.run i))) → ℝ) (q23 : Rep q21.stage q20 q22) => have q44 := (fun
          (q24 : Obj.El I) (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q21.run (q25.run i))))) (q27 : Rep q25.stage q24 q26) => have q28 := (@instSubHy._proof_1 ℝ Real.instSub (ieval qi1 q24)
          (ieval qi2 q24) :); have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q21) q25 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q7.run (q14.run
          (q21.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q30 (@Transfer.tr_std q25.stage Type ℝ) :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ qi1 _ (fun i => q8 (q14.run (q21.run (q25.run i)))) q31 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q21) q25) :); have q33 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) I _ q24 _ q26 q32 q27 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) qi1 q24) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval qi1 q24) _
          (fun i => q8 (q14.run (q21.run (q25.run i))) (q26 i)) (@Transfer.Prog.models_empty q25.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ qi2 _ (fun i => q15 (q21.run (q25.run i))) q31
          (@Rep.reidx _ q10 _ qi2 _ (@Rep.reidx _ q10 _ qi2 q15 q16 q21) q25) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q24 _ q26 q36 q27 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
          (fixed ℝ) qi2 q24) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval qi2 q24) _ (fun i => q15 (q21.run (q25.run i)) (q26 i)) q35 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q10 _ q20 _ (fun i => q22 (q25.run i)) q31 (@Rep.reidx _ q10 _ q20 q22 q23 q25) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q24 _ q26 q40 q27 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I (fixed ℝ) q20 q24) _ q41 :); (Transfer.tr_eq _ _ _ (ieval q20 q24) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q39) q42 :) :); (Transfer.tr_all _ _ (fun i => ieval qi1 i - ieval qi2 i = ieval q20 i)
          (fun i i_1 => q8 (q14.run (q21.run i)) i_1 - q15 (q21.run i) i_1 = q22 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q21) q44 :) :); have q47 := (Transfer.tr_ex q10 _ (fun f' =>
          ∀ (i : Obj.El I), ieval qi1 i - ieval qi2 i = ieval f' i) (fun i f' => ∀ (i_1 : q2 (q7.run (q14.run i))), q8 (q14.run i) i_1 - q15 i i_1 = f' i_1) q19 q46 :); have q50 := (fun (q48 : ShelfModel.Sample) => @q0 (q2 (q7.run
          (q14.run q48))) (q8 (q14.run q48)) (q15 q48) :); have q51 := (Transfer.finish (Native fun i => ieval qi1 i - ieval qi2 i) _ q47 q50 :); (Transfer.doneBase q14.stage _ q51 :) :); (Transfer.discharge _ _ q10 _ _ q13 q52 :) :);
          (Transfer.discharge _ _ q10 _ _ q6 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q54 :)
        exact Transfer.doneClose _ _ q56); rename_i qc1 qc0; clear I μ hm qc1 hf qc0 hg h; intro I _ _); exact ⟨_,fun _ => rfl⟩
  obtain ⟨r,e⟩ := this
  have b := bounds_aux μ r
  rw [← funext e, eval_subNative μ hf hg] at b
  rcases b with h0 | ⟨p,i,hi,j,hj,hb⟩
  · (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q11 := fun (q1 : ¬AlmostEq s (heval μ f) (heval μ g)) => have q7 := (fun (q6 : ¬Tropic.Cmp q4 s q5 (heval μ f - heval μ g)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q6) :); have q9 := (fun (q2 : ¬Tropic.Good q4 false false q5) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) q2 (@And.right _ _ h0) :); have q10 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q9) :); (Tropic.Step.pos_one _ q10 :)
     exact Classical.byContradiction q11)
  · have ei : f i - g i = r i := e i
    have ej : f j - g j = r j := e j
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.two q4
     let q6 := heval μ f - heval μ g
     let q7 := mass μ
     let q8 := f j - g j
     let q9 := q7 * q8
     let q10 := Tropic.Step.one q4
     have q11 := @Iff.mp _ (¬Tropic.Cmp q4 s q10 q8) (Iff.refl (¬Grow s 1 (f j - g j))) (h _ hj)
     let q18 := Tropic.Op.sub q4 q6 q9
     let q19 := f i - g i
     let q20 := q7 * q19
     let q21 := Tropic.Op.sub q4 q20 q6
     let q22 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q6) (Tropic.fork q4 2 (fun h => q18) fun h => q8)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q10)
       fun h => q7) (Tropic.fork q4 6 (fun h => q21) (Tropic.fork q4 7 (fun h => q20) fun h => q19))) }
     have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q22 4 q10 15 rfl rfl)
     have q24 := Tropic.Mag.ofUnit _ _ s _ (Tropic.Mag.negUnit _ _ _ q23)
     have q28 := fun (q26 : Tropic.Good q4 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q7) p (Tropic.Step.of_zero q4 q7 true q26)
     have q29 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 5 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q22 4 q10 15 rfl rfl) hm q28 (Tropic.Mag.rootMark q4 s)
     have q36 := Tropic.Lin.radd q4 q22 q21 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q22 6 q21 15 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q22 1 q6 15 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 15 7))
       (Tropic.spot_intro q4 q22 7 q20 15 rfl rfl) (Tropic.Op.subRow q4 q20 q6)
     have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q22 2 q18 15 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 15 rfl rfl) (Tropic.Op.subRow q4 q6 q9)
     have q38 := Tropic.Lin.rzPlus q4 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) q36 (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) q37
     have q40 := @Iff.mp _ (¬Tropic.Cmp q4 s q10 q19) (Iff.refl (¬Grow s 1 (f i - g i))) (h _ hi)
     have q47 := Tropic.checked q4 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 1))) 15 rfl rfl
     have q59 := @Iff.mp _ (Tropic.Good q4 true true q21) (Tropic.Op.leSub q4 q20 q6) (@And.left _ _ hb)
     have q60 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q4 q22 6 q21 15 rfl rfl) q59
     have q72 := Tropic.checked q4 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
     have q74 := fun (q1 : ¬AlmostEq s (heval μ f) (heval μ g)) => have q14 := (fun (q13 : ¬Tropic.Cmp q4 s q10 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14)
       (Tropic.Step.cmp_z _ _ _ _ q11) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 4 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 15 rfl rfl) (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q11)
       (Tropic.Mag.rootMark q4 s) :); have q34 := (fun (q2 : Tropic.Cmp q4 q5 q6 q9) => have q17 := (fun (q12 : Tropic.Good q4 false false q8) => Tropic.Step.cmp_link _ _ _ _ q2 q15 (Tropic.Step.prod_right q4 q7 q8 q9 rfl q12) :);
       have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q9 15 rfl rfl) q2 q15 (Tropic.Mag.twoMark q4 s) :); have q31 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q4 q22 s _ (@Tropic.Mag.ofMul q4 q22 q7 _ (@Tropic.spot_intro q4 q22 5 q7 15 rfl rfl) q8 _ (@Tropic.spot_intro q4 q22 3 q8 15 rfl rfl) q9 _ (@Tropic.spot_intro q4 q22 0 q9 15 rfl rfl) rfl
       (@Tropic.Step.cmp_link q4 q5 q6 q9 q2 q15))) _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) :); have q32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q24 _ q25) _ q31 :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q4 _ 3 q8 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) q11 q17 _ q32 (@Tropic.checked q4 q22 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :) :); have q43 := (Tropic.Lin.ofSmall q4 q22 false q6 true q9
       (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q22 0 q9 15 rfl rfl) q34 :); have q49 := (fun (q42 : ¬Tropic.Cmp q4 q5 q6 q18) => have q44 := (Tropic.Lin.ofSmall q4 q22 false q6 true q18 (Tropic.Pack.spot (Nat.pow 15 2))
       (Tropic.spot_intro q4 q22 2 q18 15 rfl rfl) q42 :); have q45 := (Tropic.Lin.plus q4 q22 false q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q44 :);
       have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q37) _ q45 :); (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q4 q22 1 q6 15 rfl rfl) _ q46 0 q47 q15 :) :); have q50 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q49) q15 :); have q56 := (fun (q39 : Tropic.Promo q4 false q18 q20) => have q52 := (fun (q41 : Tropic.Good q4 false false q19) => Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q39) q50
       (Tropic.Step.prod_right q4 q7 q19 q20 rfl q41) :); have q53 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.ofUnit q4 q22 s _ (@Tropic.Mag.ofMul q4 q22 q7 _ (Tropic.spot_intro q4 q22 5 q7 15 rfl rfl) q19 _
       (Tropic.spot_intro q4 q22 8 q19 15 rfl rfl) q20 _ (Tropic.spot_intro q4 q22 7 q20 15 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q5 q18 q20 (Tropic.Step.promo_cmp _ _ _ _ q39) q50))) :); have q54 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q24 _ q53) _ (@Tropic.Mag.plus q4 q22 s _ q29 _ (@Tropic.Mag.plus q4 q22 s _ (@Tropic.Mag.weak q4 q22 s q5 q6 _ (Tropic.spot_intro q4 q22 1 q6 15 rfl rfl) q18 _ (Tropic.spot_intro q4 q22 2 q18 15 rfl rfl)
       (Classical.byContradiction q49) q15 (Tropic.Mag.twoMark q4 s)) _ (@Tropic.Mag.weak q4 q22 s q5 q18 _ (Tropic.spot_intro q4 q22 2 q18 15 rfl rfl) q20 _ (Tropic.spot_intro q4 q22 7 q20 15 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q39) q50 (Tropic.Mag.twoMark q4 s)))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 8 q19 15 rfl rfl) _ _ (Tropic.spot_intro q4 q22 4 q10 15 rfl rfl) q40 q52 _ q54
       (@Tropic.checked q4 q22 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q22 7 q20 15 rfl rfl) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q18 _ q38) (Tropic.Pack.spot (Nat.pow 15 7)) q57 :); have q66 := (fun (q63 : Tropic.Good q4 true false q18) => have q64 := (Tropic.Step.sign_zero _ _ q63 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q6 q9)
       (@And.right _ _ hb)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q15 q64 :) :); have q68 := (fun (q35 : ¬Tropic.Promo q4 true q18 q9) => have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q4 q22 0 q9 15 rfl rfl) q35 :); have q62 := (Tropic.Lin.plus q4 q22 true q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q61 :);
       (Tropic.Lin.finish q4 q22 true q18 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q4 q22 2 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))
       (Tropic.Lin.plus _ _ _ _ _ q58 _ q62) 0 (@Tropic.checked q4 q22 _ 15 rfl rfl) q66 :) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q22 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q22 2 q18 15 rfl rfl) (Classical.byContradiction q49) q15 (Tropic.Mag.rootMark q4 q5) :); have q71 := (Tropic.Mag.weak _ _ _ q5 _ _
       (Tropic.spot_intro q4 q22 2 q18 15 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q9 15 rfl rfl) q69 q50 (Tropic.Mag.rootMark q4 q5) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 0 q9 15 rfl rfl) _ _
       (Tropic.spot_intro q4 q22 1 q6 15 rfl rfl) q34 (Tropic.Step.cmp_link _ q5 _ _ q69 q50) _ (Tropic.Mag.plus _ _ _ _ q70 _ q71) q72 :); (Tropic.Mag.finish _ _ q73 :)
     exact Classical.byContradiction q74)

end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}
variable {I : NSA.Obj.{0}}


set_option maxHeartbeats 4000000 in
def density (X Y : z.Land p I) (c : z.Cell p) : ℝˢ :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
    (delta% ρ.2))) × Type) × Atlas.Land ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% ρ.2)) × Atlas.Land ((delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2)) × Atlas.Chip ((delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)))
    (fun ρ => ℝ) (fun ρ => Atlas.len (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Atlas.Land
    ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% ρ.2)) × Atlas.Land ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2))
    (delta% (delta% ρ.1).2)) (fun ρ => Atlas.Chip ((delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2))) (chip z p) (Transfer.Prog.push
    ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Atlas.Land
    ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% ρ.2)) (fun ρ => Atlas.Land ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2))
    (delta% (delta% ρ.1).2)) (parcel z p I) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
    (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) (fun ρ => Atlas.Land ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% ρ.2)) (parcel z p I) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z)
    (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
    ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6))
    (maps z)) I) X) Y) c) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q4 := fixed StationField
       have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q76 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q74 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) => have q12 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q11 q8 :); have q72 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q9 q12 q10 :);
         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q71 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7
         (q15.run i)) (q9 (q15.run i))) (q17 : Rep q15.stage (maps z) q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
         (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run i)) q20 (Rep.reidx q6 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
         (fun i => q7 (q15.run i)) q21 (Rep.reidx q8 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q9 (q15.run i)) q22 (Rep.reidx q10 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
         (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q16 q23 q17 :); have q69 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q15.stage I q18) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ I _ q18 q24 q19 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q25 :); have q67 := (fun (q27 : Reidx q15.stage)
         (q28 : (i : ShelfModel.Sample) → Atlas.Land (q16 (q27.run i) (q5 (q15.run (q27.run i)))) (q18 (q27.run i))) (q29 : Rep q27.stage X q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
         (q15.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q3 q15) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q27.run i))) q30 (Rep.reidx
         (Rep.reidx q6 q15) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q15.run (q27.run i))) q31 (Rep.reidx (Rep.reidx q8 q15) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
         ℝ) (fixed ℝ) _ z.bar _ (fun i => q9 (q15.run (q27.run i))) q32 (Rep.reidx (Rep.reidx q10 q15) q27) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _
         (fun i => q16 (q27.run i)) q33 (@Rep.reidx _ _ _ _ q16 q17 q27) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q18 (q27.run i)) q34 (Rep.reidx q19 q27) :);
         have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q35 :); have q65 := (fun (q37 : Reidx q27.stage) (q38 : (i : ShelfModel.Sample) → Atlas.Land (q16 (q27.run (q37.run i)) (q5 (q15.run
         (q27.run (q37.run i))))) (q18 (q27.run (q37.run i)))) (q39 : Rep q37.stage Y q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q15.run (q27.run (q37.run i))))
         (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q27) q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q27.run (q37.run i)))) q40
         (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q27) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q15.run (q27.run (q37.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q8 q15) q27) q37) :);
         have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q15) q27) q37 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q9 (q15.run (q27.run (q37.run i)))) q42 q43 :);
         have q45 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q16 (q27.run (q37.run i))) q44 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q16 q17 q27) q37) :);
         have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q45 :); have q64 := (fun (q47 : Reidx q37.stage) (q48 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q27.run (q37.run (q47.run i))) (q5 (q15.run
         (q27.run (q37.run (q47.run i))))))) (q49 : Rep q47.stage c q48) => have q50 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q15) q27) q37) q47 :); have q51 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q27) q37) q47 :);
         have q52 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q27) q37) q47 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q15.run (q27.run (q37.run (q47.run i)))))
         (@Transfer.Prog.models_empty q47.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q27.run (q37.run (q47.run i))))) q53 q51 :);
         have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q15.run (q27.run (q37.run (q47.run i))))) q54 q50 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q9
         (q15.run (q27.run (q37.run (q47.run i))))) q55 (Rep.reidx q43 q47) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q16 (q27.run (q37.run
         (q47.run i)))) q56 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q16 q17 q27) q37) q47) :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q19 q27) q37) q47 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ I _ (fun i => q18 (q27.run (q37.run (q47.run i)))) q57 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (parcel z p I) _ X _ (fun i => q28 (q37.run
         (q47.run i))) q59 (@Rep.reidx _ _ _ X _ (@Rep.reidx _ _ _ X q28 q29 q37) q47) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (parcel z p I) _ Y _ (fun i => q38 (q47.run i)) q60
         (@Rep.reidx _ _ _ Y q38 q39 q47) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q48 q61 q49 :); have q63 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
         Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℝ) _ q62 (@Transfer.tr_std q47.stage Type ℝ) :); (Transfer.doneBase q47.stage _ q63 :) :); (Transfer.discharge _ _ (chip z p) _ _ q46 q64 :) :); (Transfer.discharge _ _
         (parcel z p I) _ _ q36 q65 :) :); (Transfer.discharge _ _ (parcel z p I) _ _ q26 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage (Type 1) Type) q69 :) :); (Transfer.discharge _ _
         (atlases z) _ _ q14 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type Nat.Primes) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q78 :)
       exact Transfer.doneClose _ _ q80)) / c.freq / z.area

def vol (X Y : z.Land p I) : ℝˢ :=
  heval (z.cloud p) (z.density X Y)

def multiple (I : NSA.Obj.{0}) : ℝˢ :=
  hcard I / (hcard z.L : ℝˢ)

omit [PrismAPI] in
lemma multiple_L : z.multiple z.L = 1 := by unfold multiple; exact div_self (by (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q2 : (Hy ℝ) := hnatCast (hcard z.L)
                                                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                 have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (Tropic.Step.one q5) q2) (Tropic.fork q5 1 (fun h => q2)
                                                                                   fun h => Tropic.Step.one q5) }) 1 q2 7 rfl rfl
                                                                                 have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (Tropic.Step.one q5) q2) (Tropic.fork q5 1 (fun h => q2)
                                                                                   fun h => Tropic.Step.one q5) }) 0 (Tropic.Op.sub q5 (Tropic.Step.one q5) q2) 7 rfl rfl
                                                                                 have q11 := @Iff.mp (1 ≤ q2) (Tropic.Good q5 true true (Tropic.Op.sub q5 (Tropic.Step.one q5) q2)) (Tropic.Op.leSub q5 (Tropic.Step.one q5) q2)
                                                                                   (Settings.lge z.toSettings)
                                                                                 have q12 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q5) _ _ _ q10 q11
                                                                                 have q14 := Tropic.Lin.ofZero _ _ true (Tropic.Step.one q5) _ (@Tropic.Lin.radd q5 _ _ _ q10 q2 _ q8 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl)
                                                                                   (@Tropic.Op.subRow q5 _ q2))
                                                                                 have q16 := fun (q1 : ¬q2 ≠ 0) => have q6 := (fun (q3 : ¬Tropic.Good q5 false false q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :);
                                                                                   have q7 := (Tropic.Step.of_zero q5 q2 true (Classical.byContradiction q6) :); have q9 := (Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q5) _ _ _ q8 q7 :);
                                                                                   have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q12 :);
                                                                                   (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q13) 0 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                      (Tropic.Step.pos_one q5) :)
                                                                                 exact Classical.byContradiction q16))

lemma density_nonneg (X Y : z.Land p I) (c : z.Cell p) : 0 ≤ z.density X Y c := by
  refine div_nonneg (div_nonneg ?_ (by (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1
                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                        let q4 := Tropic.Step.one q3
                                        let q5 := Tropic.Op.sub q3 q4 (Cell.lo c)
                                        let q6 := Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)
                                        let q7 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => q6) fun h =>
                                          Cell.freq c)) }
                                        have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q7 1 (Cell.lo c) 11 rfl rfl) _ _ (Tropic.spot_intro q3 q7 2 q4 11 rfl rfl)
                                          (Tropic.Op.subRow q3 q4 (Cell.lo c))
                                        have q9 := Tropic.spot_intro q3 q7 4 (Cell.freq c) 11 rfl rfl
                                        have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 3 q6 11 rfl rfl) _ _ q9 _ _ (Tropic.spot_intro q3 q7 1 (Cell.lo c) 11 rfl rfl) (Tropic.Op.subRow q3 (Cell.lo c) (Cell.freq c))
                                        have q11 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q10)
                                        have q14 := @Iff.mp (1 ≤ Cell.lo c) (Tropic.Good q3 true true q5) (Tropic.Op.leSub q3 q4 (Cell.lo c)) (@And.left _ _ (@Cell.frequencies qi1 z p c))
                                        have q15 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q7 0 q5 11 rfl rfl) q14
                                        have q16 := @Iff.mp _ (Tropic.Good q3 true true q6) (Tropic.Op.leSub q3 (Cell.lo c) (Cell.freq c)) (@And.left _ _ (@And.right _ _ (@Cell.frequencies qi1 z p c)))
                                        have q17 := Tropic.Lin.ofGood q3 q7 true q4 true q6 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q3 q7 3 q6 11 rfl rfl) q16
                                        have q18 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q17
                                        have q20 := fun (q1 : ¬0 ≤ Cell.freq c) => have q12 := (Tropic.Lin.ofGood q3 q7 true q4 true (Cell.freq c) (Tropic.Pack.spot (Nat.pow 11 4)) q9 (Tropic.Step.sign_cover q3 (Cell.freq c) q1) :);
                                          have q13 := (Tropic.Lin.plus q3 q7 true q4 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 11 1))))) q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q12 :);
                                          (Tropic.Lin.finish q3 q7 true q4 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q3 q7 _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                        exact Classical.byContradiction q20))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                    let q6 : (Hy ℝ) := hnatCast z.n
                                                                                    have q8 := fun (q5 : ¬Tropic.Good q4 true false q6) => @Iff.mp (q6 > 0) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q6)
                                                                                      (@And.left _ _ (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q5)
                                                                                    let q9 := NF.dg z.k * hnatCast (hcard z.L)
                                                                                    let q10 := q9 * q6
                                                                                    have q15 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) (NF.dg z.k)) (Tropic.fork q4 1
                                                                                      (fun h => NF.dg z.k) fun h => Tropic.Step.one q4) }) 1 (NF.dg z.k) 7 rfl rfl
                                                                                    have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) (NF.dg z.k)) (Tropic.fork q4 1
                                                                                      (fun h => NF.dg z.k) fun h => Tropic.Step.one q4) }) 0 (Tropic.Op.sub q4 (Tropic.Step.one q4) (NF.dg z.k)) 7 rfl rfl
                                                                                    have q18 := Tropic.Op.leSub q4 (Tropic.Step.one q4) (NF.dg z.k)
                                                                                    have q19 := @Iff.mp (1 ≤ NF.dg z.k) (Tropic.Good q4 true true (Tropic.Op.sub q4 (Tropic.Step.one q4) (NF.dg z.k))) q18 (NF.dg_ge z.k)
                                                                                    have q20 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q4) _ _ _ q17 q19
                                                                                    have q24 := fun (q1 : ¬0 ≤ area z) => have q14 := (fun (q2 : Tropic.Good q4 true false (NF.dg z.k)) => have q11 := (Tropic.Step.prod_sign q4 (NF.dg z.k)
                                                                                      (hnatCast (hcard z.L)) q9 rfl false false q2 (trop_hnatCast (hcard z.L)) :); have q12 := (Tropic.Step.prod_sign q4 q9 q6 q10 (@Eq.refl (Obj.El
                                                                                      (fixed ℝ)) q10) false false q11 (Classical.byContradiction q8) :); have q13 := (Tropic.Step.prod_sign q4 q10 q6 (ent z * q6) rfl false false q12
                                                                                      (Classical.byContradiction q8) :); (q1 q13 :) :); have q16 := (Tropic.Lin.ofGood _ _ true (Tropic.Step.one q4) true _ _ q15
                                                                                      (Tropic.Step.sign_cover _ _ q14) :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q16 (Tropic.Pack.swap
                                                                                      (Tropic.Pack.spot (Nat.pow 7 0))) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _
                                                                                      (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl)
                                                                                      (@Tropic.Op.subRow _ _ _))) _ q21 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q22 0 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                                                                                                               (Tropic.Step.pos_one q4) :)
                                                                                    exact Classical.byContradiction q24))
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} (X Y : Atlas.Land (capture_3 p) I) (c : Atlas.Chip
     (capture_3 p)), 0 ≤ Atlas.len X Y c from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q11 := fixed ℝ
      let q19 := atlases z
      let q20 := maps z
      let q23 := GermKit.U.standard Type
      let q34 := parcel z p I
      have q132 := fun (q56 : ShelfModel.Stage) => have q130 := (fun (q57 : ShelfModel.Sample → StationField) (q58 : Rep q56 z.k q57) => have q65 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q57
        (@Transfer.Prog.models_empty q56) q58 :); have q128 := (fun (q59 : ShelfModel.Sample → Nat.Primes) (q60 : Rep q56 p q59) => have q126 := (fun (q61 : ShelfModel.Sample → ℕ) (q62 : Rep q56 z.n q61) =>
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q61 q65 q62 :); have q124 := (fun (q63 : ShelfModel.Sample → ℝ) (q64 : Rep q56 z.bar q63) => have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ q63 q66 q64 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q67 :); have q123 := (fun (q69 : Reidx q56)
        (q70 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q57 (q69.run i)) p (q61 (q69.run i)) (q63 (q69.run i))) (q71 : Rep q69.stage q20 q70) => have q74 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
        (fun i => q57 (q69.run i)) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx q58 q69) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q59 (q69.run i)) q74 (Rep.reidx q60 q69) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q61 (q69.run i)) q75 (Rep.reidx q62 q69) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q63 (q69.run i)) q76
        (Rep.reidx q64 q69) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q70 q77 q71 :); have q121 := (fun (q72 : ShelfModel.Sample → Type) (q73 : Rep q69.stage I q72) =>
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ q72 q78 q73 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q79 :); have q120 := (fun (q81 : Reidx q69.stage)
        (q82 : (i : ShelfModel.Sample) → Atlas.Land (q70 (q81.run i) (q59 (q69.run (q81.run i)))) (q72 (q81.run i))) (q83 : Rep q81.stage X q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q57
        (q69.run (q81.run i))) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx (Rep.reidx q58 q69) q81) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q59 (q69.run (q81.run i))) q84 (Rep.reidx
        (Rep.reidx q60 q69) q81) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q61 (q69.run (q81.run i))) q85 (Rep.reidx (Rep.reidx q62 q69) q81) :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ (fun i => q63 (q69.run (q81.run i))) q86 (Rep.reidx (Rep.reidx q64 q69) q81) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q70
        (q81.run i)) q87 (@Rep.reidx _ q19 _ q20 q70 q71 q81) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q72 (q81.run i)) q88 (Rep.reidx q73 q81) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q89 :); have q119 := (fun (q91 : Reidx q81.stage) (q92 : (i : ShelfModel.Sample) → Atlas.Land (q70 (q81.run (q91.run i)) (q59 (q69.run (q81.run (q91.run i))))) (q72 (q81.run (q91.run i))))
        (q93 : Rep q91.stage Y q92) => have q94 := (Rep.reidx (Rep.reidx (Rep.reidx q62 q69) q81) q91 :); have q95 := (Rep.reidx (Rep.reidx (Rep.reidx q58 q69) q81) q91 :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q57 (q69.run (q81.run (q91.run i)))) (@Transfer.Prog.models_empty q91.stage) q95 :); have q97 := (Rep.reidx (Rep.reidx (Rep.reidx q60 q69) q81) q91 :); have q98 := (Transfer.Prog.models_push _
        (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q59 (q69.run (q81.run (q91.run i)))) q96 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q61 (q69.run (q81.run (q91.run i)))) q98 q94 :);
        have q100 := (Rep.reidx (Rep.reidx (Rep.reidx q64 q69) q81) q91 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q63 (q69.run (q81.run (q91.run i)))) q99 q100 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q70 (q81.run (q91.run i))) q101 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q70 q71 q81) q91) :);
        have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q102 :); have q118 := (fun (q104 : Reidx q91.stage) (q105 : (i : ShelfModel.Sample) → Atlas.Chip (q70 (q81.run (q91.run (q104.run i))) (q59
        (q69.run (q81.run (q91.run (q104.run i))))))) (q106 : Rep q104.stage c q105) => have q107 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q57 (q69.run (q81.run (q91.run (q104.run i)))))
        (@Transfer.Prog.models_empty q104.stage) (Rep.reidx q95 q104) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q59 (q69.run (q81.run (q91.run (q104.run i))))) q107 (Rep.reidx q97 q104) :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q61 (q69.run (q81.run (q91.run (q104.run i))))) q108 (Rep.reidx q94 q104) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q63 (q69.run (q81.run (q91.run (q104.run i))))) q109 (Rep.reidx q100 q104) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q70 (q81.run (q91.run
        (q104.run i)))) q110 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q70 q71 q81) q91) q104) :); have q112 := (Rep.reidx (Rep.reidx (Rep.reidx q73 q81) q91) q104 :);
        have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q72 (q81.run (q91.run (q104.run i)))) q111 q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ X _
        (fun i => q82 (q91.run (q104.run i))) q113 (@Rep.reidx _ q34 _ X _ (@Rep.reidx _ q34 _ X q82 q83 q91) q104) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ Y _ (fun i => q92
        (q104.run i)) q114 (@Rep.reidx _ q34 _ Y q92 q93 q104) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q105 q115 q106 :); have q117 := (Transfer.Prog.fits _ (fun ρ =>
        ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) _ q11 _ q116 (@Transfer.tr_std q104.stage Type ℝ) :); (Transfer.doneBase q104.stage _ q117 :) :); (Transfer.discharge _ _ (chip z p) _ _ q103 q118 :) :);
        (Transfer.discharge _ _ q34 _ _ q90 q119 :) :); (Transfer.discharge _ _ q34 _ _ q80 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69.stage (Type 1) Type) q121 :) :);
        (Transfer.discharge _ _ q19 _ _ q68 q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type ℝ) q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type ℕ) q126 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type Nat.Primes) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 1) StationField) q130 :)
      let q147 := Transfer.Prog.push ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q23 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) I) X) Y) c
      have q148 := Transfer.doneClose _ _ q132
      have q171 := fun (q1 : ShelfModel.Stage) => have q169 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q167 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q165 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q163 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q9 q13 q10 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q162 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7
        (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage q20 q17) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run i)) q24 (Rep.reidx q6 q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run i)) q25
        (Rep.reidx q8 q16) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q26 (Rep.reidx q10 q16) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q17 q27 q18 :); have q160 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q16.stage I q21) => have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q23 _ I _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q29 :); have q159 := (fun (q31 : Reidx q16.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Land (q17
        (q31.run i) (q5 (q16.run (q31.run i)))) (q21 (q31.run i))) (q33 : Rep q31.stage X q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run i)))
        (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q16) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run i))) q35 (Rep.reidx
        (Rep.reidx q6 q16) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q8 q16) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run i))) q37 (Rep.reidx (Rep.reidx q10 q16) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17
        (q31.run i)) q38 (@Rep.reidx _ q19 _ q20 q17 q18 q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run i)) q39 (Rep.reidx q22 q31) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q40 :); have q158 := (fun (q42 : Reidx q31.stage) (q43 : (i : ShelfModel.Sample) → Atlas.Land (q17 (q31.run (q42.run i)) (q5 (q16.run (q31.run (q42.run i))))) (q21 (q31.run (q42.run i))))
        (q44 : Rep q42.stage Y q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q16) q31) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q31) q42) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q31) q42) :); have q48 := (Rep.reidx (Rep.reidx
        (Rep.reidx q10 q16) q31) q42 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run i)))) q47 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run i))) q49 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q31) q42) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q50 :); have q157 := (fun (q52 : Reidx q42.stage) (q53 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q31.run (q42.run (q52.run i))) (q5 (q16.run (q31.run (q42.run (q52.run i)))))))
        (q54 : Rep q52.stage c q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q52.stage) (@Transfer.tr_std q52.stage ℝ 0) :); have q133 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q16) q31) q42) q52 :); have q134 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q31) q42) q52 :); have q135 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q31) q42) q52 :);
        have q136 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run (q52.run i))))) (@Transfer.Prog.models_empty q52.stage) q135 :); have q137 := (Transfer.Prog.models_push _
        (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run (q52.run i))))) q136 q134 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run
        (q52.run i))))) q137 q133 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run (q52.run i))))) q138 (Rep.reidx q48 q52) :); have q140 := (Transfer.Prog.models_push _
        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run (q52.run i)))) q139 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q31) q42) q52) :);
        have q141 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q31) q42) q52 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run (q42.run (q52.run i)))) q140 q141 :);
        have q143 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ X _ (fun i => q32 (q42.run (q52.run i))) q142 (@Rep.reidx _ q34 _ X _ (@Rep.reidx _ q34 _ X q32 q33 q42) q52) :);
        have q144 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ Y _ (fun i => q43 (q52.run i)) q143 (@Rep.reidx _ q34 _ Y q43 q44 q52) :); have q145 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q53 q144 q54 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q132) _ q145 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _
        (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) q147 q11 q148) _ (fun i => Atlas.len (q32 (q42.run (q52.run i))) (q43 (q52.run i)) (q53 i)) q55 q146 :);
        have q150 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q149 :); have q155 := (fun (q151 : ShelfModel.Sample) => let q152 := (q31.run (q42.run (q52.run q151)) :); let q153 := (q16.run q152 :); (@q0 (q2 q153) (q5 q153)
        (q7 q153) (q9 q153) (q17 q152) (q21 q152) (q32 (q42.run (q52.run q151))) (q43 (q52.run q151)) (q53 q151) :) :); (Transfer.doneBase q52.stage _ (Transfer.finish _ _ q150 q155) :) :); (Transfer.discharge _ _
        (chip z p) _ _ q51 q157 :) :); (Transfer.discharge _ _ q34 _ _ q41 q158 :) :); (Transfer.discharge _ _ q34 _ _ q30 q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage (Type 1) Type) q160 :) :);
        (Transfer.discharge _ _ q19 _ _ q15 q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q165 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q167 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q169 :)
      exact Transfer.doneClose _ _ q171); clear p I density_nonneg X Y c; intro capture p capture capture capture I X Y c); exact c.P.len_nonneg ..

lemma legal_density : Legal (@density _ z) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => Transfer.Prog.plot_read
                                                   ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 / ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
  (legal_auto Transfer.Prog.empty J_4) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 / ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
  (legal_auto Transfer.Prog.empty J_4) (Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
  (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
  (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (Transfer.Prog.plot_push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
  (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (Transfer.Prog.plot_push
  ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (Transfer.Prog.plot_push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
  (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (legal_auto z.n J_4)) (legal_auto z.bar J_4)) (legal_auto (maps z) J_4)) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
  (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a_4))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Chip (ρ.2 ρ.1.1.1.2)) (fun ρ => ℝ) (fun ρ => (Atlas.Chip.cell ρ.2).b) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (Transfer.Prog.plot_push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (legal_auto z.n J_4)) (legal_auto z.bar J_4)) (legal_auto (maps z) J_4)) a_4))))) (legal_auto (area z) J_4))

set_option maxHeartbeats 4000000 in
lemma legal_vol : Legal (@vol _ z) := by
  have e : @vol _ z = fun {p I} (X Y : z.Land p I) =>
      Transfer.Prog.read ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
        (delta% ρ.2))) × Type) × Atlas.Land ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% ρ.2)) × Atlas.Land ((delta% (delta% (delta% ρ.1).1).2)
        (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2)) × Type) (fun ρ => ℝ) (fun ρ => (Atlas.measure ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
        (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2))).eval fun c => Atlas.len (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ
        (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).1).2).K) * Nat.cast (Nat.card (delta% ρ.2)) * Nat.cast
        (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) * Nat.cast (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2))) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Atlas.Land
        ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% ρ.2)) × Atlas.Land ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2))
        (delta% (delta% ρ.1).2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
        (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Atlas.Land ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% ρ.2)) (fun ρ => Atlas.Land
        ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2)) (parcel z p I) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) (fun ρ => Atlas.Land
        ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% ρ.2)) (parcel z p I) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
        (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9))
        (delta% z.toSettings.6)) (maps z)) I) X) Y) (delta% z.toSettings.12)) (fixed ℝ) (by
          (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1
           have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
             (@Transfer.Prog.models_empty q1) q3 :); have q64 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q4 q8 q5 :); have q62 := (fun
             (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 z.bar q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
             (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q10 :); have q61 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q12.run i)) p (q4 (q12.run i)) (q6 (q12.run i))) (q14 : Rep q12.stage
             (maps z) q13) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q59 := (fun
             (q15 : ShelfModel.Sample → Nat.Primes) (q16 : Rep q12.stage p q15) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q15 q21 q16 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
             (fixed ℕ) _ z.n _ (fun i => q4 (q12.run i)) q22 (Rep.reidx q5 q12) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run i)) q23 (Rep.reidx q7 q12) :);
             have q25 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q13 q24 q14 :); have q57 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q12.stage z.L q17) =>
             have q55 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q12.stage I q19) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q19 q25 q20 :); have q27 := (Transfer.Prog.rep_readType _
             (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q26 :); have q53 := (fun (q28 : Reidx q12.stage) (q29 : (i : ShelfModel.Sample) → Atlas.Land (q13 (q28.run i) (q15 (q28.run i))) (q19 (q28.run i)))
             (q30 : Rep q28.stage X q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx
             (Rep.reidx q3 q12) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q15 (q28.run i)) q31 (Rep.reidx q16 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
             (fixed ℕ) _ z.n _ (fun i => q4 (q12.run (q28.run i))) q32 (Rep.reidx (Rep.reidx q5 q12) q28) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run (q28.run i))) q33 (Rep.reidx
             (Rep.reidx q7 q12) q28) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q13 (q28.run i)) q34 (@Rep.reidx _ _ _ _ q13 q14 q28) :);
             have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q19 (q28.run i)) q35 (Rep.reidx q20 q28) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
             (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q36 :); have q51 := (fun (q38 : Reidx q28.stage) (q39 : (i : ShelfModel.Sample) → Atlas.Land (q13 (q28.run (q38.run i)) (q15 (q28.run (q38.run i)))) (q19 (q28.run (q38.run i))))
             (q40 : Rep q38.stage Y q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run (q28.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx
             (Rep.reidx (Rep.reidx q3 q12) q28) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q15 (q28.run (q38.run i))) q41 (Rep.reidx (Rep.reidx q16 q28) q38) :);
             have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q4 (q12.run (q28.run (q38.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q28) q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
             ℝ) (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run (q28.run (q38.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q7 q12) q28) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)
             (atlases z) _ (maps z) _ (fun i => q13 (q28.run (q38.run i))) q44 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q13 q14 q28) q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
             (fun i => q19 (q28.run (q38.run i))) q45 (Rep.reidx (Rep.reidx q20 q28) q38) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (parcel z p I) _ X _ (fun i => q29 (q38.run i)) q46
             (@Rep.reidx _ _ _ X q29 q30 q38) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (parcel z p I) _ Y _ q39 q47 q40 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type)
             (GermKit.U.standard Type) _ z.L _ (fun i => q17 (q28.run (q38.run i))) q48 (Rep.reidx (Rep.reidx q18 q28) q38) :); have q50 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Atlas.measure (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2)).eval
             fun c => Atlas.len ρ.1.1.2 ρ.1.2 c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ ρ.1.1.1.1.1.1.1.1.2.K) * Nat.cast (Nat.card ρ.2) * Nat.cast ρ.1.1.1.1.1.1.2 * Nat.cast ρ.1.1.1.1.1.1.2)) _ (fixed ℝ) _ q49
             (@Transfer.tr_std q38.stage Type ℝ) :); (Transfer.doneBase q38.stage _ q50 :) :); (Transfer.discharge _ _ (parcel z p I) _ _ q37 q51 :) :); (Transfer.discharge _ _ (parcel z p I) _ _ q27 q53 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage (Type 1) Type) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage (Type 1) Type) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _
             (@Transfer.tr_std q12.stage Type Nat.Primes) q59 :) :); (Transfer.discharge _ _ (atlases z) _ _ q11 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
             (@Transfer.tr_std q1 Type ℕ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q66 :)
           exact Transfer.doneClose _ _ q68)) := by
    funext p I X Y; (suffices q0 : ∀ (capture : StationField) (p : Nat.Primes) (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (I : Type) (X Y : Atlas.Land (capture_3 p) I)
                       (capture_4 : Type), ((Atlas.measure (capture_3 p)).eval fun x => Atlas.len X Y x / (Atlas.Chip.cell x).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
                       (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1)) = (Atlas.measure (capture_3 p)).eval fun c => Atlas.len X Y c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
                       (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1
                        let q4 := fixed StationField
                        let q5 := z.k
                        let q12 := fixed ℝ
                        let q20 := atlases z
                        let q21 := maps z
                        let q24 := GermKit.U.standard Type
                        let q35 := parcel z p I
                        let q48 := chip z p
                        let q49 := opackOn (HFinset.pred (HMeasure.supp (cloud z p))) (density z X Y)
                        let q166 : (Hy ℝ) := hnatCast z.n
                        let q167 := hcard z.L
                        let q168 : (Hy ℝ) := hnatCast q167
                        let q169 := NF.dg q5 * q168
                        have q170 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q168
                        have q258 := fun (q190 : ShelfModel.Stage) => have q256 := (fun (q191 : ShelfModel.Sample → StationField) (q192 : Rep q190 q5 q191) => have q197 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q191
                          (@Transfer.Prog.models_empty q190) q192 :); have q254 := (fun (q193 : ShelfModel.Sample → ℕ) (q194 : Rep q190 z.n q193) => have q198 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q193 q197 q194 :);
                          have q252 := (fun (q195 : ShelfModel.Sample → ℝ) (q196 : Rep q190 z.bar q195) => have q199 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q195 q198 q196 :); have q200 := (Transfer.Prog.rep_readType _
                          (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q199 :); have q251 := (fun (q201 : Reidx q190) (q202 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q191 (q201.run i)) p (q193 (q201.run i)) (q195
                          (q201.run i))) (q203 : Rep q201.stage q21 q202) => have q210 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q191 (q201.run i)) (@Transfer.Prog.models_empty q201.stage)
                          (Rep.reidx q192 q201) :); have q249 := (fun (q204 : ShelfModel.Sample → Nat.Primes) (q205 : Rep q201.stage p q204) => have q211 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q204 q210 q205 :);
                          have q212 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q193 (q201.run i)) q211 (Rep.reidx q194 q201) :); have q213 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i =>
                          q195 (q201.run i)) q212 (Rep.reidx q196 q201) :); have q214 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ q202 q213 q203 :); have q247 := (fun
                          (q206 : ShelfModel.Sample → Type) (q207 : Rep q201.stage z.L q206) => have q245 := (fun (q208 : ShelfModel.Sample → Type) (q209 : Rep q201.stage I q208) => have q215 := (Transfer.Prog.models_push _ (fun ρ =>
                          Type) q24 _ I _ q208 q214 q209 :); have q216 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q215 :); have q244 := (fun (q217 : Reidx q201.stage)
                          (q218 : (i : ShelfModel.Sample) → Atlas.Land (q202 (q217.run i) (q204 (q217.run i))) (q208 (q217.run i))) (q219 : Rep q217.stage X q218) => have q220 := (Transfer.Prog.models_push _ (fun ρ =>
                          StationField) q4 _ z.k _ (fun i => q191 (q201.run (q217.run i))) (@Transfer.Prog.models_empty q217.stage) (Rep.reidx (Rep.reidx q192 q201) q217) :); have q221 := (Transfer.Prog.models_push _ (fun ρ =>
                          Nat.Primes) hPrimes _ p _ (fun i => q204 (q217.run i)) q220 (Rep.reidx q205 q217) :); have q222 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q193 (q201.run (q217.run i))) q221 (Rep.reidx
                          (Rep.reidx q194 q201) q217) :); have q223 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q195 (q201.run (q217.run i))) q222 (Rep.reidx (Rep.reidx q196 q201) q217) :);
                          have q224 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q202 (q217.run i)) q223 (@Rep.reidx _ q20 _ q21 q202 q203 q217) :);
                          have q225 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q208 (q217.run i)) q224 (Rep.reidx q209 q217) :); have q226 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
                          (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q225 :); have q243 := (fun (q227 : Reidx q217.stage) (q228 : (i : ShelfModel.Sample) → Atlas.Land (q202 (q217.run (q227.run i)) (q204 (q217.run (q227.run i)))) (q208 (q217.run
                          (q227.run i)))) (q229 : Rep q227.stage Y q228) => have q230 := (Rep.reidx (Rep.reidx (Rep.reidx q194 q201) q217) q227 :); have q231 := (Rep.reidx (Rep.reidx (Rep.reidx q192 q201) q217) q227 :);
                          have q232 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q191 (q201.run (q217.run (q227.run i)))) (@Transfer.Prog.models_empty q227.stage) q231 :);
                          have q233 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q204 (q217.run (q227.run i))) q232 (Rep.reidx (Rep.reidx q205 q217) q227) :); have q234 := (Transfer.Prog.models_push _
                          (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q193 (q201.run (q217.run (q227.run i)))) q233 q230 :); have q235 := (Rep.reidx (Rep.reidx (Rep.reidx q196 q201) q217) q227 :); have q236 := (Transfer.Prog.models_push _
                          (fun ρ => ℝ) q12 _ z.bar _ (fun i => q195 (q201.run (q217.run (q227.run i)))) q234 q235 :); have q237 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i =>
                          q202 (q217.run (q227.run i))) q236 (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q202 q203 q217) q227) :); have q238 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q208 (q217.run
                          (q227.run i))) q237 (Rep.reidx (Rep.reidx q209 q217) q227) :); have q239 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q35 _ X _ (fun i => q218 (q227.run i)) q238
                          (@Rep.reidx _ q35 _ X q218 q219 q227) :); have q240 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q35 _ Y _ q228 q239 q229 :); have q241 := (Transfer.Prog.models_push _
                          (fun ρ => Type) q24 _ z.L _ (fun i => q206 (q217.run (q227.run i))) q240 (Rep.reidx (Rep.reidx q207 q217) q227) :); have q242 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Atlas.measure
                          (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2)).eval fun c => Atlas.len ρ.1.1.2 ρ.1.2 c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ ρ.1.1.1.1.1.1.1.1.2.K) * Nat.cast
                          (Nat.card ρ.2) * Nat.cast ρ.1.1.1.1.1.1.2 * Nat.cast ρ.1.1.1.1.1.1.2)) _ q12 _ q241 (@Transfer.tr_std q227.stage Type ℝ) :); (Transfer.doneBase q227.stage _ q242 :) :);
                          (Transfer.discharge _ _ q35 _ _ q226 q243 :) :); (Transfer.discharge _ _ q35 _ _ q216 q244 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q201.stage (Type 1) Type) q245 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q201.stage (Type 1) Type) q247 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q201.stage Type Nat.Primes) q249 :) :);
                          (Transfer.discharge _ _ q20 _ _ q200 q251 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q190 Type ℝ) q252 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q190 Type ℕ) q254 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q190 (Type 1) StationField) q256 :)
                        have q284 := fun (q1 : ShelfModel.Stage) => have q282 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q280 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q278 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) =>
                          have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q276 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                          ℝ) q12 _ z.bar _ q10 q14 q11 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q275 := (fun (q17 : Reidx q1)
                          (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8 (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage q21 q18) => have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                          StationField) q4 _ z.k _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6
                          (q17.run i)) q25 (Rep.reidx q7 q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run i)) q26 (Rep.reidx q9 q17) :); have q28 := (Transfer.Prog.models_push _
                          (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q27 (Rep.reidx q11 q17) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ q18 q28 q19 :);
                          have q273 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q17.stage I q22) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ q22 q29 q23 :); have q31 := (Transfer.Prog.rep_readType _
                          (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q30 :); have q272 := (fun (q32 : Reidx q17.stage) (q33 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q32.run i) (q6 (q17.run (q32.run i)))) (q22 (q32.run i)))
                          (q34 : Rep q32.stage X q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx
                          (Rep.reidx q3 q17) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q32.run i))) q36 (Rep.reidx (Rep.reidx q7 q17) q32) :);
                          have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q32.run i))) q37 (Rep.reidx (Rep.reidx q9 q17) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                          ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q32.run i))) q38 (Rep.reidx (Rep.reidx q11 q17) q32) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _
                          (fun i => q18 (q32.run i)) q39 (@Rep.reidx _ q20 _ q21 q18 q19 q32) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q22 (q32.run i)) q40 (Rep.reidx q23 q32) :);
                          have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q41 :); have q271 := (fun (q43 : Reidx q32.stage) (q44 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q32.run (q43.run i))
                          (q6 (q17.run (q32.run (q43.run i))))) (q22 (q32.run (q43.run i)))) (q45 : Rep q43.stage Y q44) => have q50 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q32.run
                          (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q32) q43) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run
                          (q32.run (q43.run i)))) q50 (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q32) q43) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q32.run (q43.run i)))) q51
                          (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q32) q43) :); have q53 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q17) q32) q43 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run
                          (q32.run (q43.run i)))) q52 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q32.run (q43.run i))) q54 (@Rep.reidx _ q20 _ q21 _
                          (@Rep.reidx _ q20 _ q21 q18 q19 q32) q43) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q48 _
                          (fun i => Atlas.Chip (q18 (q32.run (q43.run i)) (q6 (q17.run (q32.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@cloud._proof_1 qi1 z p) _ q55 :); have q59 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q48) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                          Type) q24 Transfer.Prog.empty q48) (cloud z p) (fun i => ⟨PUnit.unit, Atlas.Chip (q18 (q32.run (q43.run i)) (q6 (q17.run (q32.run (q43.run i)))))⟩) (fun i => Atlas.measure (q18 (q32.run (q43.run i)) (q6 (q17.run
                          (q32.run (q43.run i)))))) q57 q58 :); have q259 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q22 (q32.run (q43.run i))) q55 (Rep.reidx (Rep.reidx q23 q32) q43) :);
                          have q260 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q35 _ X _ (fun i => q33 (q43.run i)) q259 (Rep.reidx q34 q43) :); have q261 := (Transfer.Prog.models_push _ (fun ρ =>
                          Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q35 _ Y _ q44 q260 q45 :); have q269 := (fun (q46 : ShelfModel.Sample → Type) (q47 : Rep q43.stage z.L q46) => have q186 := (fun (q60 : Obj.El q48) (q61 : Reidx q43.stage)
                          (q62 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q32.run (q43.run (q61.run i))) (q6 (q17.run (q32.run (q43.run (q61.run i))))))) (q63 : Rep q61.stage q60 q62) => let q64 := (Transfer.Prog.push
                          ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
                          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q48 (Transfer.Prog.push
                          ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
                          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q35 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                          Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q35 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q24
                          (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push
                          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                          ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) X) Y) q60 :); have q141 := (fun
                          (q65 : ShelfModel.Stage) => have q139 := (fun (q66 : ShelfModel.Sample → StationField) (q67 : Rep q65 q5 q66) => have q74 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q66
                          (@Transfer.Prog.models_empty q65) q67 :); have q137 := (fun (q68 : ShelfModel.Sample → Nat.Primes) (q69 : Rep q65 p q68) => have q135 := (fun (q70 : ShelfModel.Sample → ℕ) (q71 : Rep q65 z.n q70) =>
                          have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q70 q74 q71 :); have q133 := (fun (q72 : ShelfModel.Sample → ℝ) (q73 : Rep q65 z.bar q72) => have q76 := (Transfer.Prog.models_push _
                          (fun ρ => ℝ) q12 _ z.bar _ q72 q75 q73 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q76 :); have q132 := (fun (q78 : Reidx q65)
                          (q79 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q66 (q78.run i)) p (q70 (q78.run i)) (q72 (q78.run i))) (q80 : Rep q78.stage q21 q79) => have q83 := (Transfer.Prog.models_push _ (fun ρ =>
                          StationField) q4 _ z.k _ (fun i => q66 (q78.run i)) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q67 q78) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q68
                          (q78.run i)) q83 (Rep.reidx q69 q78) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q70 (q78.run i)) q84 (Rep.reidx q71 q78) :); have q86 := (Transfer.Prog.models_push _
                          (fun ρ => ℝ) q12 _ z.bar _ (fun i => q72 (q78.run i)) q85 (Rep.reidx q73 q78) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ q79 q86 q80 :);
                          have q130 := (fun (q81 : ShelfModel.Sample → Type) (q82 : Rep q78.stage I q81) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ q81 q87 q82 :); have q89 := (Transfer.Prog.rep_readType _
                          (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q88 :); have q129 := (fun (q90 : Reidx q78.stage) (q91 : (i : ShelfModel.Sample) → Atlas.Land (q79 (q90.run i) (q68 (q78.run (q90.run i)))) (q81 (q90.run i)))
                          (q92 : Rep q90.stage X q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q66 (q78.run (q90.run i))) (@Transfer.Prog.models_empty q90.stage) (Rep.reidx
                          (Rep.reidx q67 q78) q90) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q68 (q78.run (q90.run i))) q93 (Rep.reidx (Rep.reidx q69 q78) q90) :);
                          have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q70 (q78.run (q90.run i))) q94 (Rep.reidx (Rep.reidx q71 q78) q90) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
                          ℝ) q12 _ z.bar _ (fun i => q72 (q78.run (q90.run i))) q95 (Rep.reidx (Rep.reidx q73 q78) q90) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _
                          (fun i => q79 (q90.run i)) q96 (@Rep.reidx _ q20 _ q21 q79 q80 q90) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q81 (q90.run i)) q97 (Rep.reidx q82 q90) :);
                          have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q98 :); have q128 := (fun (q100 : Reidx q90.stage) (q101 : (i : ShelfModel.Sample) → Atlas.Land (q79 (q90.run
                          (q100.run i)) (q68 (q78.run (q90.run (q100.run i))))) (q81 (q90.run (q100.run i)))) (q102 : Rep q100.stage Y q101) => have q103 := (Rep.reidx (Rep.reidx (Rep.reidx q71 q78) q90) q100 :); have q104 := (Rep.reidx
                          (Rep.reidx (Rep.reidx q67 q78) q90) q100 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q66 (q78.run (q90.run (q100.run i))))
                          (@Transfer.Prog.models_empty q100.stage) q104 :); have q106 := (Rep.reidx (Rep.reidx (Rep.reidx q69 q78) q90) q100 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q68
                          (q78.run (q90.run (q100.run i)))) q105 q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q70 (q78.run (q90.run (q100.run i)))) q107 q103 :); have q109 := (Rep.reidx
                          (Rep.reidx (Rep.reidx q73 q78) q90) q100 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q72 (q78.run (q90.run (q100.run i)))) q108 q109 :);
                          have q111 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q79 (q90.run (q100.run i))) q110 (@Rep.reidx _ q20 _ q21 _
                          (@Rep.reidx _ q20 _ q21 q79 q80 q90) q100) :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q111 :); have q127 := (fun (q113 : Reidx q100.stage)
                          (q114 : (i : ShelfModel.Sample) → Atlas.Chip (q79 (q90.run (q100.run (q113.run i))) (q68 (q78.run (q90.run (q100.run (q113.run i))))))) (q115 : Rep q113.stage q60 q114) => have q116 := (Transfer.Prog.models_push _
                          (fun ρ => StationField) q4 _ z.k _ (fun i => q66 (q78.run (q90.run (q100.run (q113.run i))))) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx q104 q113) :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
                          Nat.Primes) hPrimes _ p _ (fun i => q68 (q78.run (q90.run (q100.run (q113.run i))))) q116 (Rep.reidx q106 q113) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q70 (q78.run
                          (q90.run (q100.run (q113.run i))))) q117 (Rep.reidx q103 q113) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q72 (q78.run (q90.run (q100.run (q113.run i))))) q118
                          (Rep.reidx q109 q113) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q79 (q90.run (q100.run (q113.run i)))) q119
                          (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q79 q80 q90) q100) q113) :); have q121 := (Rep.reidx (Rep.reidx (Rep.reidx q82 q90) q100) q113 :);
                          have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q81 (q90.run (q100.run (q113.run i)))) q120 q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
                          (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q35 _ X _ (fun i => q91 (q100.run (q113.run i))) q122 (@Rep.reidx _ q35 _ X _ (@Rep.reidx _ q35 _ X q91 q92 q100) q113) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
                          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q35 _ Y _ (fun i => q101 (q113.run i)) q123 (@Rep.reidx _ q35 _ Y q101 q102 q113) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
                          (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q48 _ q60 _ q114 q124 q115 :); have q126 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) _ q12 _ q125 (@Transfer.tr_std q113.stage Type ℝ) :);
                          (Transfer.doneBase q113.stage _ q126 :) :); (Transfer.discharge _ _ q48 _ _ q112 q127 :) :); (Transfer.discharge _ _ q35 _ _ q99 q128 :) :); (Transfer.discharge _ _ q35 _ _ q89 q129 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78.stage (Type 1) Type) q130 :) :); (Transfer.discharge _ _ q20 _ _ q77 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type ℝ) q133 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type ℕ) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type Nat.Primes) q137 :) :); (Transfer.dischargeFixed _ _ _ _ _
                          (@Transfer.tr_std q65 (Type 1) StationField) q139 :) :); have q142 := (Transfer.doneClose _ _ q141 :); let q143 := (Transfer.Prog.read
                          ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
                          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) q64 q12 q142 :); let q144 := (q143 / Cell.freq q60 :);
                          have q145 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q144 (area z) :); have q146 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q143 (Cell.freq q60) :); have q147 := (Rep.reidx (Rep.reidx
                          (Rep.reidx (Rep.reidx q9 q17) q32) q43) q61 :); have q148 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q32) q43) q61 :); have q149 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q32) q43) q61 :);
                          have q150 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q32.run (q43.run (q61.run i))))) (@Transfer.Prog.models_empty q61.stage) q149 :);
                          have q151 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q32.run (q43.run (q61.run i))))) q150 q148 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                          (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q32.run (q43.run (q61.run i))))) q151 q147 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q32.run (q43.run
                          (q61.run i))))) q152 (Rep.reidx q53 q61) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q32.run (q43.run (q61.run i)))) q153
                          (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q18 q19 q32) q43) q61) :); have q155 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q32) q43) q61 :); have q156 := (Transfer.Prog.models_push _
                          (fun ρ => Type) q24 _ I _ (fun i => q22 (q32.run (q43.run (q61.run i)))) q154 q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q35 _ X _ (fun i => q33 (q43.run
                          (q61.run i))) q156 (@Rep.reidx _ q35 _ X _ (@Rep.reidx _ q35 _ X q33 q34 q43) q61) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q35 _ Y _ (fun i => q44
                          (q61.run i)) q157 (@Rep.reidx _ q35 _ Y q44 q45 q61) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q48 _ q60 _ q62 q158 q63 :);
                          have q160 := (@Transfer.Prog.models_empty q61.stage :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ q142 _ q159 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q143 _ (fun i => Atlas.len (q33
                          (q43.run (q61.run i))) (q44 (q61.run i)) (q62 i)) q160 q161 :); have q163 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q60) _ (@Transfer.Prog.models_push _ _ _ q48 _ q60 _ q62 q154 q63) :);
                          have q164 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q60) _ (fun i => (Atlas.Chip.cell (q62 i)).b) q162 q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q144 _ (fun i =>
                          Atlas.len (q33 (q43.run (q61.run i))) (q44 (q61.run i)) (q62 i) / (Atlas.Chip.cell (q62 i)).b) (@Transfer.Prog.models_empty q61.stage) (Transfer.Prog.rep_read _ _ _ _ _ q146 _ q164) :);
                          have q171 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q160 q149) :); have q172 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q5) _
                          (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run (q61.run i))))).K)) q160 q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ z.L _ (fun i => q46 (q61.run i)) q160
                          (Rep.reidx q47 q61) :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 z.L) _ q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q167 _ (fun i => Nat.card (q46
                          (q61.run i))) q160 q174 :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q167) _ q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q168 _ (fun i =>
                          Nat.cast (Nat.card (q46 (q61.run i)))) q172 q176 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q169 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run
                          (q61.run i))))).K) * Nat.cast (Nat.card (q46 (q61.run i)))) q160 (Transfer.Prog.rep_read _ _ _ _ _ q170 _ q177) :); have q179 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _
                          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q160 q147) :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q166 _ (fun i => Nat.cast (q8 (q17.run (q32.run (q43.run
                          (q61.run i)))))) q178 q179 :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q169 q166) _ q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _
                          (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run (q61.run i))))).K) * Nat.cast (Nat.card (q46 (q61.run i))) * Nat.cast (q8 (q17.run (q32.run (q43.run (q61.run i)))))) q160 q181 :);
                          have q183 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q166 _ (fun i => Nat.cast (q8 (q17.run (q32.run (q43.run (q61.run i)))))) q182 q179 :); have q184 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@instMulHy._proof_1 ℝ Real.instMul (ent z) q166) _ q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run
                          (q61.run i))))).K) * Nat.cast (Nat.card (q46 (q61.run i))) * Nat.cast (q8 (q17.run (q32.run (q43.run (q61.run i))))) * Nat.cast (q8 (q17.run (q32.run (q43.run (q61.run i)))))) q165 q184 :);
                          (Transfer.Prog.rep_read _ _ _ _ _ q145 _ q185 :) :); have q187 := (opackOn_rep q48 _ (density z X Y) _ _ (fun i x => Atlas.len (q33 (q43.run i)) (q44 i) x / (Atlas.Chip.cell x).b / (Nat.cast (Module.finrank ℚ (q2
                          (q17.run (q32.run (q43.run i)))).K) * Nat.cast (Nat.card (q46 i)) * Nat.cast (q8 (q17.run (q32.run (q43.run i)))) * Nat.cast (q8 (q17.run (q32.run (q43.run i)))))) q56 (@Transfer.tr_std q43.stage Type ℝ) q186
                          (HFinset.pred (HMeasure.supp (cloud z p))) :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr q48 q12) _ q49 _ (fun i x => Atlas.len (q33 (q43.run i))
                          (q44 i) x / (Atlas.Chip.cell x).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run i)))).K) * Nat.cast (Nat.card (q46 i)) * Nat.cast (q8 (q17.run (q32.run (q43.run i)))) * Nat.cast (q8 (q17.run (q32.run
                          (q43.run i)))))) q59 q187 :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 q48 (cloud z p) q49) _ q188 :); have q262 := (Transfer.Prog.models_push _ (fun ρ =>
                          Type) q24 _ z.L _ q46 q261 q47 :); have q263 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q258) _ q262 :); have q267 := (fun (q264 : ShelfModel.Sample) => let q265 := (q17.run (q32.run
                          (q43.run q264)) :); (q0 (q2 q265) (q6 q265) (q8 q265) (q10 q265) (q18 (q32.run (q43.run q264))) (q22 (q32.run (q43.run q264))) (q33 (q43.run q264)) (q44 q264) (q46 q264) :) :); have q268 := (Transfer.finish _ _
                          (Transfer.tr_eq _ _ (vol z X Y) _ _ _ q189 q263) q267 :); (Transfer.doneBase q43.stage _ q268 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43.stage (Type 1) Type) q269 :) :);
                          (Transfer.discharge _ _ q35 _ _ q42 q271 :) :); (Transfer.discharge _ _ q35 _ _ q31 q272 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q273 :) :);
                          (Transfer.discharge _ _ q20 _ _ q16 q275 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q276 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q278 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q280 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q282 :)
                        exact Transfer.doneClose _ _ q284); clear p I X Y; intro capture p capture capture capture I X Y capture); rfl
  rw [e]; (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1
           let q6 := internalSpace Dyn
           let q11 := GermKit.U.standard Type
           let q24 := fixed StationField
           let q25 := z.toAmbient
           let q28 := z.toSettings
           let q31 := fixed ℝ
           let q32 := fun (ρ : PUnit.{1}) => StationField
           let q36 := fun (ρ : (_ : (_ : Sigma q32) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2
           let q40 := atlases z
           let q41 := maps z
           let q50 := fun (ρ : Sigma q32) => Nat.Primes
           let q55 := fun (ρ : (_ : (_ : Sigma q50) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
           let q58 := fun (ρ : (_ : Sigma q55) × Type) => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2
           let q80 := fun (ρ : Sigma q58) => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2
           have q85 := fun (q83 : (_ : Sigma q80) × Type) => NF.dg._proof_2 (⟨PUnit.unit, q83.fst.fst.fst.fst.fst.fst.fst.fst.snd⟩)
           let q86 := fun (ρ : (_ : Sigma q80) × Type) => (Atlas.measure (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2)).eval fun (c : Atlas.Chip (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2)) => Atlas.len ρ.1.1.2 ρ.1.2 c / (Atlas.Chip.cell c).b / (Nat.cast
             (Module.finrank ℚ ρ.1.1.1.1.1.1.1.1.2.K) * Nat.cast (Nat.card ρ.2) * Nat.cast ρ.1.1.1.1.1.1.2 * Nat.cast ρ.1.1.1.1.1.1.2)
           let q108 := Transfer.Prog.push PUnit.{1} q32 q24 Transfer.Prog.empty q25.k
           let q267 := Space.hom q6 (Space.hom q6 q6)
           have q413 := fun {q342 : HPrime} {q343 : Obj} (q344 : Land z q342 q343) (q345 : Land z q342 q343) => have q412 := (fun (q346 : ShelfModel.Stage) => have q410 := (fun (q347 : ShelfModel.Sample → StationField)
             (q348 : Rep q346 q25.k q347) => have q353 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ q347 (@Transfer.Prog.models_empty q346) q348 :); have q408 := (fun (q349 : ShelfModel.Sample → ℕ) (q350 : Rep q346 q28.n q349) =>
             have q354 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ q349 q353 q350 :); have q406 := (fun (q351 : ShelfModel.Sample → ℝ) (q352 : Rep q346 q28.bar q351) => have q355 := (Transfer.Prog.models_push _
             (fun ρ => ℝ) q31 _ q28.bar _ q351 q354 q352 :); have q404 := (fun (q356 : Reidx q346) (q357 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q347 (q356.run i)) p (q349 (q356.run i)) (q351 (q356.run i)))
             (q358 : Rep q356.stage q41 q357) => have q365 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ (fun i => q347 (q356.run i)) (@Transfer.Prog.models_empty q356.stage) (Rep.reidx q348 q356) :); have q402 := (fun
             (q359 : ShelfModel.Sample → Nat.Primes) (q360 : Rep q356.stage q342 q359) => have q366 := (Transfer.Prog.models_push _ q50 hPrimes _ q342 _ q359 q365 q360 :); have q367 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
             (fixed ℕ) _ q28.n _ (fun i => q349 (q356.run i)) q366 (Rep.reidx q350 q356) :); have q368 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q351 (q356.run i)) q367 (Rep.reidx q352 q356) :);
             have q369 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ q357 q368 q358 :); have q400 := (fun (q361 : ShelfModel.Sample → Type) (q362 : Rep q356.stage q28.L q361) => have q398 := (fun (q363 : ShelfModel.Sample → Type)
             (q364 : Rep q356.stage q343 q363) => have q370 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q343 _ q363 q369 q364 :); have q396 := (fun (q371 : Reidx q356.stage) (q372 : (i : ShelfModel.Sample) → Atlas.Land (q357
             (q371.run i) (q359 (q371.run i))) (q363 (q371.run i))) (q373 : Rep q371.stage q344 q372) => have q374 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ (fun i => q349 (q356.run (q371.run i)))
             (@Transfer.Prog.models_push _ _ q50 _ q108 q342 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q32 q24 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q24 _ _ _ (Rep.reidx q348 q356) q371))
             (@Rep.reidx _ _ _ q342 q359 q360 q371)) (Rep.reidx (Rep.reidx q350 q356) q371) :); have q375 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q351 (q356.run (q371.run i))) q374 (Rep.reidx
             (Rep.reidx q352 q356) q371) :); have q376 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ (fun i => q357 (q371.run i)) q375 (@Rep.reidx _ q40 _ q41 q357 q358 q371) :); have q377 := (Transfer.Prog.models_push _ (fun ρ =>
             Type) q11 _ q343 _ (fun i => q363 (q371.run i)) q376 (Rep.reidx q364 q371) :); have q394 := (fun (q378 : Reidx q371.stage) (q379 : (i : ShelfModel.Sample) → Atlas.Land (q357 (q371.run (q378.run i)) (q359 (q371.run
             (q378.run i)))) (q363 (q371.run (q378.run i)))) (q380 : Rep q378.stage q345 q379) => have q381 := (Rep.reidx (Rep.reidx (Rep.reidx q348 q356) q371) q378 :); have q382 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ (fun i =>
             q347 (q356.run (q371.run (q378.run i)))) (@Transfer.Prog.models_empty q378.stage) q381 :); have q383 := (Transfer.Prog.models_push _ q50 hPrimes _ q342 _ (fun i => q359 (q371.run (q378.run i))) q382 (Rep.reidx
             (Rep.reidx q360 q371) q378) :); have q384 := (Rep.reidx (Rep.reidx (Rep.reidx q350 q356) q371) q378 :); have q385 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ (fun i => q349 (q356.run (q371.run
             (q378.run i)))) q383 q384 :); have q386 := (Rep.reidx (Rep.reidx (Rep.reidx q352 q356) q371) q378 :); have q387 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q351 (q356.run (q371.run
             (q378.run i)))) q385 q386 :); have q388 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ (fun i => q357 (q371.run (q378.run i))) q387 (@Rep.reidx _ q40 _ q41 _ (@Rep.reidx _ q40 _ q41 q357 q358 q371) q378) :);
             have q389 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q343 _ (fun i => q363 (q371.run (q378.run i))) q388 (Rep.reidx (Rep.reidx q364 q371) q378) :); have q390 := (Transfer.Prog.models_push _ q58
             (parcel z q342 q343) _ q344 _ (fun i => q372 (q378.run i)) q389 (@Rep.reidx _ _ _ q344 q372 q373 q378) :); have q391 := (Transfer.Prog.models_push _ q80 (parcel z q342 q343) _ q345 _ q379 q390 q380 :);
             have q392 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q28.L _ (fun i => q361 (q371.run (q378.run i))) q391 (Rep.reidx (Rep.reidx q362 q371) q378) :); have q393 := (Transfer.Prog.fits _ (fun ρ => ℝ) q86 _ q31 _ q392
             (@Transfer.tr_std q378.stage Type ℝ) :); (Transfer.doneBase q378.stage _ q393 :) :); (Transfer.discharge _ _ (parcel z q342 q343) _ _ (Transfer.Prog.rep_readType _ q58 _ _ q377) q394 :) :); (Transfer.discharge _ _
             (parcel z q342 q343) _ _ (Transfer.Prog.rep_readType _ q58 _ _ q370) q396 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q356.stage (Type 1) Type) q398 :) :); (Transfer.dischargeFixed _ _ _ _ _
             (@Transfer.tr_std q356.stage (Type 1) Type) q400 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q356.stage Type Nat.Primes) q402 :) :); (Transfer.discharge _ _ q40 _ _
             (Transfer.Prog.rep_readType _ q36 _ _ q355) q404 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q346 Type ℝ) q406 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q346 Type ℕ) q408 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q346 (Type 1) StationField) q410 :) :); (Transfer.doneClose _ _ q412 :)
           exact fun (q1 : Probe) => have q341 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → HPrime) (q5 : Plot q4) => have q266 := (fun (q7 : Probe) (q8 : Obj.El (Arr q7.obj q2.obj))
             (q9 : Obj.El.{3} (Probe.obj q7) → Obj.{0}) (q10 : Plot q9) => have q193 := (fun (q12 : Probe) (q13 : Obj.El (Arr q12.obj q7.obj)) (q14 : (j : Obj.El q12.obj) → Land z (q4 (ieval q8 (ieval q13 j))) (q9 (ieval q13 j)))
             (q15 : Plot q14) => have q121 := (fun (q16 : Probe) (q17 : Obj.El (Arr q16.obj q12.obj)) (q18 : (j : Obj.El q16.obj) → Land z (q4 (ieval q8 (ieval q13 (ieval q17 j)))) (q9 (ieval q13 (ieval q17 j)))) (q19 : Plot q18) =>
             have q107 : (∀ (q20 : Obj.El q16.obj), Transfer.Prog.Fits ((_ : Sigma q80) × Type) (fun ρ => ℝ) q86 (Transfer.Prog.push (Sigma q80) (fun ρ => Type) q11 (Transfer.Prog.push (Sigma q58) q80 (parcel z (q4 (ieval q8 (ieval q13
               (ieval q17 q20)))) (q9 (ieval q13 (ieval q17 q20)))) (Transfer.Prog.push ((_ : Sigma q55) × Type) q58 (parcel z (q4 (ieval q8 (ieval q13 (ieval q17 q20)))) (q9 (ieval q13 (ieval q17 q20)))) (Transfer.Prog.push (Sigma q55)
               (fun ρ => Type) q11 (Transfer.Prog.push ((_ : (_ : Sigma q50) × ℕ) × ℝ) q55 q40 (Transfer.Prog.push ((_ : Sigma q50) × ℕ) (fun ρ => ℝ) q31 (Transfer.Prog.push (Sigma q50) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
               (Sigma q32) q50 hPrimes (Transfer.Prog.push PUnit.{1} q32 q24 Transfer.Prog.empty q25.k) (q4 (ieval q8 (ieval q13 (ieval q17 q20))))) q28.n) q28.bar) q41) (q9 (ieval q13 (ieval q17 q20)))) (q14 (ieval q17 q20)))
               (q18 q20)) q28.L) q31) := (fun (q20 : Obj.El q16.obj) => let q44 := (q4 (ieval q8 (ieval q13 (ieval q17 q20))) :); let q49 := (q9 (ieval q13 (ieval q17 q20)) :); let q62 := (parcel z q44 q49 :); have q106 := (fun
             (q21 : ShelfModel.Stage) => have q104 := (fun (q22 : ShelfModel.Sample → StationField) (q23 : Rep q21 q25.k q22) => have q33 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ q22 (@Transfer.Prog.models_empty q21) q23 :);
             have q102 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q21 q28.n q26) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ q26 q33 q27 :); have q100 := (fun (q29 : ShelfModel.Sample → ℝ)
             (q30 : Rep q21 q28.bar q29) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ q29 q34 q30 :); have q98 := (fun (q37 : Reidx q21) (q38 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q22
             (q37.run i)) p (q26 (q37.run i)) (q29 (q37.run i))) (q39 : Rep q37.stage q41 q38) => have q51 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ (fun i => q22 (q37.run i)) (@Transfer.Prog.models_empty q37.stage)
             (Rep.reidx q23 q37) :); have q96 := (fun (q42 : ShelfModel.Sample → Nat.Primes) (q43 : Rep q37.stage q44 q42) => have q52 := (Transfer.Prog.models_push _ q50 hPrimes _ q44 _ q42 q51 q43 :);
             have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ (fun i => q26 (q37.run i)) q52 (Rep.reidx q27 q37) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q29
             (q37.run i)) q53 (Rep.reidx q30 q37) :); have q56 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ q38 q54 q39 :); have q94 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q37.stage q28.L q45) => have q92 := (fun
             (q47 : ShelfModel.Sample → Type) (q48 : Rep q37.stage q49 q47) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q49 _ q47 q56 q48 :); have q90 := (fun (q59 : Reidx q37.stage)
             (q60 : (i : ShelfModel.Sample) → Atlas.Land (q38 (q59.run i) (q42 (q59.run i))) (q47 (q59.run i))) (q61 : Rep q59.stage (q14 (ieval q17 q20)) q60) => have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _
             (fun i => q26 (q37.run (q59.run i))) (@Transfer.Prog.models_push _ _ q50 _ _ q44 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q32 q24 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q24 _ _ _ (Rep.reidx q23 q37) q59))
             (@Rep.reidx _ _ _ q44 q42 q43 q59)) (Rep.reidx (Rep.reidx q27 q37) q59) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q29 (q37.run (q59.run i))) q63 (Rep.reidx (Rep.reidx q30 q37) q59) :);
             have q65 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ (fun i => q38 (q59.run i)) q64 (@Rep.reidx _ q40 _ q41 q38 q39 q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q49 _ (fun i => q47
             (q59.run i)) q65 (Rep.reidx q48 q59) :); have q88 := (fun (q67 : Reidx q59.stage) (q68 : (i : ShelfModel.Sample) → Atlas.Land (q38 (q59.run (q67.run i)) (q42 (q59.run (q67.run i)))) (q47 (q59.run (q67.run i))))
             (q69 : Rep q67.stage (q18 q20) q68) => have q70 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q37) q59) q67 :); have q71 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ (fun i => q22 (q37.run (q59.run (q67.run i))))
             (@Transfer.Prog.models_empty q67.stage) q70 :); have q72 := (Transfer.Prog.models_push _ q50 hPrimes _ q44 _ (fun i => q42 (q59.run (q67.run i))) q71 (Rep.reidx (Rep.reidx q43 q59) q67) :); have q73 := (Rep.reidx (Rep.reidx
             (Rep.reidx q27 q37) q59) q67 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ (fun i => q26 (q37.run (q59.run (q67.run i)))) q72 q73 :); have q75 := (Rep.reidx (Rep.reidx
             (Rep.reidx q30 q37) q59) q67 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q29 (q37.run (q59.run (q67.run i)))) q74 q75 :); have q77 := (Transfer.Prog.models_push _ q55 q40 _ q41 _
             (fun i => q38 (q59.run (q67.run i))) q76 (@Rep.reidx _ q40 _ q41 _ (@Rep.reidx _ q40 _ q41 q38 q39 q59) q67) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q49 _ (fun i => q47 (q59.run (q67.run i))) q77
             (Rep.reidx (Rep.reidx q48 q59) q67) :); have q79 := (Transfer.Prog.models_push _ q58 q62 _ (q14 (ieval q17 q20)) _ (fun i => q60 (q67.run i)) q78 (@Rep.reidx _ q62 _ _ q60 q61 q67) :);
             have q81 := (Transfer.Prog.models_push _ q80 q62 _ (q18 q20) _ q68 q79 q69 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q28.L _ (fun i => q45 (q59.run (q67.run i))) q81 (Rep.reidx
             (Rep.reidx q46 q59) q67) :); have q87 := (Transfer.Prog.fits _ (fun ρ => ℝ) q86 _ q31 _ q82 (@Transfer.tr_std q67.stage Type ℝ) :); (Transfer.doneBase q67.stage _ q87 :) :); (Transfer.discharge _ _ q62 _ _
             (Transfer.Prog.rep_readType _ q58 _ _ q66) q88 :) :); (Transfer.discharge _ _ q62 _ _ (Transfer.Prog.rep_readType _ q58 _ _ q57) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37.stage
             (Type 1) Type) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37.stage (Type 1) Type) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37.stage Type Nat.Primes) q96 :) :);
             (Transfer.discharge _ _ q40 _ _ (Transfer.Prog.rep_readType _ q36 _ _ q35) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℝ) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _
             (@Transfer.tr_std q21 Type ℕ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) StationField) q104 :) :); (Transfer.doneClose _ _ q106 :) :); have q109 := (@legal_auto _ _ _ (instAllLegalEl (fixed
             (Option (Sigma q32)))) q108 q16 :); have q110 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q16) (plot_id q16) :); have q111 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q16) q110 :); have q112 := (Plot.app
             (@legal_ieval_const q7.obj q2.obj q8 q16) q111 :); have q113 := (Transfer.Prog.plot_push _ q50 q109 (Plot.app (Plot.asLegal q5 q16) q112) :); have q114 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) q28.n q16 :);
             have q115 := (@legal_auto _ _ _ (instAllLegalEl q31) q28.bar q16 :); have q116 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q113 q114) q115 :);
             have q117 := (Transfer.Prog.plot_push _ q55 q116 (@legal_auto _ _ _ (instAllLegalEl q40) q41 q16) :); have q118 := (Transfer.Prog.plot_push _ (fun ρ => Type) q117 (Plot.app (Plot.asLegal q10 q16) q111) :);
             have q119 := (Transfer.Prog.plot_push _ q58 q118 (Plot.app (Plot.asLegal q15 q16) q110) :); have q120 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q80 q119 q19) (@legal_auto _ _ _
             (instAllLegalEl q11) q28.L q16) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q107 q120 :) :); have q191 := (fun (q122 : Obj.El q12.obj) (q123 : Land z (q4 (ieval q8 (ieval q13 q122))) (q9 (ieval q13 q122))) => have q190 := (fun
             (q124 : ShelfModel.Stage) => have q188 := (fun (q125 : ShelfModel.Sample → StationField) (q126 : Rep q124 q25.k q125) => have q131 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ q125
             (@Transfer.Prog.models_empty q124) q126 :); have q186 := (fun (q127 : ShelfModel.Sample → ℕ) (q128 : Rep q124 q28.n q127) => have q132 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ q127 q131 q128 :);
             have q184 := (fun (q129 : ShelfModel.Sample → ℝ) (q130 : Rep q124 q28.bar q129) => have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ q129 q132 q130 :); have q182 := (fun (q134 : Reidx q124)
             (q135 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q125 (q134.run i)) p (q127 (q134.run i)) (q129 (q134.run i))) (q136 : Rep q134.stage q41 q135) => have q143 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ (fun i =>
             q125 (q134.run i)) (@Transfer.Prog.models_empty q134.stage) (Rep.reidx q126 q134) :); have q180 := (fun (q137 : ShelfModel.Sample → Nat.Primes) (q138 : Rep q134.stage (q4 (ieval q8 (ieval q13 q122))) q137) =>
             have q144 := (Transfer.Prog.models_push _ q50 hPrimes _ (q4 (ieval q8 (ieval q13 q122))) _ q137 q143 q138 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ (fun i => q127 (q134.run i)) q144
             (Rep.reidx q128 q134) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q129 (q134.run i)) q145 (Rep.reidx q130 q134) :);
             have q147 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ q135 q146 q136 :); have q178 := (fun (q139 : ShelfModel.Sample → Type) (q140 : Rep q134.stage q28.L q139) => have q176 := (fun (q141 : ShelfModel.Sample → Type)
             (q142 : Rep q134.stage (q9 (ieval q13 q122)) q141) => have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (q9 (ieval q13 q122)) _ q141 q147 q142 :); have q174 := (fun (q149 : Reidx q134.stage)
             (q150 : (i : ShelfModel.Sample) → Atlas.Land (q135 (q149.run i) (q137 (q149.run i))) (q141 (q149.run i))) (q151 : Rep q149.stage (q14 q122) q150) => have q152 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _
             (fun i => q127 (q134.run (q149.run i))) (@Transfer.Prog.models_push _ _ q50 _ q108 _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q32 q24 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q24 _ _ _
             (Rep.reidx q126 q134) q149)) (@Rep.reidx _ _ _ _ q137 q138 q149)) (Rep.reidx (Rep.reidx q128 q134) q149) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q129 (q134.run (q149.run i))) q152
             (Rep.reidx (Rep.reidx q130 q134) q149) :); have q154 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ (fun i => q135 (q149.run i)) q153 (@Rep.reidx _ q40 _ q41 q135 q136 q149) :); have q155 := (Transfer.Prog.models_push _
             (fun ρ => Type) q11 _ (q9 (ieval q13 q122)) _ (fun i => q141 (q149.run i)) q154 (Rep.reidx q142 q149) :); have q172 := (fun (q156 : Reidx q149.stage) (q157 : (i : ShelfModel.Sample) → Atlas.Land (q135 (q149.run (q156.run i))
             (q137 (q149.run (q156.run i)))) (q141 (q149.run (q156.run i)))) (q158 : Rep q156.stage q123 q157) => have q159 := (Rep.reidx (Rep.reidx (Rep.reidx q126 q134) q149) q156 :);
             have q160 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ (fun i => q125 (q134.run (q149.run (q156.run i)))) (@Transfer.Prog.models_empty q156.stage) q159 :); have q161 := (Transfer.Prog.models_push _ q50 hPrimes _ (q4
             (ieval q8 (ieval q13 q122))) _ (fun i => q137 (q149.run (q156.run i))) q160 (Rep.reidx (Rep.reidx q138 q149) q156) :); have q162 := (Rep.reidx (Rep.reidx (Rep.reidx q128 q134) q149) q156 :);
             have q163 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ (fun i => q127 (q134.run (q149.run (q156.run i)))) q161 q162 :); have q164 := (Rep.reidx (Rep.reidx (Rep.reidx q130 q134) q149) q156 :);
             have q165 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q129 (q134.run (q149.run (q156.run i)))) q163 q164 :); have q166 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ (fun i => q135 (q149.run
             (q156.run i))) q165 (@Rep.reidx _ q40 _ q41 _ (@Rep.reidx _ q40 _ q41 q135 q136 q149) q156) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (q9 (ieval q13 q122)) _ (fun i => q141 (q149.run
             (q156.run i))) q166 (Rep.reidx (Rep.reidx q142 q149) q156) :); have q168 := (Transfer.Prog.models_push _ q58 (parcel z (q4 (ieval q8 (ieval q13 q122))) (q9 (ieval q13 q122))) _ (q14 q122) _ (fun i => q150 (q156.run i)) q167
             (@Rep.reidx _ _ _ _ q150 q151 q156) :); have q169 := (Transfer.Prog.models_push _ q80 (parcel z (q4 (ieval q8 (ieval q13 q122))) (q9 (ieval q13 q122))) _ q123 _ q157 q168 q158 :); have q170 := (Transfer.Prog.models_push _
             (fun ρ => Type) q11 _ q28.L _ (fun i => q139 (q149.run (q156.run i))) q169 (Rep.reidx (Rep.reidx q140 q149) q156) :); have q171 := (Transfer.Prog.fits _ (fun ρ => ℝ) q86 _ q31 _ q170 (@Transfer.tr_std q156.stage Type ℝ) :);
             (Transfer.doneBase q156.stage _ q171 :) :); (Transfer.discharge _ _ (parcel z (q4 (ieval q8 (ieval q13 q122))) (q9 (ieval q13 q122))) _ _ (Transfer.Prog.rep_readType _ q58 _ _ q155) q172 :) :); (Transfer.discharge _ _ (parcel z
             (q4 (ieval q8 (ieval q13 q122))) (q9 (ieval q13 q122))) _ _ (Transfer.Prog.rep_readType _ q58 _ _ q148) q174 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q134.stage (Type 1) Type) q176 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q134.stage (Type 1) Type) q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q134.stage Type Nat.Primes) q180 :) :); (Transfer.discharge _ _ q40 _ _
             (Transfer.Prog.rep_readType _ q36 _ _ q133) q182 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q124 Type ℝ) q184 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q124 Type ℕ) q186 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q124 (Type 1) StationField) q188 :) :); (Transfer.doneClose _ _ q190 :) :); (@plot_fun q12 (fun i => Land z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i))) (fun i x =>
             Obj.El q31) q6 q6 (fun i => instLawElInternalSpaceDyn (parcel z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)))) (fun i x => instLawElInternalSpaceDyn q31) (fun i Y => Transfer.Prog.read ((_ : Sigma q80) × Type) (fun ρ => ℝ)
             (fun ρ => (Atlas.measure (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2)).eval fun c => Atlas.len ρ.1.1.2 ρ.1.2 c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ ρ.1.1.1.1.1.1.1.1.2.K) * Nat.cast
             (Nat.card ρ.2) * Nat.cast ρ.1.1.1.1.1.1.2 * Nat.cast ρ.1.1.1.1.1.1.2)) (Transfer.Prog.push (Sigma q80) (fun ρ => Type) q11 (Transfer.Prog.push (Sigma q58) q80 (parcel z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)))
             (Transfer.Prog.push ((_ : Sigma q55) × Type) q58 (parcel z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i))) (Transfer.Prog.push (Sigma q55) (fun ρ => Type) q11 (Transfer.Prog.push ((_ : (_ : Sigma q50) × ℕ) × ℝ) q55 q40
             (Transfer.Prog.push ((_ : Sigma q50) × ℕ) (fun ρ => ℝ) q31 (Transfer.Prog.push (Sigma q50) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push (Sigma q32) q50 hPrimes q108 (q4 (ieval q8 (ieval q13 i)))) q28.n) q28.bar) q41) (q9
             (ieval q13 i))) (q14 i)) Y) q28.L) q31 (q191 i Y)) q121 :) :); have q264 := (fun (q194 : Obj.El q7.obj) (q195 : Land z (q4 (ieval q8 q194)) (q9 q194)) (q196 : Land z (q4 (ieval q8 q194)) (q9 q194)) => have q263 := (fun
             (q197 : ShelfModel.Stage) => have q261 := (fun (q198 : ShelfModel.Sample → StationField) (q199 : Rep q197 q25.k q198) => have q204 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ q198
             (@Transfer.Prog.models_empty q197) q199 :); have q259 := (fun (q200 : ShelfModel.Sample → ℕ) (q201 : Rep q197 q28.n q200) => have q205 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ q200 q204 q201 :);
             have q257 := (fun (q202 : ShelfModel.Sample → ℝ) (q203 : Rep q197 q28.bar q202) => have q206 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ q202 q205 q203 :); have q255 := (fun (q207 : Reidx q197)
             (q208 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q198 (q207.run i)) p (q200 (q207.run i)) (q202 (q207.run i))) (q209 : Rep q207.stage q41 q208) => have q216 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ (fun i =>
             q198 (q207.run i)) (@Transfer.Prog.models_empty q207.stage) (Rep.reidx q199 q207) :); have q253 := (fun (q210 : ShelfModel.Sample → Nat.Primes) (q211 : Rep q207.stage (q4 (ieval q8 q194)) q210) =>
             have q217 := (Transfer.Prog.models_push _ q50 hPrimes _ (q4 (ieval q8 q194)) _ q210 q216 q211 :); have q218 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ (fun i => q200 (q207.run i)) q217
             (Rep.reidx q201 q207) :); have q219 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q202 (q207.run i)) q218 (Rep.reidx q203 q207) :);
             have q220 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ q208 q219 q209 :); have q251 := (fun (q212 : ShelfModel.Sample → Type) (q213 : Rep q207.stage q28.L q212) => have q249 := (fun (q214 : ShelfModel.Sample → Type)
             (q215 : Rep q207.stage (q9 q194) q214) => have q221 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (q9 q194) _ q214 q220 q215 :); have q247 := (fun (q222 : Reidx q207.stage) (q223 : (i : ShelfModel.Sample) → Atlas.Land
             (q208 (q222.run i) (q210 (q222.run i))) (q214 (q222.run i))) (q224 : Rep q222.stage q195 q223) => have q225 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ (fun i => q200 (q207.run (q222.run i)))
             (@Transfer.Prog.models_push _ _ q50 _ q108 _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q32 q24 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q24 _ _ _ (Rep.reidx q199 q207) q222))
             (@Rep.reidx _ _ _ _ q210 q211 q222)) (Rep.reidx (Rep.reidx q201 q207) q222) :); have q226 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q202 (q207.run (q222.run i))) q225 (Rep.reidx
             (Rep.reidx q203 q207) q222) :); have q227 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ (fun i => q208 (q222.run i)) q226 (@Rep.reidx _ q40 _ q41 q208 q209 q222) :); have q228 := (Transfer.Prog.models_push _ (fun ρ =>
             Type) q11 _ (q9 q194) _ (fun i => q214 (q222.run i)) q227 (Rep.reidx q215 q222) :); have q245 := (fun (q229 : Reidx q222.stage) (q230 : (i : ShelfModel.Sample) → Atlas.Land (q208 (q222.run (q229.run i)) (q210 (q222.run
             (q229.run i)))) (q214 (q222.run (q229.run i)))) (q231 : Rep q229.stage q196 q230) => have q232 := (Rep.reidx (Rep.reidx (Rep.reidx q199 q207) q222) q229 :); have q233 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ (fun i =>
             q198 (q207.run (q222.run (q229.run i)))) (@Transfer.Prog.models_empty q229.stage) q232 :); have q234 := (Transfer.Prog.models_push _ q50 hPrimes _ (q4 (ieval q8 q194)) _ (fun i => q210 (q222.run (q229.run i))) q233 (Rep.reidx
             (Rep.reidx q211 q222) q229) :); have q235 := (Rep.reidx (Rep.reidx (Rep.reidx q201 q207) q222) q229 :); have q236 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ (fun i => q200 (q207.run (q222.run
             (q229.run i)))) q234 q235 :); have q237 := (Rep.reidx (Rep.reidx (Rep.reidx q203 q207) q222) q229 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q202 (q207.run (q222.run
             (q229.run i)))) q236 q237 :); have q239 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ (fun i => q208 (q222.run (q229.run i))) q238 (@Rep.reidx _ q40 _ q41 _ (@Rep.reidx _ q40 _ q41 q208 q209 q222) q229) :);
             have q240 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (q9 q194) _ (fun i => q214 (q222.run (q229.run i))) q239 (Rep.reidx (Rep.reidx q215 q222) q229) :); have q241 := (Transfer.Prog.models_push _ q58 (parcel z (q4
             (ieval q8 q194)) (q9 q194)) _ q195 _ (fun i => q223 (q229.run i)) q240 (@Rep.reidx _ _ _ q195 q223 q224 q229) :); have q242 := (Transfer.Prog.models_push _ q80 (parcel z (q4 (ieval q8 q194))
             (q9 q194)) _ q196 _ q230 q241 q231 :); have q243 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q28.L _ (fun i => q212 (q222.run (q229.run i))) q242 (Rep.reidx (Rep.reidx q213 q222) q229) :);
             have q244 := (Transfer.Prog.fits _ (fun ρ => ℝ) q86 _ q31 _ q243 (@Transfer.tr_std q229.stage Type ℝ) :); (Transfer.doneBase q229.stage _ q244 :) :); (Transfer.discharge _ _ (parcel z (q4 (ieval q8 q194)) (q9 q194)) _ _
             (Transfer.Prog.rep_readType _ q58 _ _ q228) q245 :) :); (Transfer.discharge _ _ (parcel z (q4 (ieval q8 q194)) (q9 q194)) _ _ (Transfer.Prog.rep_readType _ q58 _ _ q221) q247 :) :); (Transfer.dischargeFixed _ _ _ _ _
             (@Transfer.tr_std q207.stage (Type 1) Type) q249 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q207.stage (Type 1) Type) q251 :) :); (Transfer.dischargeFixed _ _ _ _ _
             (@Transfer.tr_std q207.stage Type Nat.Primes) q253 :) :); (Transfer.discharge _ _ q40 _ _ (Transfer.Prog.rep_readType _ q36 _ _ q206) q255 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q197 Type ℝ) q257 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q197 Type ℕ) q259 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q197 (Type 1) StationField) q261 :) :); (Transfer.doneClose _ _ q263 :) :); (@plot_fun q7
             (fun i => Land z (q4 (ieval q8 i)) (q9 i)) (fun i x => Land z (q4 (ieval q8 i)) (q9 i) → Obj.El q31) q6 (Space.hom q6 q6) (fun i => instLawElInternalSpaceDyn (parcel z (q4 (ieval q8 i)) (q9 i))) (fun i x => instLawForallHom)
             (fun i X Y => Transfer.Prog.read ((_ : Sigma q80) × Type) (fun ρ => ℝ) (fun ρ => (Atlas.measure (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2)).eval fun c => Atlas.len ρ.1.1.2 ρ.1.2 c / (Atlas.Chip.cell c).b / (Nat.cast
             (Module.finrank ℚ ρ.1.1.1.1.1.1.1.1.2.K) * Nat.cast (Nat.card ρ.2) * Nat.cast ρ.1.1.1.1.1.1.2 * Nat.cast ρ.1.1.1.1.1.1.2)) (Transfer.Prog.push (Sigma q80) (fun ρ => Type) q11 (Transfer.Prog.push (Sigma q58) q80 (parcel z (q4
             (ieval q8 i)) (q9 i)) (Transfer.Prog.push ((_ : Sigma q55) × Type) q58 (parcel z (q4 (ieval q8 i)) (q9 i)) (Transfer.Prog.push (Sigma q55) (fun ρ => Type) q11 (Transfer.Prog.push ((_ : (_ : Sigma q50) × ℕ) × ℝ) q55 q40
             (Transfer.Prog.push ((_ : Sigma q50) × ℕ) (fun ρ => ℝ) q31 (Transfer.Prog.push (Sigma q50) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push (Sigma q32) q50 hPrimes q108 (q4 (ieval q8 i))) q28.n) q28.bar) q41) (q9 i)) X) Y) q28.L) q31
             (q264 i X Y)) q193 :) :); have q339 := (fun (q268 : Obj.El q2.obj) {q269 : Obj} (q270 : Land z (q4 q268) q269) (q271 : Land z (q4 q268) q269) => have q338 := (fun (q272 : ShelfModel.Stage) => have q336 := (fun
             (q273 : ShelfModel.Sample → StationField) (q274 : Rep q272 q25.k q273) => have q279 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ q273 (@Transfer.Prog.models_empty q272) q274 :); have q334 := (fun
             (q275 : ShelfModel.Sample → ℕ) (q276 : Rep q272 q28.n q275) => have q280 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ q275 q279 q276 :); have q332 := (fun (q277 : ShelfModel.Sample → ℝ)
             (q278 : Rep q272 q28.bar q277) => have q281 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ q277 q280 q278 :); have q330 := (fun (q282 : Reidx q272) (q283 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q273
             (q282.run i)) p (q275 (q282.run i)) (q277 (q282.run i))) (q284 : Rep q282.stage q41 q283) => have q291 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ (fun i => q273 (q282.run i)) (@Transfer.Prog.models_empty q282.stage)
             (Rep.reidx q274 q282) :); have q328 := (fun (q285 : ShelfModel.Sample → Nat.Primes) (q286 : Rep q282.stage (q4 q268) q285) => have q292 := (Transfer.Prog.models_push _ q50 hPrimes _ (q4 q268) _ q285 q291 q286 :);
             have q293 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ (fun i => q275 (q282.run i)) q292 (Rep.reidx q276 q282) :); have q294 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q277
             (q282.run i)) q293 (Rep.reidx q278 q282) :); have q295 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ q283 q294 q284 :); have q326 := (fun (q287 : ShelfModel.Sample → Type) (q288 : Rep q282.stage q28.L q287) =>
             have q324 := (fun (q289 : ShelfModel.Sample → Type) (q290 : Rep q282.stage q269 q289) => have q296 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q269 _ q289 q295 q290 :); have q322 := (fun (q297 : Reidx q282.stage)
             (q298 : (i : ShelfModel.Sample) → Atlas.Land (q283 (q297.run i) (q285 (q297.run i))) (q289 (q297.run i))) (q299 : Rep q297.stage q270 q298) => have q300 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ (fun i =>
             q275 (q282.run (q297.run i))) (@Transfer.Prog.models_push _ _ q50 _ q108 _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q32 q24 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q24 _ _ _ (Rep.reidx q274 q282) q297))
             (@Rep.reidx _ _ _ _ q285 q286 q297)) (Rep.reidx (Rep.reidx q276 q282) q297) :); have q301 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q277 (q282.run (q297.run i))) q300 (Rep.reidx
             (Rep.reidx q278 q282) q297) :); have q302 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ (fun i => q283 (q297.run i)) q301 (@Rep.reidx _ q40 _ q41 q283 q284 q297) :); have q303 := (Transfer.Prog.models_push _ (fun ρ =>
             Type) q11 _ q269 _ (fun i => q289 (q297.run i)) q302 (Rep.reidx q290 q297) :); have q320 := (fun (q304 : Reidx q297.stage) (q305 : (i : ShelfModel.Sample) → Atlas.Land (q283 (q297.run (q304.run i)) (q285 (q297.run
             (q304.run i)))) (q289 (q297.run (q304.run i)))) (q306 : Rep q304.stage q271 q305) => have q307 := (Rep.reidx (Rep.reidx (Rep.reidx q274 q282) q297) q304 :); have q308 := (Transfer.Prog.models_push _ q32 q24 _ q25.k _ (fun i =>
             q273 (q282.run (q297.run (q304.run i)))) (@Transfer.Prog.models_empty q304.stage) q307 :); have q309 := (Transfer.Prog.models_push _ q50 hPrimes _ (q4 q268) _ (fun i => q285 (q297.run (q304.run i))) q308 (Rep.reidx
             (Rep.reidx q286 q297) q304) :); have q310 := (Rep.reidx (Rep.reidx (Rep.reidx q276 q282) q297) q304 :); have q311 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28.n _ (fun i => q275 (q282.run (q297.run
             (q304.run i)))) q309 q310 :); have q312 := (Rep.reidx (Rep.reidx (Rep.reidx q278 q282) q297) q304 :); have q313 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28.bar _ (fun i => q277 (q282.run (q297.run
             (q304.run i)))) q311 q312 :); have q314 := (Transfer.Prog.models_push _ q55 q40 _ q41 _ (fun i => q283 (q297.run (q304.run i))) q313 (@Rep.reidx _ q40 _ q41 _ (@Rep.reidx _ q40 _ q41 q283 q284 q297) q304) :);
             have q315 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q269 _ (fun i => q289 (q297.run (q304.run i))) q314 (Rep.reidx (Rep.reidx q290 q297) q304) :); have q316 := (Transfer.Prog.models_push _ q58 (parcel z
             (q4 q268) q269) _ q270 _ (fun i => q298 (q304.run i)) q315 (@Rep.reidx _ _ _ q270 q298 q299 q304) :); have q317 := (Transfer.Prog.models_push _ q80 (parcel z (q4 q268) q269) _ q271 _ q305 q316 q306 :);
             have q318 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q28.L _ (fun i => q287 (q297.run (q304.run i))) q317 (Rep.reidx (Rep.reidx q288 q297) q304) :); have q319 := (Transfer.Prog.fits _ (fun ρ => ℝ) q86 _ q31 _ q318
             (@Transfer.tr_std q304.stage Type ℝ) :); (Transfer.doneBase q304.stage _ q319 :) :); (Transfer.discharge _ _ (parcel z (q4 q268) q269) _ _ (Transfer.Prog.rep_readType _ q58 _ _ q303) q320 :) :); (Transfer.discharge _ _
             (parcel z (q4 q268) q269) _ _ (Transfer.Prog.rep_readType _ q58 _ _ q296) q322 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q282.stage (Type 1) Type) q324 :) :); (Transfer.dischargeFixed _ _ _ _ _
             (@Transfer.tr_std q282.stage (Type 1) Type) q326 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q282.stage Type Nat.Primes) q328 :) :); (Transfer.discharge _ _ q40 _ _
             (Transfer.Prog.rep_readType _ q36 _ _ q281) q330 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q272 Type ℝ) q332 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q272 Type ℕ) q334 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q272 (Type 1) StationField) q336 :) :); (Transfer.doneClose _ _ q338 :) :); (@plot_fun q2 (fun i => Obj) (fun i x => Land z (q4 i) x → Land z (q4 i) x → Obj.El q31)
             (internalSpace Dyn) q267 (fun i => instLawElInternalSpaceDyn q11) (fun i x => instLawForallHom) (fun i {I} X Y => Transfer.Prog.read ((_ : Sigma q80) × Type) (fun ρ => ℝ) (fun ρ => (Atlas.measure
             (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2)).eval fun c => Atlas.len ρ.1.1.2 ρ.1.2 c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ ρ.1.1.1.1.1.1.1.1.2.K) * Nat.cast
             (Nat.card ρ.2) * Nat.cast ρ.1.1.1.1.1.1.2 * Nat.cast ρ.1.1.1.1.1.1.2)) (Transfer.Prog.push (Sigma q80) (fun ρ => Type) q11 (Transfer.Prog.push (Sigma q58) q80 (parcel z (q4 i) I) (Transfer.Prog.push ((_ : Sigma q55) × Type) q58
             (parcel z (q4 i) I) (Transfer.Prog.push (Sigma q55) (fun ρ => Type) q11 (Transfer.Prog.push ((_ : (_ : Sigma q50) × ℕ) × ℝ) q55 q40 (Transfer.Prog.push ((_ : Sigma q50) × ℕ) (fun ρ => ℝ) q31 (Transfer.Prog.push (Sigma q50)
             (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push (Sigma q32) q50 hPrimes q108 (q4 i)) q28.n) q28.bar) q41) I) X) Y) q28.L) q31 (q339 i X Y)) q266 :) :);
             (@plot_fun q1 (fun i => HPrime) (fun i x => {I : Obj} → Land z x I → Land z x I → Obj.El q31) q6 (Space.hom (internalSpace Dyn) q267) (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom)
                (fun i {p} {I} X Y => Transfer.Prog.read ((_ : Sigma q80) × Type) (fun ρ => ℝ) (fun ρ => (Atlas.measure (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2)).eval fun c => Atlas.len ρ.1.1.2 ρ.1.2 c / (Atlas.Chip.cell c).b / (Nat.cast
                (Module.finrank ℚ ρ.1.1.1.1.1.1.1.1.2.K) * Nat.cast (Nat.card ρ.2) * Nat.cast ρ.1.1.1.1.1.1.2 * Nat.cast ρ.1.1.1.1.1.1.2)) (Transfer.Prog.push (Sigma q80) (fun ρ => Type) q11 (Transfer.Prog.push (Sigma q58) q80
                (parcel z p I) (Transfer.Prog.push ((_ : Sigma q55) × Type) q58 (parcel z p I) (Transfer.Prog.push (Sigma q55) (fun ρ => Type) q11 (Transfer.Prog.push ((_ : (_ : Sigma q50) × ℕ) × ℝ) q55 q40 (Transfer.Prog.push
                ((_ : Sigma q50) × ℕ) (fun ρ => ℝ) q31 (Transfer.Prog.push (Sigma q50) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push (Sigma q32) q50 hPrimes q108 p) q28.n) q28.bar) q41) I) X) Y) q28.L) q31 (q413 X Y)) q341 :))

variable [fin : HFinite I]

set_option maxHeartbeats 4000000 in
lemma density_all (c : z.Cell p) :
    z.density (I := I) z.sea z.earth c =
      z.multiple I * z.runs (z.countMaster p) * c.height (z.rhythm 8 c) := by
  (suffices q0 : ∀ (fld : StationField) (kit : Kit fld.K) (L : Type) (n : ℕ), 0 < n → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L)
     (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} {I : Type} [fin : Finite I] (c : Atlas.Chip (maps p)), let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L; let this := he; Atlas.len
     (Atlas.sea (maps p) I) (Atlas.earth (maps p) I) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ fld.K) * Nat.cast (Nat.card L) * Nat.cast n * Nat.cast n) = Nat.cast (Nat.card I) / Nat.cast
     (Nat.card L) * (Nat.cast ⌈bar ^ 2 * Nat.cast n / Real.log (Nat.cast p.val)⌉₊ / Nat.cast n) * (Nat.cast ((fun c => Nat.cast 8 * Atlas.Chip.beat c) c) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast n) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q5 := z.k
      let q15 := GermKit.U.standard Type
      let q16 := z.toSettings
      let q17 := q16.L
      let q31 := fixed ℝ
      let q57 := atlases z
      let q58 := maps z
      let q89 := chip z p
      let q90 := parcel z p I
      let q91 := Transfer.Prog.push ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q89 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q90 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q90 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q15 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q31
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) q16.n) q16.bar) q58) I) (sea z)) (earth z)) c
      have q168 := fun (q92 : ShelfModel.Stage) => have q166 := (fun (q93 : ShelfModel.Sample → StationField) (q94 : Rep q92 q5 q93) => have q101 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q93
        (@Transfer.Prog.models_empty q92) q94 :); have q164 := (fun (q95 : ShelfModel.Sample → Nat.Primes) (q96 : Rep q92 p q95) => have q162 := (fun (q97 : ShelfModel.Sample → ℕ) (q98 : Rep q92 q16.n q97) =>
        have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ q97 q101 q98 :); have q160 := (fun (q99 : ShelfModel.Sample → ℝ) (q100 : Rep q92 q16.bar q99) => have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q31 _ q16.bar _ q99 q102 q100 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q103 :); have q159 := (fun (q105 : Reidx q92)
        (q106 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q93 (q105.run i)) p (q97 (q105.run i)) (q99 (q105.run i))) (q107 : Rep q105.stage q58 q106) => have q110 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
        (fun i => q93 (q105.run i)) (@Transfer.Prog.models_empty q105.stage) (Rep.reidx q94 q105) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q95 (q105.run i)) q110 (Rep.reidx q96 q105) :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q97 (q105.run i)) q111 (Rep.reidx q98 q105) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q99
        (q105.run i)) q112 (Rep.reidx q100 q105) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 _ q58 _ q106 q113 q107 :); have q157 := (fun (q108 : ShelfModel.Sample → Type)
        (q109 : Rep q105.stage I q108) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ I _ q108 q114 q109 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q115 :);
        have q156 := (fun (q117 : Reidx q105.stage) (q118 : (i : ShelfModel.Sample) → Atlas.Land (q106 (q117.run i) (q95 (q105.run (q117.run i)))) (q108 (q117.run i))) (q119 : Rep q117.stage (I := q90) (α := fun (i : ShelfModel.Sample) =>
        Atlas.Land (k₀ := q93 (q105.run (q117.run i))) (p := q95 (q105.run (q117.run i))) (q106 (q117.run i) (q95 (q105.run (q117.run i)))) (q108 (q117.run i))) (sea z) q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q93 (q105.run (q117.run i))) (@Transfer.Prog.models_empty q117.stage) (Rep.reidx (Rep.reidx q94 q105) q117) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
        (fun i => q95 (q105.run (q117.run i))) q120 (Rep.reidx (Rep.reidx q96 q105) q117) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q97 (q105.run (q117.run i))) q121 (Rep.reidx
        (Rep.reidx q98 q105) q117) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q99 (q105.run (q117.run i))) q122 (Rep.reidx (Rep.reidx q100 q105) q117) :); have q124 := (Transfer.Prog.models_push _
        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 _ q58 _ (fun i => q106 (q117.run i)) q123 (@Rep.reidx _ q57 _ q58 q106 q107 q117) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ I _ (fun i => q108
        (q117.run i)) q124 (Rep.reidx q109 q117) :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q125 :); have q155 := (fun (q127 : Reidx q117.stage)
        (q128 : (i : ShelfModel.Sample) → Atlas.Land (q106 (q117.run (q127.run i)) (q95 (q105.run (q117.run (q127.run i))))) (q108 (q117.run (q127.run i)))) (q129 : Rep q127.stage (I := q90) (α := fun (i : ShelfModel.Sample) => Atlas.Land
        (k₀ := q93 (q105.run (q117.run (q127.run i)))) (p := q95 (q105.run (q117.run (q127.run i)))) (q106 (q117.run (q127.run i)) (q95 (q105.run (q117.run (q127.run i))))) (q108 (q117.run (q127.run i)))) (earth z) q128) =>
        have q130 := (Rep.reidx (Rep.reidx (Rep.reidx q98 q105) q117) q127 :); have q131 := (Rep.reidx (Rep.reidx (Rep.reidx q94 q105) q117) q127 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q93
        (q105.run (q117.run (q127.run i)))) (@Transfer.Prog.models_empty q127.stage) q131 :); have q133 := (Rep.reidx (Rep.reidx (Rep.reidx q96 q105) q117) q127 :); have q134 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q95 (q105.run (q117.run (q127.run i)))) q132 q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q97 (q105.run (q117.run (q127.run i)))) q134 q130 :);
        have q136 := (Rep.reidx (Rep.reidx (Rep.reidx q100 q105) q117) q127 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q99 (q105.run (q117.run (q127.run i)))) q135 q136 :);
        have q138 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 _ q58 _ (fun i => q106 (q117.run (q127.run i))) q137 (@Rep.reidx _ q57 _ q58 _ (@Rep.reidx _ q57 _ q58 q106 q107 q117) q127) :);
        have q139 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q138 :); have q154 := (fun (q140 : Reidx q127.stage) (q141 : (i : ShelfModel.Sample) → Atlas.Chip (q106 (q117.run (q127.run (q140.run i))) (q95
        (q105.run (q117.run (q127.run (q140.run i))))))) (q142 : Rep q140.stage c q141) => have q143 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q93 (q105.run (q117.run (q127.run (q140.run i)))))
        (@Transfer.Prog.models_empty q140.stage) (Rep.reidx q131 q140) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q95 (q105.run (q117.run (q127.run (q140.run i))))) q143
        (Rep.reidx q133 q140) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q97 (q105.run (q117.run (q127.run (q140.run i))))) q144 (Rep.reidx q130 q140) :);
        have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q99 (q105.run (q117.run (q127.run (q140.run i))))) q145 (Rep.reidx q136 q140) :); have q147 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 _ q58 _ (fun i => q106 (q117.run (q127.run (q140.run i)))) q146 (@Rep.reidx _ q57 _ q58 _ (@Rep.reidx _ q57 _ q58 _ (@Rep.reidx _ q57 _ q58 q106 q107 q117) q127) q140) :);
        have q148 := (Rep.reidx (Rep.reidx (Rep.reidx q109 q117) q127) q140 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ I _ (fun i => q108 (q117.run (q127.run (q140.run i)))) q147 q148 :);
        have q150 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q90 _ (sea z) _ (fun i => q118 (q127.run (q140.run i))) q149 (@Rep.reidx _ q90 _ _ _ (@Rep.reidx _ q90 _ _ q118 q119 q127) q140) :);
        have q151 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q90 _ (earth z) _ (fun i => q128 (q140.run i)) q150 (@Rep.reidx _ q90 _ _ q128 q129 q140) :); have q152 := (Transfer.Prog.models_push _
        (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q89 _ c _ q141 q151 q142 :); have q153 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) _ q31 _ q152 (@Transfer.tr_std q140.stage Type ℝ) :);
        (Transfer.doneBase q140.stage _ q153 :) :); (Transfer.discharge _ _ q89 _ _ q139 q154 :) :); (Transfer.discharge _ _ q90 _ _ q126 q155 :) :); (Transfer.discharge _ _ q90 _ _ q116 q156 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q105.stage (Type 1) Type) q157 :) :); (Transfer.discharge _ _ q57 _ _ q104 q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℝ) q160 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q92 Type ℕ) q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type Nat.Primes) q164 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 1) StationField) q166 :)
      have q169 := Transfer.doneClose _ _ q168
      let q170 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) q91 q31 q169
      let q171 := q170 / Cell.freq c
      have q172 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q171 (area z)
      have q173 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q170 (Cell.freq c)
      let q193 : (Hy ℝ) := hnatCast q16.n
      let q194 := hcard q17
      let q195 : (Hy ℝ) := hnatCast q194
      let q196 := NF.dg q5 * q195
      have q197 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q195
      let q216 := countMaster z p
      let q217 := runs z q216
      let q218 := multiple z I * q217
      have q219 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
      let q220 := ieval (rhythm z 8) c
      have q221 := @instMulHy._proof_1 ℝ Real.instMul q218 (Cell.height c q220)
      have q222 := @instMulHy._proof_1 ℝ Real.instMul (multiple z I) q217
      have q223 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (hcard I)) q195
      have q231 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast q216) q193
      have q232 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q16.bar
      let q244 : (Hy ℝ) := hnatCast q220
      let q245 := q244 * Cell.tick c
      let q246 := q245 / Cell.freq c
      have q247 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q246 q193
      have q248 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q245 (Cell.freq c)
      have q249 := @instMulHy._proof_1 ℝ Real.instMul q244 (Cell.tick c)
      have q314 := fun (q1 : ShelfModel.Stage) => have q312 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q310 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q308 := (fun (q8 : Reidx q6.stage) (q9 : (i : ShelfModel.Sample) → Kit (q2 (q6.run (q8.run i))).K) (q10 : Rep q8.stage z.kit q9) => have q306 := (fun (q11 : Reidx q8.stage) (q12 : ∀ (i : ShelfModel.Sample), q9 (q11.run i) = q9
        (q11.run i)) => have q304 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q11.stage q17 q13) => have q302 := (fun (q18 : Reidx q11.stage) (q19 : ∀ (i : ShelfModel.Sample), q13 (q18.run i) = q13 (q18.run i)) =>
        have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q11) q18 :); have q300 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q18.stage q16.n q20) => have q298 := (fun (q22 : Reidx q18.stage)
        (q23 : ∀ (i : ShelfModel.Sample), q20 (q22.run i) = q20 (q22.run i)) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage ℕ 0) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run i)) q24 (Rep.reidx q21 q22) :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q25 :); have q296 := (fun
        (q27 : Reidx q22.stage) (q28 : ∀ (i : ShelfModel.Sample), 0 < q20 (q22.run (q27.run i))) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q18) q22) q27 :); have q294 := (fun (q29 : ShelfModel.Sample → ℝ)
        (q30 : Rep q27.stage q16.bar q29) => have q292 := (fun (q32 : Reidx q27.stage) (q33 : ∀ (i : ShelfModel.Sample), q29 (q32.run i) = q29 (q32.run i)) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q34 q22) q27) q32 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run i)))))))) (@Transfer.Prog.models_empty q32.stage) q35 :);
        have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q36 :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx q21 q22) q27) q32 :); have q290 := (fun (q38 : Reidx q32.stage)
        (q39 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run i))))))))).K) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q17 _ (fun i => q13
        (q18.run (q22.run (q27.run (q32.run (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q40 q32) q38) :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q41 :); have q288 := (fun
        (q43 : Reidx q38.stage) (q44 : ∀ (i : ShelfModel.Sample), Finite (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run i)))))))) => have q51 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q32) q38) q43 :); have q286 := (fun
        (q45 : Reidx q43.stage) (q46 : ∀ (i : ShelfModel.Sample), Nonempty (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run i))))))))) => have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
        (fun i => q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run i))))))))))) (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q35 q38) q43) q45) :); have q49 := (Rep.reidx (Rep.reidx (Rep.reidx q48 q38) q43) q45 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run (q27.run (q32.run
        (q38.run (q43.run (q45.run i))))))) q47 q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q29 (q32.run (q38.run (q43.run (q45.run i))))) q50 (Rep.reidx q51 q45) :);
        have q53 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q52 :); have q285 := (fun (q54 : Reidx q45.stage) (q55 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q6.run (q8.run
        (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run i)))))))))))) p (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run i)))))))) (q29 (q32.run (q38.run (q43.run (q45.run
        (q54.run i))))))) (q56 : Rep q54.stage q58 q55) => have q63 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q35 q38) q43) q45) q54 :); have q283 := (fun (q59 : Reidx q54.stage)
        (q60 : ∀ (i : ShelfModel.Sample), q55 (q59.run i) = q55 (q59.run i)) => have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run
        (q43.run (q45.run (q54.run (q59.run i))))))))))))) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q63 q59) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run (q27.run (q32.run
        (q38.run (q43.run (q45.run (q54.run (q59.run i))))))))) q64 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q49 q54) q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q29 (q32.run (q38.run (q43.run
        (q45.run (q54.run (q59.run i))))))) q65 (@Rep.reidx _ q31 _ _ _ (@Rep.reidx _ q31 _ _ _ (Rep.reidx q51 q45) q54) q59) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q57 _ q58 _
        (fun i => q55 (q59.run i)) q66 (@Rep.reidx _ q57 _ q58 q55 q56 q59) :); have q201 := (Rep.reidx (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx (Rep.reidx q40 q32) q38) q43) q45) q54) q59 :);
        have q281 := (fun (q61 : ShelfModel.Sample → Nat.Primes) (q62 : Rep q59.stage p q61) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q61 q67 q62 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
        (@atlas._proof_1 qi1 z p) _ q68 :); have q70 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q69 q69 :); have q280 := (fun (q71 : Reidx q59.stage) (q72 : ∀ (i : ShelfModel.Sample), q55 (q59.run (q71.run i)) (q61
        (q71.run i)) = q55 (q59.run (q71.run i)) (q61 (q71.run i))) => have q278 := (fun (q73 : ShelfModel.Sample → Type) (q74 : Rep q71.stage I q73) => have q75 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q15 _ I _ q73 (@Transfer.Prog.models_empty _) q74)) :); have q277 := (fun (q76 : Reidx q71.stage) (q77 : ∀ (i : ShelfModel.Sample), Finite (q73 (q76.run i))) =>
        have q78 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run i)))))))))))))))
        (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q63 q59) q71) q76) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q61 (q71.run
        (q76.run i))) q78 (Rep.reidx (Rep.reidx q62 q71) q76) :); have q80 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q49 q54) q59) q71) q76 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run i))))))))))) q79 q80 :); have q82 := (Rep.reidx (@Rep.reidx _ q31 _ _ _ (@Rep.reidx _ q31 _ _ _
        (@Rep.reidx _ q31 _ _ _ (Rep.reidx q51 q45) q54) q59) q71) q76 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q29 (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run
        (q76.run i))))))))) q81 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 _ q58 _ (fun i => q55 (q59.run (q71.run (q76.run i)))) q83 (@Rep.reidx _ q57 _ q58 _
        (@Rep.reidx _ q57 _ q58 _ (@Rep.reidx _ q57 _ q58 q55 q56 q59) q71) q76) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q84 :); have q276 := (fun (q86 : Reidx q76.stage)
        (q87 : (i : ShelfModel.Sample) → Atlas.Chip (q55 (q59.run (q71.run (q76.run (q86.run i)))) (q61 (q71.run (q76.run (q86.run i)))))) (q88 : Rep q86.stage c q87) => have q174 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))))))) (@Transfer.Prog.models_empty q86.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q63 q59) q71) q76) q86) :); have q175 := (Rep.reidx (Rep.reidx (Rep.reidx q62 q71) q76) q86 :); have q176 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q61 (q71.run (q76.run (q86.run i)))) q174 q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run
        (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))) q176 (@Rep.reidx _ _ _ _ _ q80 q86) :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q29 (q32.run (q38.run (q43.run (q45.run (q54.run
        (q59.run (q71.run (q76.run (q86.run i)))))))))) q177 (@Rep.reidx _ q31 _ _ _ q82 q86) :); have q179 := (Rep.reidx (@Rep.reidx _ q57 _ q58 _ (@Rep.reidx _ q57 _ q58 _ (@Rep.reidx _ q57 _ q58 q55 q56 q59) q71) q76) q86 :);
        have q180 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 _ q58 _ (fun i => q55 (q59.run (q71.run (q76.run (q86.run i))))) q178 q179 :); have q181 := (Transfer.Prog.models_push _
        (fun ρ => Type) q15 _ I _ (fun i => q73 (q76.run (q86.run i))) q180 (Rep.reidx (Rep.reidx q74 q76) q86) :); have q182 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 z p I) _ q181 :);
        have q183 := (@Transfer.Prog.models_push q86.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q90 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q15 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q31
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) q16.n) q16.bar) q58) I) (sea z) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run
        (q86.run i)))))))))))))))⟩, q61 (q71.run (q76.run (q86.run i)))⟩, q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))⟩, q29 (q32.run (q38.run (q43.run (q45.run (q54.run
        (q59.run (q71.run (q76.run (q86.run i)))))))))⟩, q55 (q59.run (q71.run (q76.run (q86.run i))))⟩, q73 (q76.run (q86.run i))⟩) (fun i => Atlas.sea (q55 (q59.run (q71.run (q76.run (q86.run i)))) (q61 (q71.run (q76.run (q86.run i)))))
        (q73 (q76.run (q86.run i)))) q181 q182 :); have q184 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 z p I) _ q181 :); have q185 := (@Transfer.Prog.models_push q86.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q90 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q90 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q15 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q31
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) q16.n) q16.bar) q58) I) (sea z)) (earth z) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run
        (q71.run (q76.run (q86.run i)))))))))))))))⟩, q61 (q71.run (q76.run (q86.run i)))⟩, q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))⟩, q29 (q32.run (q38.run (q43.run
        (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))⟩, q55 (q59.run (q71.run (q76.run (q86.run i))))⟩, q73 (q76.run (q86.run i))⟩, Atlas.sea (q55 (q59.run (q71.run (q76.run (q86.run i)))) (q61 (q71.run (q76.run
        (q86.run i))))) (q73 (q76.run (q86.run i)))⟩) (fun i => Atlas.earth (q55 (q59.run (q71.run (q76.run (q86.run i)))) (q61 (q71.run (q76.run (q86.run i))))) (q73 (q76.run (q86.run i)))) q183 q184 :);
        have q186 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q89 _ c _ q87 q185 q88 :); have q187 := (@Transfer.Prog.models_empty q86.stage :);
        have q188 := (Transfer.Prog.rep_read _ _ _ _ _ q169 _ q186 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q170 _ (fun i => Atlas.len (Atlas.sea (q55 (q59.run (q71.run (q76.run (q86.run i)))) (q61 (q71.run (q76.run
        (q86.run i))))) (q73 (q76.run (q86.run i)))) (Atlas.earth (q55 (q59.run (q71.run (q76.run (q86.run i)))) (q61 (q71.run (q76.run (q86.run i))))) (q73 (q76.run (q86.run i)))) (q87 i)) q187 q188 :);
        have q190 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p c) _ (@Transfer.Prog.models_push _ _ _ q89 _ c _ q87 q180 q88) :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (Cell.freq c) _ (fun i =>
        (Atlas.Chip.cell (q87 i)).b) q189 q190 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q171 _ (fun i => Atlas.len (Atlas.sea (q55 (q59.run (q71.run (q76.run (q86.run i)))) (q61 (q71.run (q76.run (q86.run i))))) (q73
        (q76.run (q86.run i)))) (Atlas.earth (q55 (q59.run (q71.run (q76.run (q86.run i)))) (q61 (q71.run (q76.run (q86.run i))))) (q73 (q76.run (q86.run i)))) (q87 i) / (Atlas.Chip.cell (q87 i)).b) (@Transfer.Prog.models_empty q86.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q173 _ q191) :); have q198 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run
        (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))))))) q187 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q63 q59) q71) q76) q86) :); have q199 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.dg._proof_1 q5) _ q198 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run
        (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))))))).K)) q187 q199 :); have q202 := (Rep.reidx (Rep.reidx (Rep.reidx q201 q71) q76) q86 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q17 _
        (fun i => q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))))))) q187 q202 :); have q204 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q17) _ q203 :);
        have q205 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q194 _ (fun i => Nat.card (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run
        (q86.run i)))))))))))))) q187 q204 :); have q206 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q194) _ q205 :); have q207 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q195 _ (fun i => Nat.cast
        (Nat.card (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))))))))) q200 q206 :); have q208 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q196 _ (fun i =>
        Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))))))).K) * Nat.cast (Nat.card (q13 (q18.run (q22.run
        (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))))))))) q187 (Transfer.Prog.rep_read _ _ _ _ _ q197 _ q207) :); have q209 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q16.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q187 (@Rep.reidx _ _ _ _ _ q80 q86)) :); have q210 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q193 _ (fun i => Nat.cast
        (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))))))) q208 q209 :); have q211 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q196 q193) _ q210 :); have q212 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run
        (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))))))).K) * Nat.cast (Nat.card (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run
        (q86.run i)))))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))))))) q187 q211 :); have q213 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q31 _ q193 _ (fun i => Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))))))) q212 q209 :); have q214 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul (ent z) q193) _ q213 :); have q215 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run
        (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))))))).K) * Nat.cast (Nat.card (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run
        (q86.run i)))))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run
        (q59.run (q71.run (q76.run (q86.run i))))))))))))) q192 q214 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ I _ (fun i => q73 (q76.run (q86.run i))) q187 (Rep.reidx (Rep.reidx q74 q76) q86) :);
        have q225 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q224 :); have q226 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q73 (q76.run (q86.run i)))) q187 q225 :);
        have q227 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q226 :); have q228 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q73
        (q76.run (q86.run i))))) q187 q227 :); have q229 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q195 _ (fun i => Nat.cast (Nat.card (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run
        (q76.run (q86.run i))))))))))))))) q228 q206 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (multiple z I) _ (fun i => Nat.cast (Nat.card (q73 (q76.run (q86.run i)))) / Nat.cast (Nat.card (q13 (q18.run (q22.run
        (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))))))))) q187 (Transfer.Prog.rep_read _ _ _ _ _ q223 _ q229) :); have q233 := (Transfer.Prog.rep_read _ _ _ _ _ q232 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q31 _ _ _ _ q187 (@Rep.reidx _ q31 _ _ _ q82 q86)) :); have q234 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (wideMaster z) _ (fun i => q29 (q32.run (q38.run (q43.run (q45.run
        (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))) ^ 2 :) q187 q233 :); have q235 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run
        (q59.run (q71.run (q76.run (q86.run i)))))))))))) q234 (@Rep.reidx _ _ _ _ _ q80 q86) :); have q236 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q61 (q71.run (q76.run (q86.run i)))) q235 q175 :);
        have q237 := (Transfer.Prog.rep_read _ _ _ _ _ (step._proof_1 z p (wideMaster z)) _ q236 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q216 _ (fun i => ⌈q29 (q32.run (q38.run (q43.run (q45.run (q54.run
        (q59.run (q71.run (q76.run (q86.run i))))))))) ^ 2 * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))) / Real.log (Nat.cast (q61 (q71.run (q76.run
        (q86.run i)))).val)⌉₊ :) q187 q237 :); have q239 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q216) _ q238 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (hnatCast q216) _ ((fun i =>
        Nat.cast ⌈q29 (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))) ^ 2 * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run
        (q86.run i)))))))))))) / Real.log (Nat.cast (q61 (q71.run (q76.run (q86.run i)))).val)⌉₊ : (ShelfModel.Sample → ℝ)) :) q187 q239 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q193 _ (fun i => Nat.cast (q20
        (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))))))) q240 q209 :); have q242 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q217 _ ((fun i => Nat.cast ⌈q29 (q32.run
        (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))) ^ 2 * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))) / Real.log
        (Nat.cast (q61 (q71.run (q76.run (q86.run i)))).val)⌉₊ / Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))) : (ShelfModel.Sample → ℝ)) :) q230
        (Transfer.Prog.rep_read _ _ _ _ _ q231 _ q241) :); have q243 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q218 _ ((fun i => Nat.cast (Nat.card (q73 (q76.run (q86.run i)))) / Nat.cast (Nat.card (q13 (q18.run (q22.run (q27.run
        (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))))) * (Nat.cast ⌈q29 (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))) ^ 2 * Nat.cast (q20
        (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i)))))))))))) / Real.log (Nat.cast (q61 (q71.run (q76.run (q86.run i)))).val)⌉₊ / Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run
        (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))))))) : (ShelfModel.Sample → ℝ)) :) q187 (Transfer.Prog.rep_read _ _ _ _ _ q222 _ q242) :); have q250 := (Transfer.Prog.rep_read _ _ _ _ _
        (@rhythm._proof_1 qi1 z p 8) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q180 (@Transfer.tr_std _ ℕ _)) :); have q251 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q89 _ (fun i => Atlas.Chip (q55 (q59.run (q71.run (q76.run
        (q86.run i)))) (q61 (q71.run (q76.run (q86.run i)))))) q187 (@Transfer.Prog.rep_readType _ _ _ _ _ q180) :); have q252 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (fixed ℕ) _ (fun i => ℕ) q251
        (@Transfer.tr_std q86.stage Type ℕ) :); have q253 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q89 (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q15 Transfer.Prog.empty q89) (fixed ℕ)) (rhythm z 8) (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q55 (q59.run (q71.run (q76.run (q86.run i)))) (q61 (q71.run (q76.run
        (q86.run i)))))⟩, ℕ⟩) (fun i c => Nat.cast 8 * Atlas.Chip.beat c) q252 q250 :); have q254 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q89 _ c _ q87 q253 q88 :); have q255 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q89 (fixed ℕ) (rhythm z 8) c) _ q254 :); have q256 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q220 _ (fun i => Nat.cast 8 * Atlas.Chip.beat (q87 i)) q187 q255 :);
        have q257 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q220) _ q256 :); have q258 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q244 _ (fun i => Nat.cast (Nat.cast 8 * Atlas.Chip.beat
        (q87 i))) q187 q257 :); have q259 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.tick._proof_1 qi1 z p c) _ (@Transfer.Prog.models_push _ _ _ q89 _ c _ q87 q180 q88) :); have q260 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _
        (Cell.tick c) _ (fun i => (Atlas.Chip.P (q87 i)).μ) q258 q259 :); have q261 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q245 _ (fun i => Nat.cast (Nat.cast 8 * Atlas.Chip.beat (q87 i)) * (Atlas.Chip.P (q87 i)).μ) q187
        (Transfer.Prog.rep_read _ _ _ _ _ q249 _ q260) :); have q262 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q87 i)).b) q261 q190 :); have q263 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q31 _ q246 _ (fun i => Nat.cast (Nat.cast 8 * Atlas.Chip.beat (q87 i)) * (Atlas.Chip.P (q87 i)).μ / (Atlas.Chip.cell (q87 i)).b) q187 (Transfer.Prog.rep_read _ _ _ _ _ q248 _ q262) :); have q264 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q31 _ q193 _ (fun i => Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run i))))))))))))) q263 q209 :); have q265 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q31 _ (Cell.height c q220) _ (fun i => Nat.cast (Nat.cast 8 * Atlas.Chip.beat (q87 i)) * (Atlas.Chip.P (q87 i)).μ / (Atlas.Chip.cell (q87 i)).b / Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run
        (q59.run (q71.run (q76.run (q86.run i))))))))))))) q243 (Transfer.Prog.rep_read _ _ _ _ _ q247 _ q264) :); have q266 := (Transfer.tr_eq _ _ (density z (I := I) (sea z) (earth z) c) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q172 _ q215) (Transfer.Prog.rep_read _ _ _ _ _ q221 _ q265) :);
        have q274 : (∀ (q267 : ShelfModel.Sample), let a₀ := q55 (q59.run (q71.run (q76.run (q86.run q267)))) (q61 (q71.run (q76.run (q86.run q267)))); let this := q39 (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run
          (q86.run q267))))))); let this := q44 (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run q267)))))); let this := Fintype.ofFinite (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run
          (q76.run (q86.run q267))))))))))))); let this := q46 (q54.run (q59.run (q71.run (q76.run (q86.run q267))))); Atlas.len (Atlas.sea (q55 (q59.run (q71.run (q76.run (q86.run q267)))) (q61 (q71.run (q76.run (q86.run q267))))) (q73
          (q76.run (q86.run q267)))) (Atlas.earth (q55 (q59.run (q71.run (q76.run (q86.run q267)))) (q61 (q71.run (q76.run (q86.run q267))))) (q73 (q76.run (q86.run q267)))) (q87 q267) / (Atlas.Chip.cell (q87 q267)).b / (Nat.cast
          (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run q267)))))))))))))))).K) * Nat.cast (Nat.card (q13 (q18.run (q22.run
          (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run q267)))))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run
          (q86.run q267)))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run q267))))))))))))) = Nat.cast (Nat.card (q73 (q76.run (q86.run q267)))) / Nat.cast
          (Nat.card (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run q267)))))))))))))) * (Nat.cast ⌈q29 (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run
          (q86.run q267))))))))) ^ 2 * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run q267)))))))))))) / Real.log (Nat.cast (q61 (q71.run (q76.run
          (q86.run q267)))).val)⌉₊ / Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run q267))))))))))))) * (Nat.cast ((fun c => Nat.cast 8 * Atlas.Chip.beat c)
          (q87 q267)) * (Atlas.Chip.P (q87 q267)).μ / (Atlas.Chip.cell (q87 q267)).b / Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q76.run (q86.run q267))))))))))))) :) := (fun
        (q267 : ShelfModel.Sample) => let q268 := (q71.run (q76.run (q86.run q267)) :); let q269 := (q54.run (q59.run q268) :); let q270 := (q45.run q269 :); let q271 := (q43.run q270 :); let q272 := (q32.run (q38.run q271) :); (@q0 _ (q9
        (q11.run (q18.run (q22.run (q27.run q272))))) _ _ (q28 q272) (q29 q272) (q39 q271) (q44 q270) (q46 q269) (q55 (q59.run q268)) (q61 q268) _ (q77 (q86.run q267)) (q87 q267) :) :); (Transfer.doneBase q86.stage _
        (Transfer.finish _ _ q266 q274) :) :); (Transfer.discharge _ _ q89 _ _ q85 q276 :) :); (Transfer.dischargeProof _ _ _ fin _ q75 q277 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71.stage (Type 1) Type) q278 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ q70 q280 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59.stage Type Nat.Primes) q281 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ q57 _ q58 q58 q55 q55 q56 q56) q283 :) :); (Transfer.discharge _ _ q57 _ _ q53 q285 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty q16) _ (@Transfer.tr_nonempty _ q17 _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx
        (Rep.reidx q40 q32) q38) q43)) q286 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite q16) _ (Transfer.tr_fact (IsHFinite q17) _ q42) q288 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q37 q290 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q30 q30) q292 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type ℝ) q294 :) :); (Transfer.dischargeProof _ _ _
        (Settings.n_pos q16) _ q26 q296 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q21 q21) q298 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℕ) q300 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q14 q14) q302 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage (Type 1) Type) q304 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q9 q9 q10 q10) q306 :) :); (Transfer.discharge _ _ (NF.kits q5) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ _ q2 q3 q6))) q308 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q310 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q312 :)
      exact Transfer.doneClose _ _ q314); clear p I fin density_all c; intro fld kit L n hn bar _ _ _ maps p I fin c a₀ _ _ _ _)
  let := fin
  rw [Atlas.len,Atlas.sea,Atlas.earth,c.P.len_lanes,c.P.length_crate]

  norm_num [Atlas.Chip.D, Atlas.k, ell]
  have hd : (Module.finrank ℚ fld.K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp


omit [HFinite I] in
set_option maxHeartbeats 4000000 in
lemma vol_constant (hp : z.Has p) {X Y : z.Land p I} {a : ℝˢ}
    (ma : z.G.Mod a) (e : ∀ c, z.density X Y c =ₐ[z.G.v] a) :
    z.vol X Y =ₐ[z.G.v] p.log * a := by
  let := z.mod_cloud hp
  unfold vol
  have h : heval (z.cloud p) (z.density X Y) =ₐ[z.G.v] heval (z.cloud p) (fun _ => a) :=
    eval_aeqNative (s := z.G.v) (f := z.density X Y) (g := fun _ => a)
      (z.cloud p) (z.G.mod_mass (z.cloud p)) (by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
                                                    (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} {X Y : Atlas.Land (capture_3 p) I} (capture_4 : Type), ∃ (f' : Atlas.Chip
                                                    (capture_3 p) → ℝ), ∀ (i : Atlas.Chip (capture_3 p)), Atlas.len X Y i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
                                                    (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = f' i from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1
                                                     let q4 := fixed StationField
                                                     let q5 := z.k
                                                     let q12 := fixed ℝ
                                                     let q20 := atlases z
                                                     let q21 := maps z
                                                     let q24 := GermKit.U.standard Type
                                                     let q35 := parcel z p I
                                                     let q55 := chip z p
                                                     let q60 := Arr q55 q12
                                                     let q177 : (Hy ℝ) := hnatCast z.n
                                                     let q178 := hcard z.L
                                                     let q179 : (Hy ℝ) := hnatCast q178
                                                     let q180 := NF.dg q5 * q179
                                                     have q181 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q179
                                                     have q227 := fun (q1 : ShelfModel.Stage) => have q225 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       StationField) q4 _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q223 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q221 := (fun
                                                       (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q219 := (fun
                                                       (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :); have q16 := (Transfer.Prog.rep_readType _
                                                       (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q218 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8
                                                       (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage q21 q18) => have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run i))
                                                       (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q25
                                                       (Rep.reidx q7 q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run i)) q26 (Rep.reidx q9 q17) :);
                                                       have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q27 (Rep.reidx q11 q17) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ q18 q28 q19 :); have q216 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q17.stage I q22) =>
                                                       have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ q22 q29 q23 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q30 :);
                                                       have q215 := (fun (q32 : Reidx q17.stage) (q33 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q32.run i) (q6 (q17.run (q32.run i)))) (q22 (q32.run i))) (q34 : Rep q32.stage X q33) =>
                                                       have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx
                                                       (Rep.reidx q3 q17) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q32.run i))) q36 (Rep.reidx (Rep.reidx q7 q17) q32) :);
                                                       have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q32.run i))) q37 (Rep.reidx (Rep.reidx q9 q17) q32) :);
                                                       have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q32.run i))) q38 (Rep.reidx (Rep.reidx q11 q17) q32) :);
                                                       have q40 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q32.run i)) q39 (@Rep.reidx _ q20 _ q21 q18 q19 q32) :);
                                                       have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q22 (q32.run i)) q40 (Rep.reidx q23 q32) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
                                                       (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q41 :); have q214 := (fun (q43 : Reidx q32.stage) (q44 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q32.run (q43.run i)) (q6 (q17.run (q32.run
                                                       (q43.run i))))) (q22 (q32.run (q43.run i)))) (q45 : Rep q43.stage Y q44) => have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q32.run
                                                       (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q32) q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q32.run (q43.run i)))) q48 (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q32) q43) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                       (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q32.run (q43.run i)))) q49 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q32) q43) :); have q51 := (Rep.reidx (Rep.reidx
                                                       (Rep.reidx q11 q17) q32) q43 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q32.run (q43.run i)))) q50 q51 :);
                                                       have q53 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q32.run (q43.run i))) q52 (@Rep.reidx _ q20 _ q21 _
                                                       (@Rep.reidx _ q20 _ q21 q18 q19 q32) q43) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q53 :); have q56 := (Transfer.Prog.models_push _
                                                       (fun ρ => Type) q24 _ q55 _ (fun i => Atlas.Chip (q18 (q32.run (q43.run i)) (q6 (q17.run (q32.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) q54 :);
                                                       have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q12 _ (fun i => ℝ) q56 (@Transfer.tr_std q43.stage Type ℝ) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                       ρ.1.2 → ρ.2) _ _ q57 :); have q212 := (fun (q46 : ShelfModel.Sample → Type) (q47 : Rep q43.stage z.L q46) => have q205 := (fun (q59 : Obj.El q60) (q61 : Reidx q43.stage)
                                                       (q62 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q32.run (q43.run (q61.run i))) (q6 (q17.run (q32.run (q43.run (q61.run i)))))) → ℝ) (q63 : Rep q61.stage q59 q62) =>
                                                       have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q32) q43) q61 :); have q65 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q32) q43) q61 :);
                                                       have q66 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q32) q43) q61 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run
                                                       (q32.run (q43.run (q61.run i))))) (@Transfer.Prog.models_empty q61.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run
                                                       (q32.run (q43.run (q61.run i))))) q67 q65 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q32.run (q43.run (q61.run i))))) q68 q64 :);
                                                       have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q32.run (q43.run (q61.run i))))) q69 (Rep.reidx q51 q61) :);
                                                       have q71 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q32.run (q43.run (q61.run i)))) q70
                                                       (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q18 q19 q32) q43) q61) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                                                       (ρ.2 ρ.1.1.1.2)) _ _ q71 :); have q166 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q32) q43) q61 :); have q203 := (fun (q73 : Obj.El q55) (q74 : Reidx q61.stage)
                                                       (q75 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q32.run (q43.run (q61.run (q74.run i)))) (q6 (q17.run (q32.run (q43.run (q61.run (q74.run i)))))))) (q76 : Rep q74.stage q73 q75) =>
                                                       let q77 := (Transfer.Prog.push
                                                       ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                       (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q55 (Transfer.Prog.push
                                                       ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2)
                                                       (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q35 (Transfer.Prog.push
                                                       ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
                                                       (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q35 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                       (fun ρ => Type) q24 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20
                                                       (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ)
                                                       (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                       StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) X) Y) q73 :); have q154 := (fun (q78 : ShelfModel.Stage) => have q152 := (fun (q79 : ShelfModel.Sample → StationField)
                                                       (q80 : Rep q78 q5 q79) => have q87 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q79 (@Transfer.Prog.models_empty q78) q80 :); have q150 := (fun
                                                       (q81 : ShelfModel.Sample → Nat.Primes) (q82 : Rep q78 p q81) => have q148 := (fun (q83 : ShelfModel.Sample → ℕ) (q84 : Rep q78 z.n q83) => have q88 := (Transfer.Prog.models_push _
                                                       (fun ρ => ℕ) (fixed ℕ) _ z.n _ q83 q87 q84 :); have q146 := (fun (q85 : ShelfModel.Sample → ℝ) (q86 : Rep q78 z.bar q85) => have q89 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       ℝ) q12 _ z.bar _ q85 q88 q86 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q89 :); have q145 := (fun (q91 : Reidx q78)
                                                       (q92 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q79 (q91.run i)) p (q83 (q91.run i)) (q85 (q91.run i))) (q93 : Rep q91.stage q21 q92) =>
                                                       have q96 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q79 (q91.run i)) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx q80 q91) :);
                                                       have q97 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q81 (q91.run i)) q96 (Rep.reidx q82 q91) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                       (fixed ℕ) _ z.n _ (fun i => q83 (q91.run i)) q97 (Rep.reidx q84 q91) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q85 (q91.run i)) q98
                                                       (Rep.reidx q86 q91) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ q92 q99 q93 :); have q143 := (fun
                                                       (q94 : ShelfModel.Sample → Type) (q95 : Rep q91.stage I q94) => have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ q94 q100 q95 :);
                                                       have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q101 :); have q142 := (fun (q103 : Reidx q91.stage)
                                                       (q104 : (i : ShelfModel.Sample) → Atlas.Land (q92 (q103.run i) (q81 (q91.run (q103.run i)))) (q94 (q103.run i))) (q105 : Rep q103.stage X q104) =>
                                                       have q106 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q79 (q91.run (q103.run i))) (@Transfer.Prog.models_empty q103.stage) (Rep.reidx
                                                       (Rep.reidx q80 q91) q103) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q81 (q91.run (q103.run i))) q106 (Rep.reidx
                                                       (Rep.reidx q82 q91) q103) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q83 (q91.run (q103.run i))) q107 (Rep.reidx
                                                       (Rep.reidx q84 q91) q103) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q85 (q91.run (q103.run i))) q108 (Rep.reidx (Rep.reidx q86 q91) q103) :);
                                                       have q110 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q92 (q103.run i)) q109
                                                       (@Rep.reidx _ q20 _ q21 q92 q93 q103) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q94 (q103.run i)) q110 (Rep.reidx q95 q103) :);
                                                       have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q111 :); have q141 := (fun (q113 : Reidx q103.stage)
                                                       (q114 : (i : ShelfModel.Sample) → Atlas.Land (q92 (q103.run (q113.run i)) (q81 (q91.run (q103.run (q113.run i))))) (q94 (q103.run (q113.run i)))) (q115 : Rep q113.stage Y q114) =>
                                                       have q116 := (Rep.reidx (Rep.reidx (Rep.reidx q84 q91) q103) q113 :); have q117 := (Rep.reidx (Rep.reidx (Rep.reidx q80 q91) q103) q113 :); have q118 := (Transfer.Prog.models_push _
                                                       (fun ρ => StationField) q4 _ z.k _ (fun i => q79 (q91.run (q103.run (q113.run i)))) (@Transfer.Prog.models_empty q113.stage) q117 :); have q119 := (Rep.reidx (Rep.reidx
                                                       (Rep.reidx q82 q91) q103) q113 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q81 (q91.run (q103.run (q113.run i)))) q118 q119 :);
                                                       have q121 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q83 (q91.run (q103.run (q113.run i)))) q120 q116 :); have q122 := (Rep.reidx (Rep.reidx
                                                       (Rep.reidx q86 q91) q103) q113 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q85 (q91.run (q103.run (q113.run i)))) q121 q122 :);
                                                       have q124 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q92 (q103.run (q113.run i))) q123 (@Rep.reidx _ q20 _ q21 _
                                                       (@Rep.reidx _ q20 _ q21 q92 q93 q103) q113) :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q124 :); have q140 := (fun (q126 : Reidx q113.stage)
                                                       (q127 : (i : ShelfModel.Sample) → Atlas.Chip (q92 (q103.run (q113.run (q126.run i))) (q81 (q91.run (q103.run (q113.run (q126.run i))))))) (q128 : Rep q126.stage q73 q127) =>
                                                       have q129 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q79 (q91.run (q103.run (q113.run (q126.run i))))) (@Transfer.Prog.models_empty q126.stage)
                                                       (Rep.reidx q117 q126) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q81 (q91.run (q103.run (q113.run (q126.run i))))) q129
                                                       (Rep.reidx q119 q126) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q83 (q91.run (q103.run (q113.run (q126.run i))))) q130
                                                       (Rep.reidx q116 q126) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q85 (q91.run (q103.run (q113.run (q126.run i))))) q131 (Rep.reidx q122 q126) :);
                                                       have q133 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q92 (q103.run (q113.run (q126.run i)))) q132
                                                       (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q92 q93 q103) q113) q126) :); have q134 := (Rep.reidx (Rep.reidx (Rep.reidx q95 q103) q113) q126 :);
                                                       have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q94 (q103.run (q113.run (q126.run i)))) q133 q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q35 _ X _ (fun i => q104 (q113.run (q126.run i))) q135 (@Rep.reidx _ q35 _ X _ (@Rep.reidx _ q35 _ X q104 q105 q113) q126) :);
                                                       have q137 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q35 _ Y _ (fun i => q114 (q126.run i)) q136 (@Rep.reidx _ q35 _ Y q114 q115 q126) :);
                                                       have q138 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q55 _ q73 _ q127 q137 q128 :); have q139 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                                                       Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) _ q12 _ q138 (@Transfer.tr_std q126.stage Type ℝ) :); (Transfer.doneBase q126.stage _ q139 :) :); (Transfer.discharge _ _ q55 _ _ q125 q140 :) :);
                                                       (Transfer.discharge _ _ q35 _ _ q112 q141 :) :); (Transfer.discharge _ _ q35 _ _ q102 q142 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91.stage
                                                       (Type 1) Type) q143 :) :); (Transfer.discharge _ _ q20 _ _ q90 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 Type ℝ) q146 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 Type ℕ) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 Type Nat.Primes) q150 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 1) StationField) q152 :) :); have q155 := (Transfer.doneClose _ _ q154 :); let q156 := (Transfer.Prog.read
                                                       ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                       (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) q77 q12 q155 :);
                                                       let q157 := (q156 / Cell.freq q73 :); have q158 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q157 (area z) :);
                                                       have q159 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q156 (Cell.freq q73) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
                                                       (q17.run (q32.run (q43.run (q61.run (q74.run i)))))) (@Transfer.Prog.models_empty q74.stage) (@Rep.reidx _ q4 _ _ _ q66 q74) :); have q161 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q32.run (q43.run (q61.run (q74.run i)))))) q160 (Rep.reidx q65 q74) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                       (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q32.run (q43.run (q61.run (q74.run i)))))) q161 (Rep.reidx q64 q74) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _
                                                       (fun i => q10 (q17.run (q32.run (q43.run (q61.run (q74.run i)))))) q162 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q51 q61) q74) :); have q164 := (Rep.reidx (@Rep.reidx _ q20 _ q21 _
                                                       (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q18 q19 q32) q43) q61) q74 :); have q165 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q32.run (q43.run (q61.run (q74.run i))))) q163 q164 :); have q167 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Type) q24 _ I _ (fun i => q22 (q32.run (q43.run (q61.run (q74.run i))))) q165 (Rep.reidx q166 q74) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
                                                       (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q35 _ X _ (fun i => q33 (q43.run (q61.run (q74.run i)))) q167 (@Rep.reidx _ q35 _ X _ (@Rep.reidx _ q35 _ X _ (@Rep.reidx _ q35 _ X q33 q34 q43) q61) q74) :);
                                                       have q169 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q35 _ Y _ (fun i => q44 (q61.run (q74.run i))) q168 (@Rep.reidx _ q35 _ Y _
                                                       (@Rep.reidx _ q35 _ Y q44 q45 q61) q74) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q55 _ q73 _ q75 q169 q76 :);
                                                       have q171 := (@Transfer.Prog.models_empty q74.stage :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ q155 _ q170 :); have q173 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       ℝ) q12 _ q156 _ (fun i => Atlas.len (q33 (q43.run (q61.run (q74.run i)))) (q44 (q61.run (q74.run i))) (q75 i)) q171 q172 :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (@Cell.freq._proof_1 qi1 z p q73) _ (@Transfer.Prog.models_push _ _ _ q55 _ q73 _ q75 q165 q76) :); have q175 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q73) _
                                                       (fun i => (Atlas.Chip.cell (q75 i)).b) q173 q174 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q157 _ (fun i => Atlas.len (q33 (q43.run (q61.run (q74.run i)))) (q44
                                                       (q61.run (q74.run i))) (q75 i) / (Atlas.Chip.cell (q75 i)).b) (@Transfer.Prog.models_empty q74.stage) (Transfer.Prog.rep_read _ _ _ _ _ q159 _ q175) :);
                                                       have q182 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q171 (@Rep.reidx _ q4 _ _ _ q66 q74)) :);
                                                       have q183 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run (q61.run (q74.run i)))))).K)) q171 q182 :);
                                                       have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ z.L _ (fun i => q46 (q61.run (q74.run i))) q171 (Rep.reidx (Rep.reidx q47 q61) q74) :);
                                                       have q185 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 z.L) _ q184 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q178 _ (fun i => Nat.card (q46 (q61.run
                                                       (q74.run i)))) q171 q185 :); have q187 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q178) _ q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       ℝ) q12 _ q179 _ (fun i => Nat.cast (Nat.card (q46 (q61.run (q74.run i))))) q183 q187 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q180 _ (fun i => Nat.cast
                                                       (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run (q61.run (q74.run i)))))).K) * Nat.cast (Nat.card (q46 (q61.run (q74.run i))))) q171 (Transfer.Prog.rep_read _ _ _ _ _ q181 _ q188) :);
                                                       have q190 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q171 (Rep.reidx q64 q74)) :);
                                                       have q191 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q177 _ (fun i => Nat.cast (q8 (q17.run (q32.run (q43.run (q61.run (q74.run i))))))) q189 q190 :);
                                                       have q192 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q180 q177) _ q191 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _ (fun i =>
                                                       Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run (q61.run (q74.run i)))))).K) * Nat.cast (Nat.card (q46 (q61.run (q74.run i)))) * Nat.cast (q8 (q17.run (q32.run (q43.run
                                                       (q61.run (q74.run i))))))) q171 q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q177 _ (fun i => Nat.cast (q8 (q17.run (q32.run (q43.run (q61.run
                                                       (q74.run i))))))) q193 q190 :); have q195 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q177) _ q194 :); have q196 := (Transfer.Prog.models_push _
                                                       (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run (q61.run (q74.run i)))))).K) * Nat.cast (Nat.card (q46 (q61.run
                                                       (q74.run i)))) * Nat.cast (q8 (q17.run (q32.run (q43.run (q61.run (q74.run i)))))) * Nat.cast (q8 (q17.run (q32.run (q43.run (q61.run (q74.run i))))))) q176 q195 :);
                                                       have q197 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q55 _ (fun i => Atlas.Chip (q18 (q32.run (q43.run (q61.run (q74.run i)))) (q6 (q17.run (q32.run (q43.run (q61.run
                                                       (q74.run i)))))))) q171 (@Transfer.Prog.rep_readType _ _ _ _ _ q165) :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q12 _ (fun i => ℝ) q197
                                                       (@Transfer.tr_std q74.stage Type ℝ) :); have q199 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q60 _ q59 _ (fun i => q62 (q74.run i)) q198 (Rep.reidx q63 q74) :);
                                                       have q200 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q55 _ q73 _ q75 q199 q76 :); have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q55 q12 q59 q73) _ q200 :);
                                                       (Transfer.tr_eq _ _ (density z X Y q73) (ieval q59 q73) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q158 _ q196) q201 :) :); (@Transfer.tr_all q61.stage q55 (fun i => Atlas.Chip (q18 (q32.run
                                                       (q43.run (q61.run i))) (q6 (q17.run (q32.run (q43.run (q61.run i))))))) (fun i => density z X Y i = ieval q59 i) (fun i i_1 => Atlas.len (q33 (q43.run (q61.run i))) (q44
                                                       (q61.run i)) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run (q61.run i))))).K) * Nat.cast (Nat.card (q46 (q61.run i))) * Nat.cast (q8
                                                       (q17.run (q32.run (q43.run (q61.run i))))) * Nat.cast (q8 (q17.run (q32.run (q43.run (q61.run i)))))) = q62 i i_1) q72 q203 :) :); have q206 := (@Transfer.tr_ex q43.stage q60 (fun i =>
                                                       Atlas.Chip (q18 (q32.run (q43.run i)) (q6 (q17.run (q32.run (q43.run i))))) → ℝ) (fun f' => ∀ (i : Obj.El q55), density z X Y i = ieval f' i) (fun i f' => ∀ (i_1 : Atlas.Chip (q18
                                                       (q32.run (q43.run i)) (q6 (q17.run (q32.run (q43.run i)))))), Atlas.len (q33 (q43.run i)) (q44 i) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run
                                                       (q43.run i)))).K) * Nat.cast (Nat.card (q46 i)) * Nat.cast (q8 (q17.run (q32.run (q43.run i)))) * Nat.cast (q8 (q17.run (q32.run (q43.run i))))) = f' i_1) q58 q205 :); have q210 := (fun
                                                       (q207 : ShelfModel.Sample) => let q208 := (q17.run (q32.run (q43.run q207)) :); (@q0 (q2 q208) (q6 q208) (q8 q208) (q10 q208) (q18 (q32.run (q43.run q207))) (q22 (q32.run
                                                       (q43.run q207))) (q33 (q43.run q207)) (q44 q207) (q46 q207) :) :); have q211 := (Transfer.finish (Native (density z X Y)) _ q206 q210 :); (Transfer.doneBase q43.stage _ q211 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43.stage (Type 1) Type) q212 :) :); (Transfer.discharge _ _ q35 _ _ q42 q214 :) :); (Transfer.discharge _ _ q35 _ _ q31 q215 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q216 :) :); (Transfer.discharge _ _ q20 _ _ q16 q218 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                       (@Transfer.tr_std q1 Type ℝ) q219 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q221 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                       (@Transfer.tr_std q1 Type Nat.Primes) q223 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q225 :)
                                                     exact Transfer.doneClose _ _ q227); clear p I vol_constant hp X Y e this; intro capture p capture capture capture I X Y capture); exact ⟨_,fun _ => rfl⟩) (by 
                                                                                          (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
                                                                                             (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {a : ℝ}, ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip
                                                                                             (capture_3 p)), a = f' i from (by
                                                                                              set_option backward.isDefEq.respectTransparency false in
                                                                                              rename_i qi1
                                                                                              let q4 := fixed StationField
                                                                                              let q11 := fixed ℝ
                                                                                              let q27 := chip z p
                                                                                              let q32 := Arr q27 q11
                                                                                              have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) =>
                                                                                                have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q74 := (fun
                                                                                                (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q72 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) =>
                                                                                                have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q70 := (fun (q9 : ShelfModel.Sample → ℝ)
                                                                                                (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q9 q13 q10 :);
                                                                                                have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q69 := (fun (q16 : Reidx q1)
                                                                                                (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7 (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage
                                                                                                (maps z) q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run i))
                                                                                                (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                                                                                                (fun i => q5 (q16.run i)) q21 (Rep.reidx q6 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7
                                                                                                (q16.run i)) q22 (Rep.reidx q8 q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q23
                                                                                                (Rep.reidx q10 q16) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
                                                                                                (maps z) _ q17 q24 q18 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q25 :);
                                                                                                have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => Atlas.Chip (q17 i (q5 (q16.run i))))
                                                                                                (@Transfer.Prog.models_empty q16.stage) q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _
                                                                                                (fun i => ℝ) q28 (@Transfer.tr_std q16.stage Type ℝ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :);
                                                                                                have q67 := (fun (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q16.stage a q19) => have q61 := (fun (q31 : Obj.El q32) (q33 : Reidx q16.stage)
                                                                                                (q34 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q33.run i) (q5 (q16.run (q33.run i)))) → ℝ) (q35 : Rep q33.stage q31 q34) =>
                                                                                                have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q33.run i)))
                                                                                                (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q3 q16) q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q33.run i))) q36 (Rep.reidx (Rep.reidx q6 q16) q33) :);
                                                                                                have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q33.run i))) q37 (Rep.reidx
                                                                                                (Rep.reidx q8 q16) q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q33.run i))) q38
                                                                                                (Rep.reidx (Rep.reidx q10 q16) q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)
                                                                                                (atlases z) _ (maps z) _ (fun i => q17 (q33.run i)) q39 (@Rep.reidx _ _ _ _ q17 q18 q33) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q40 :); have q59 := (fun (q42 : Obj.El q27) (q43 : Reidx q33.stage) (q44 : (i : ShelfModel.Sample) → Atlas.Chip
                                                                                                (q17 (q33.run (q43.run i)) (q5 (q16.run (q33.run (q43.run i)))))) (q45 : Rep q43.stage q42 q44) => have q46 := (Transfer.Prog.models_push _
                                                                                                (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q33.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx
                                                                                                (Rep.reidx q3 q16) q33) q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q33.run
                                                                                                (q43.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q33) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                                (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q33.run (q43.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q33) q43) :);
                                                                                                have q49 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q16) q33) q43 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i =>
                                                                                                q9 (q16.run (q33.run (q43.run i)))) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q17 (q33.run (q43.run i))) q50 (@Rep.reidx _ _ _ _ _
                                                                                                (@Rep.reidx _ _ _ _ q17 q18 q33) q43) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q51 :);
                                                                                                have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => Atlas.Chip (q17 (q33.run (q43.run i)) (q5
                                                                                                (q16.run (q33.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                (GermKit.U.standard Type) _ q11 _ (fun i => ℝ) q53 (@Transfer.tr_std q43.stage Type ℝ) :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                ρ.1.2 → ρ.2) q32 _ q31 _ (fun i => q34 (q43.run i)) q54 (@Rep.reidx _ q32 _ q31 q34 q35 q43) :); have q56 := (Transfer.Prog.models_push _
                                                                                                (fun ρ => ρ.1.1.2) q27 _ q42 _ q44 q55 q45 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 q11 q31 q42) _ q56 :);
                                                                                                (Transfer.tr_eq _ _ _ (ieval q31 q42) _ _ (Rep.reidx (Rep.reidx q20 q33) q43) q57 :) :); (@Transfer.tr_all q33.stage q27 (fun i => Atlas.Chip
                                                                                                (q17 (q33.run i) (q5 (q16.run (q33.run i))))) (fun i => a = ieval q31 i) (fun i i_1 => q19 (q33.run i) = q34 i i_1) q41 q59 :) :);
                                                                                                have q62 := (@Transfer.tr_ex q16.stage q32 (fun i => Atlas.Chip (q17 i (q5 (q16.run i))) → ℝ) (fun f' => ∀ (i : Obj.El q27), a = ieval f' i)
                                                                                                (fun i f' => ∀ (i_1 : Atlas.Chip (q17 i (q5 (q16.run i)))), q19 i = f' i_1) q30 q61 :); have q65 := (fun (q63 : ShelfModel.Sample) => @q0 (q2
                                                                                                (q16.run q63)) (q5 (q16.run q63)) (q7 (q16.run q63)) (q9 (q16.run q63)) (q17 q63) (q19 q63) :); have q66 := (Transfer.finish (Native fun
                                                                                                (x : Obj.El q27) => a) _ q62 q65 :); (Transfer.doneBase q16.stage _ q66 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                                (@Transfer.tr_std q16.stage Type ℝ) q67 :) :); (Transfer.discharge _ _ (atlases z) _ _ q15 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                                (@Transfer.tr_std q1 Type ℝ) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q72 :) :);
                                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q74 :) :);
                                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q76 :)
                                                                                              exact Transfer.doneClose _ _ q78); clear p vol_constant hp X Y a ma e this; intro capture p capture capture capture a); exact ⟨_,fun _ => rfl⟩) (fun c _ => e c)
  rw [heval_const] at h
  exact h.trans ((z.mass_cloud hp).mul_right ma)

lemma vol_all (hp : z.Has p) (mi : z.G.Mod (z.multiple I)) :
    z.vol (I := I) (p := p) z.sea z.earth =ₐ[z.G.v] (2*z.bar) * (z.multiple I * z.wideMaster) := by
  rw [show (2*z.bar) * (z.multiple I * z.wideMaster) =
    p.log * (z.multiple I * (z.wideMaster / p.log) * (2*z.bar)) by
      have := p.log_pos.ne'; field_simp]
  refine z.vol_constant hp (by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := z.toSettings
                                let q3 := multiple z I
                                let q4 := HPrime.log p
                                let q5 := wideMaster z / q4
                                let q6 := q3 * q5
                                have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q8 := q2.bar
                                let q9 := 2 * q8
                                let q10 := q6 * q9
                                have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q12 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                let q13 := Tropic.Step.one q12
                                have q14 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.u) q8 q13) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                let q15 := Scale.v q2.r
                                have q16 := Tropic.Step.cmp_link q12 q15 q8 q13 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                let q17 := Tropic.Op.inv q12 q4
                                let q18 := Scale.v q2.h
                                let q19 := Scale.v q2.G
                                let q20 : (Obj.El (fixed ℝ)) := 1 / 2
                                let q21 := Tropic.Op.sub q12 q20 q4
                                let q22 : (Tropic.Basis q12) := { base := 31, env := Tropic.fork q12 7 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q13) fun h => q10) (Tropic.fork q12 2 (fun h => q8) fun h => q8 ^ 2))
                                                                    (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => q4) fun h => q17) (Tropic.fork q12 6 (fun h => q5) fun h => q3))) (Tropic.fork q12 11 (Tropic.fork q12 9 (Tropic.fork q12 8
                                  (fun h => q6) fun h => q9) (Tropic.fork q12 10 (fun h => q18) fun h => Tropic.Step.cost q12 q18)) (Tropic.fork q12 13 (Tropic.fork q12 12 (fun h => q19) fun h => Tropic.Step.cost q12 q19)
                                  (Tropic.fork q12 14 (fun h => Tropic.Op.inv q12 2) (Tropic.fork q12 15 (fun h => q20) fun h => q21)))) }
                                have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q22 0 q13 31 rfl rfl)
                                let q24 := Tropic.Mag.join q12 (Tropic.Mag.join q12 q19 q15) q18
                                have q25 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q23)
                                have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 2) _ (@Tropic.Mag.ofUnit q12 q22 q24 _ (@Tropic.Mag.ofPow q12 q22 q8 _ (@Tropic.spot_intro q12 q22 2 q8 31 rfl rfl) _ _
                                  (@Tropic.spot_intro q12 q22 3 _ 31 rfl rfl) 2 rfl (Tropic.Step.cmp_z _ _ _ _ q14)))
                                have q47 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q24 _ q18 (@Tropic.Mag.rootMark q12 q24))
                                have q50 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q24 _ q18 (@Tropic.Mag.rootMark q12 q24))
                                have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q22 2 q8 31 rfl rfl) _ _ (Tropic.spot_intro q12 q22 0 q13 31 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q14) q50
                                let q53 := Tropic.Step.two q12
                                have q54 := Tropic.Op.scaleMul q12 2 q8 q9 1 2 rfl (Tropic.Op.castRow q12 2)
                                have q55 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q22 9 q9 31 rfl rfl) _ _ (Tropic.spot_intro q12 q22 2 q8 31 rfl rfl) _ _ q54
                                have q56 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzNeg _ _ _ q55)
                                have q66 := Tropic.spot_intro q12 q22 14 (Tropic.Op.inv q12 2) 31 rfl rfl
                                have q67 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
                                have q68 := Tropic.Lin.rscale _ _ _ _ q66 _ _ (Tropic.spot_intro q12 q22 0 q13 31 rfl rfl) _ _ q67
                                have q69 := Tropic.Op.scaleMul _ _ _ q20 _ _ (Tropic.Op.divRow q12 q13 2) (Tropic.Op.oneRow q12)
                                have q70 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q22 15 q20 31 rfl rfl) _ _ q66 _ _ q69
                                have q71 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q70 2) _ (@Tropic.Lin.rzTimes q12 q22 _ (@Tropic.Lin.radd q12 q22 q21 _ (@Tropic.spot_intro q12 q22 16 q21 31 rfl rfl) q4 _
                                  (Tropic.spot_intro q12 q22 4 q4 31 rfl rfl) q20 _ (Tropic.spot_intro q12 q22 15 q20 31 rfl rfl) (@Tropic.Op.subRow q12 q20 q4)) 2)
                                have q72 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q68 _ q71)
                                have q75 := @Iff.mp _ (Tropic.Good q12 true true q21) (Tropic.Op.leSub q12 q20 q4) (And.left (HPrime.log_bounds p))
                                have q76 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q12 q22 16 q21 31 rfl rfl) q75
                                have q77 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) q76 2
                                have q80 := fun (q65 : ¬Tropic.Cmp q12 q53 q13 q4) => have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q22 4 q4 31 rfl rfl) q65 :); have q74 := (Tropic.Lin.times _ _ _ _
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q73 2 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ q72 _ (Tropic.Lin.plus _ _ _ _ _ q74 _ q77) :);
                                  (Tropic.Lin.finish q12 q22 true q13 true (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro q12 q22 0 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 31 14)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 31 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 14)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 31 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) 2))) q78 0 (@Tropic.checked q12 q22 _ 31 rfl rfl) (Tropic.Step.pos_one q12) :)
                                have q81 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q22 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q12 q22 4 q4 31 rfl rfl) (Classical.byContradiction q80) q16 (Tropic.Mag.twoMark q12 q24)
                                have q84 := Tropic.checked q12 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7))
                                  (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8))
                                  (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))
                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))))))) 31 rfl rfl
                                have q86 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q22 11 _ 31 rfl rfl) (@Tropic.Mag.rightMark q12 q24 _ q18 (@Tropic.Mag.rootMark q12 q24))
                                have q87 := @Iff.mp _ (¬Tropic.Cmp q12 q15 q18 q13) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                have q88 := Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q22 10 q18 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q22 11 _ 31 rfl rfl) (Tropic.Step.cost_lb q12 q18) (Tropic.Step.cmp_z _ _ _ _ q87)
                                  (Tropic.Mag.twoMark q12 q24)
                                have q89 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q23) _ (Tropic.Mag.plus _ _ _ _ q86 _ q88)
                                have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q22 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q12 q22 10 q18 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                  (@Settings.on_h q2))) q16 _ q89 (@Tropic.checked q12 q22 _ 31 rfl rfl)
                                have q91 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q22 13 _ 31 rfl rfl) q47
                                have q92 := @Iff.mp _ (¬Tropic.Cmp q12 q18 q19 q13) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                have q93 := Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q22 12 q19 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q22 13 _ 31 rfl rfl) (Tropic.Step.cost_lb q12 q19) (Tropic.Step.cmp_z _ _ _ _ q92)
                                  (Tropic.Mag.twoMark q12 q24)
                                have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q23) _ (Tropic.Mag.plus _ _ _ _ q91 _ q93)
                                have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q22 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q12 q22 12 q19 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                  (@Settings.on_h q2))) q16 _ q94 (@Tropic.checked q12 q22 _ 31 rfl rfl)
                                have q97 := fun (q1 : ¬Scale.Mod q2.G q10) => have q31 := (fun (q27 : Tropic.Good q12 false false q4) => have q28 := (Iff.mpr (Tropic.Step.inv_good q12 q4 q17 rfl false false) q27 :);
                                  have q29 := (Tropic.Step.prod_right _ _ _ q5 (Tropic.Op.divRow q12 (q8 ^ 2) q4) q28 :); have q30 := (Tropic.Step.prod_left q12 q6 q9 q10 rfl (Tropic.Step.prod_right q12 q3 q5 q6 rfl q29) :);
                                  (Tropic.Step.cmp_z q12 q19 q10 q13 q1 q30 :) :); have q32 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q22 4 q4 31 rfl rfl) _ _ (Tropic.spot_intro q12 q22 5 q17 31 rfl rfl) rfl q31 :);
                                  have q33 := (Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q32) :); have q36 := (fun (q34 : Tropic.Good q12 false false q5) => have q35 := (Tropic.Step.prod_left q12 q6 q9 q10 rfl
                                  (Tropic.Step.prod_right q12 q3 q5 q6 rfl q34) :); (Tropic.Step.cmp_z q12 q19 q10 q13 q1 q35 :) :); have q37 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q22 3 (q8 ^ 2) 31 rfl rfl) _ _
                                  (Tropic.spot_intro q12 q22 5 q17 31 rfl rfl) _ _ (Tropic.spot_intro q12 q22 6 q5 31 rfl rfl) (Tropic.Op.divRow q12 (q8 ^ 2) q4) q36 :); have q40 := (fun (q38 : Tropic.Good q12 false false q6) =>
                                  Tropic.Step.cmp_z q12 q19 q10 q13 q1 (Tropic.Step.prod_left q12 q6 q9 q10 rfl q38) :); have q41 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q22 7 q3 31 rfl rfl) _ _
                                  (Tropic.spot_intro q12 q22 6 q5 31 rfl rfl) _ _ (Tropic.spot_intro q12 q22 8 q6 31 rfl rfl) rfl q40 :); have q42 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q37) _
                                  (Tropic.Mag.ofUnit _ _ q24 _ q41) :); have q43 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q33 _ q42) :); have q46 := (fun (q44 : Tropic.Good q12 false false q3) =>
                                  have q45 := (Tropic.Step.prod_left q12 q6 q9 q10 rfl (Tropic.Step.prod_left q12 q3 q5 q6 rfl q44) :); (Tropic.Step.cmp_z q12 q19 q10 q13 q1 q45 :) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _
                                  (Tropic.spot_intro q12 q22 7 q3 31 rfl rfl) _ _ (Tropic.spot_intro q12 q22 0 q13 31 rfl rfl) mi q46 q47 :); have q49 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q22 q24 _
                                  (@Tropic.Mag.ofMul q12 q22 q6 _ (Tropic.spot_intro q12 q22 8 q6 31 rfl rfl) q9 _ (@Tropic.spot_intro q12 q22 9 q9 31 rfl rfl) q10 _ (@Tropic.spot_intro q12 q22 1 q10 31 rfl rfl) rfl
                                  (@Tropic.Step.cmp_z q12 q19 q10 q13 q1))) _ q48 :); have q61 := (fun (q59 : Tropic.Good q12 false false q9) => Tropic.Step.cmp_z q12 q19 q10 q13 q1 (Tropic.Step.prod_right q12 q6 q9 q10 rfl q59) :);
                                  have q63 := (fun (q52 : ¬Tropic.Cmp q12 q53 q9 q8) => have q57 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q22 2 q8 31 rfl rfl) q52 :); have q58 := (Tropic.Lin.times _ _ _ _
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q57 2 :); (Tropic.Lin.finish q12 q22 false q9 true (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.spot_intro q12 q22 9 q9 31 rfl rfl) (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 31 2))) 2)) (Tropic.Lin.plus _ _ _ _ _ q56 _ q58) 0 (@Tropic.checked q12 q22 _ 31 rfl rfl) q61 :) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _
                                  (Tropic.spot_intro q12 q22 9 q9 31 rfl rfl) _ _ (Tropic.spot_intro q12 q22 2 q8 31 rfl rfl) (Classical.byContradiction q63) q61 (Tropic.Mag.twoMark q12 q24) :); have q82 := (Tropic.Mag.plus _ _ _ _
                                  (Tropic.Mag.times _ _ _ _ q51 3) _ (Tropic.Mag.plus _ _ _ _ q64 _ q81) :); have q83 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q49 _ q82) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                  (Tropic.spot_intro q12 q22 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q12 q22 1 q10 31 rfl rfl) q1 q16 _ q83 q84 :); have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q85 q90) q95 :);
                                  (Tropic.Mag.finish _ _ q96 :)
                                exact Classical.byContradiction q97)) fun c => ?_
  rw [density_all]
  have e := z.beats_full p c
  exact (((z.run_master p).2).mul_left mi).mul e (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := z.toSettings
                                                      let q3 := Scale.v q2.G
                                                      let q4 := multiple z I
                                                      let q5 := runs z (countMaster z p)
                                                      let q6 := q4 * q5
                                                      have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                      let q9 := q2.bar
                                                      let q10 := Tropic.Step.one q8
                                                      have q11 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q9 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                      let q12 := Scale.v q2.r
                                                      have q13 := Tropic.Step.cmp_link q8 q12 q9 q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                      let q14 := HPrime.log p
                                                      let q15 := wideMaster z / q14
                                                      have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q17 := Tropic.Op.inv q8 2
                                                      let q18 : (Obj.El (fixed ℝ)) := 1 / 2
                                                      let q19 := Tropic.Op.sub q8 q18 q14
                                                      let q20 := q9 ^ 2
                                                      let q21 := Tropic.Op.inv q8 q14
                                                      let q22 := Scale.v q2.h
                                                      let q23 : (Tropic.Basis q8) := { base := 25, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q6) (Tropic.fork q8 2 (fun h => q4)
                                                                                         fun h => q5)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5 - q15) fun h => q15) (Tropic.fork q8 6 (fun h => q17) fun h => q18))) (Tropic.fork q8 11
                                                        (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q19) fun h => q14) (Tropic.fork q8 10 (fun h => q9) fun h => q20)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => q21) fun h => q22)
                                                        (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8 q22) (Tropic.fork q8 15 (fun h => q3) fun h => Tropic.Step.cost q8 q3)))) }
                                                      have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q23 0 q10 25 rfl rfl)
                                                      have q25 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q24)
                                                      let q33 := Tropic.Step.two q8
                                                      let q34 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q3 q12) q22
                                                      have q35 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q24)
                                                      have q38 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q34 _ q22 (@Tropic.Mag.rootMark q8 q34))
                                                      have q42 := Tropic.Op.scaleMul _ _ _ q18 _ _ (Tropic.Op.divRow q8 q10 2) (Tropic.Op.oneRow q8)
                                                      have q43 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q23 7 q18 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 6 q17 25 rfl rfl) _ _ q42
                                                      have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q23 8 q19 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 9 q14 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 7 q18 25 rfl rfl)
                                                        (Tropic.Op.subRow q8 q18 q14)
                                                      have q45 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q44)
                                                      have q47 := @Iff.mp _ (Tropic.Good q8 true true q19) (Tropic.Op.leSub q8 q18 q14) (And.left (HPrime.log_bounds p))
                                                      have q48 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q8 q23 8 q19 25 rfl rfl) q47
                                                      have q50 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                                      have q52 := fun (q41 : ¬Tropic.Promo q8 true q17 q14) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q23 9 q14 25 rfl rfl) q41 :);
                                                        have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q48 :);
                                                        (Tropic.Lin.finish q8 q23 true q17 true (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q8 q23 6 q17 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 6)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q49) 0 (@Tropic.checked q8 q23 _ 25 rfl rfl)
                                                           (Tropic.Op.scalePos _ _ _ _ q50) :)
                                                      have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
                                                      have q56 := fun (q54 : Tropic.Good q8 false false q17) => Tropic.Op.scalePos _ _ _ _ q50 (Tropic.Step.of_zero _ _ true q54)
                                                      have q57 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q23 9 q14 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 12 q21 25 rfl rfl) rfl (Tropic.Step.cmp_link _ q33 _ _ q53 q56)
                                                      have q58 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q57)
                                                      have q61 := fun (q59 : Tropic.Good q8 false false q20) => Tropic.Step.cmp_z _ _ _ _ q11 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q9 q20 1 rfl) q59)
                                                      have q64 := fun (q62 : Tropic.Good q8 false false q21) => Tropic.Step.cmp_link _ q33 _ _ q53 q56 (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q14 q21 rfl _ _) q62)
                                                      have q65 := Tropic.Step.prod_nz q8 q20 q21 q15 (Tropic.Op.divRow q8 q20 q14) q61 q64
                                                      have q66 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q23 11 q20 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 12 q21 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 5 q15 25 rfl rfl)
                                                        (Tropic.Op.divRow q8 q20 q14) q65
                                                      have q67 := Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.ofUnit _ _ q34 _ q66)
                                                      have q68 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q34 _ q22 (@Tropic.Mag.rootMark q8 q34))
                                                      have q69 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 10 q9 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 0 q10 25 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                                        (Tropic.Step.cmp_z _ _ _ _ q11) q68
                                                      have q75 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q8 q23 _ (@Tropic.Lin.rscale q8 q23 q17 _ (Tropic.spot_intro q8 q23 6 q17 25 rfl rfl) q10 _
                                                        (Tropic.spot_intro q8 q23 0 q10 25 rfl rfl) 2 1 q50) _ (@Tropic.Lin.rzPlus q8 q23 _ (@Tropic.Lin.rzTimes q8 q23 _ q43 2) _ (@Tropic.Lin.rzTimes q8 q23 _ q44 2)))
                                                      have q78 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q23 8 q19 25 rfl rfl) q47
                                                      have q79 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q78 2
                                                      have q82 := fun (q74 : ¬Tropic.Cmp q8 q33 q10 q14) => have q76 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q23 9 q14 25 rfl rfl) q74 :);
                                                        have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q76 2 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ q75 _
                                                        (Tropic.Lin.plus _ _ _ _ _ q77 _ q79) :); (Tropic.Lin.finish q8 q23 true q10 true (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro q8 q23 0 q10 25 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                     (Tropic.Pack.spot (Nat.pow 25 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                     (Nat.pow 25 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 6)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 25 7)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) 2) (Tropic.Pack.times
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) 2))) q80 0 (@Tropic.checked q8 q23 _ 25 rfl rfl) (Tropic.Step.pos_one q8) :)
                                                      have q83 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 9 q14 25 rfl rfl) (Classical.byContradiction q82) q13
                                                        (Tropic.Mag.twoMark q8 q34)
                                                      have q87 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q23 14 _ 25 rfl rfl) (@Tropic.Mag.rightMark q8 q34 _ q22 (@Tropic.Mag.rootMark q8 q34))
                                                      have q88 := @Iff.mp _ (¬Tropic.Cmp q8 q12 q22 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                      have q89 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q8 q23 13 q22 25 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 14 _ 25 rfl rfl) (Tropic.Step.cost_lb q8 q22)
                                                        (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.twoMark q8 q34)
                                                      have q90 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q24) _ (Tropic.Mag.plus _ _ _ _ q87 _ q89)
                                                      have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 13 q22 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                        (@Settings.on_h q2))) q13 _ q90 (@Tropic.checked q8 q23 _ 25 rfl rfl)
                                                      have q92 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q23 16 _ 25 rfl rfl) q38
                                                      have q93 := @Iff.mp _ (¬Tropic.Cmp q8 q22 q3 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                      have q94 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q8 q23 15 q3 25 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 16 _ 25 rfl rfl) (Tropic.Step.cost_lb q8 q3)
                                                        (Tropic.Step.cmp_z _ _ _ _ q93) (Tropic.Mag.twoMark q8 q34)
                                                      have q95 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q24) _ (Tropic.Mag.plus _ _ _ _ q92 _ q94)
                                                      have q96 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 15 q3 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                        (@Settings.on_h q2))) q13 _ q95 (@Tropic.checked q8 q23 _ 25 rfl rfl)
                                                      have q112 := Tropic.checked q8 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))))))) 25 rfl rfl
                                                      have q114 := fun (q1 : ¬Grow q3 q6 1) => have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.ofUnit q8 q23 q3 _ (@Tropic.Mag.ofMul q8 q23 q4 _
                                                        (@Tropic.spot_intro q8 q23 2 q4 25 rfl rfl) q5 _ (@Tropic.spot_intro q8 q23 3 q5 25 rfl rfl) q6 _ (@Tropic.spot_intro q8 q23 1 q6 25 rfl rfl) rfl
                                                        (@Tropic.Step.cmp_z q8 q3 q6 q10 q1))) :); have q29 := (fun (q27 : Tropic.Good q8 false false q4) => Tropic.Step.cmp_z q8 q3 q6 q10 q1 (Tropic.Step.prod_left q8 q4 q5 q6 rfl q27) :);
                                                        have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 2 q4 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 0 q10 25 rfl rfl) mi q29 (Tropic.Mag.rootMark q8 q3) :);
                                                        have q36 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q23 2 q4 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 3 q5 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q6 25 rfl rfl) rfl
                                                        (Tropic.Step.cmp_z q8 q3 q6 q10 q1) :); have q37 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.ofUnit _ _ q34 _ q36) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _
                                                        (Tropic.spot_intro q8 q23 2 q4 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 0 q10 25 rfl rfl) mi q29 q38 :); have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.ofUnit q8 q23 q34 _
                                                        (@Tropic.Mag.ofPow q8 q23 q9 _ (@Tropic.spot_intro q8 q23 10 q9 25 rfl rfl) q20 _ (@Tropic.spot_intro q8 q23 11 q20 25 rfl rfl) 2 rfl (Tropic.Step.cmp_z _ _ _ _ q11))) :);
                                                        have q72 := (fun (q70 : Tropic.Good q8 false false q5) => Tropic.Step.cmp_z q8 q3 q6 q10 q1 (Tropic.Step.prod_right q8 q4 q5 q6 rfl q70) :); have q98 := (fun
                                                        (q32 : Tropic.Cmp q8 q33 q5 q15) => have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 3 q5 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 5 q15 25 rfl rfl) q32 q72
                                                        (Tropic.Mag.twoMark q8 q34) :); have q84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q69 2) _ (Tropic.Mag.plus _ _ _ _ q73 _ q83) :); have q85 := (Tropic.Mag.plus _ _ _ _
                                                        (Tropic.Mag.plus _ _ _ _ q37 _ q40) _ (Tropic.Mag.plus _ _ _ _ q67 _ q84) :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q10 25 rfl rfl) _ _
                                                        (Tropic.spot_intro q8 q23 1 q6 25 rfl rfl) q1 q13 _ q85 (@Tropic.checked q8 q23 _ 25 rfl rfl) :); have q97 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q86 q91) q96 :);
                                                        (Tropic.Mag.finish _ _ q97 :) :); have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q23 5 q15 25 rfl rfl) q98 :); have q105 := (fun
                                                        (q102 : Tropic.Good q8 true true q5) => have q103 := (Tropic.Step.sign_zero q8 q5 (@And.left _ _ (@run_master z p)) q102 :); (Tropic.Step.cmp_z q8 q3 q6 q10 q1
                                                        (Tropic.Step.prod_right q8 q4 q5 q6 rfl q103) :) :); have q107 := (fun (q31 : ¬Tropic.Promo q8 true q5 (q5 - q15)) => have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 25 5))) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (@Tropic.Lin.ofNotPromo q8 q23 q5 _ _ _ (@Tropic.spot_intro q8 q23 4 _ 25 rfl rfl) q31) :);
                                                        have q101 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q23 _ q5 _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 4 _ 25 rfl rfl) q15 _
                                                        (@Tropic.spot_intro q8 q23 5 q15 25 rfl rfl) q5 _ (Tropic.spot_intro q8 q23 3 q5 25 rfl rfl) (@Tropic.Op.subRow q8 q5 q15))) _ q100 :); (Tropic.Lin.finish q8 q23 true q5 true
                                                        (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q8 q23 3 q5 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot
                                                        (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 25 4))))) q101 0 (@Tropic.checked q8 q23 _ 25 rfl rfl) q105 :) :); have q108 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q107) :);
                                                        have q109 := (Tropic.Mag.strong _ _ q3 _ _ _ (@Tropic.spot_intro q8 q23 4 _ 25 rfl rfl) _ _ (Tropic.spot_intro q8 q23 0 q10 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                        (@run_master z p))) (Tropic.Step.cmp_link _ q33 _ _ q108 q72) :); have q110 := (Tropic.Mag.plus _ _ _ _ q109 _ (@Tropic.Mag.weak q8 q23 q3 q33 q5 _
                                                        (Tropic.spot_intro q8 q23 3 q5 25 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 4 _ 25 rfl rfl) q108 q72 (@Tropic.Mag.twoMark q8 q3)) :); have q111 := (Tropic.Mag.plus _ _ _ _ q26 _
                                                        (Tropic.Mag.plus _ _ _ _ q30 _ q110) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q10 25 rfl rfl) _ _
                                                        (Tropic.spot_intro q8 q23 1 q6 25 rfl rfl) q1 q13 _ q111 q112 :); (Tropic.Mag.finish _ _ q113 :)
                                                      exact Classical.byContradiction q114)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  rename_i qi1
                                                                                                  let q2 := z.toSettings
                                                                                                  let q3 := Scale.v q2.G
                                                                                                  have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                                                                  let q5 := Cell.height c (ieval (rhythm z 8) c)
                                                                                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                  let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                                  let q8 := q2.bar
                                                                                                  let q9 := Tropic.Step.one q7
                                                                                                  have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q8 q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                                                                  let q11 := Scale.v q2.r
                                                                                                  have q12 := Tropic.Step.cmp_link q7 q11 q8 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                  have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                  let q15 := 2 * q8
                                                                                                  let q16 := q5 - q15
                                                                                                  have q17 := Tropic.Op.scaleMul q7 2 q8 q15 1 2 rfl (Tropic.Op.castRow q7 2)
                                                                                                  let q18 := Scale.v q2.h
                                                                                                  let q19 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q5)
                                                                                                                                     (Tropic.fork q7 2 (fun h => q16) fun h => q15)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q8) fun h =>
                                                                                                    q18) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q18) (Tropic.fork q7 7 (fun h => q3) fun h => Tropic.Step.cost q7 q3))) }
                                                                                                  have q20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q19 3 q15 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q8 11 rfl rfl) _ _ q17
                                                                                                  have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q15 11 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q7 q19 1 q5 11 rfl rfl) (Tropic.Op.subRow q7 q5 q15)
                                                                                                  have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
                                                                                                  let q24 := Tropic.Step.two q7
                                                                                                  let q25 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 q11) q18
                                                                                                  have q26 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q25)
                                                                                                  have q27 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q9 11 rfl rfl) (And.right
                                                                                                    (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rightMark _ _ _ _ q26)
                                                                                                  have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 0 q9 11 rfl rfl)
                                                                                                  have q31 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q19 6 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 q25 _ q18
                                                                                                    (Tropic.Mag.rootMark q7 q25))
                                                                                                  have q32 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q18 q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                                                                  have q33 := Tropic.spot_intro q7 q19 6 (Tropic.Step.cost q7 q18) 11 rfl rfl
                                                                                                  have q34 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q7 q19 5 q18 11 rfl rfl) _ _ q33 (Tropic.Step.cost_lb q7 q18)
                                                                                                    (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q7 q25)
                                                                                                  have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q30) _ (Tropic.Mag.plus _ _ _ _ q31 _ q34)
                                                                                                  have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 5 q18 11 rfl rfl)
                                                                                                    (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q12 _ q35 (@Tropic.checked q7 q19 _ 11 rfl rfl)
                                                                                                  have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q19 8 _ 11 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q26)
                                                                                                  have q38 := @Iff.mp _ (¬Tropic.Cmp q7 q18 q3 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                                                                  have q39 := Tropic.spot_intro q7 q19 8 (Tropic.Step.cost q7 q3) 11 rfl rfl
                                                                                                  have q40 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q7 q19 7 q3 11 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q7 q3)
                                                                                                    (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q7 q25)
                                                                                                  have q41 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q30) _ (Tropic.Mag.plus _ _ _ _ q37 _ q40)
                                                                                                  have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 7 q3 11 rfl rfl)
                                                                                                    (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q12 _ q41 (@Tropic.checked q7 q19 _ 11 rfl rfl)
                                                                                                  have q51 := @Cell.height_nonneg qi1 z p c (ieval (rhythm z 8) c)
                                                                                                  have q58 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q9 q16) (@Iff.refl _) e
                                                                                                  have q61 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                                                                  have q63 := fun (q1 : ¬Grow q3 q5 1) => have q44 := (fun (q23 : Tropic.Cmp q7 q24 q5 q8) => have q28 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q7 q19 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q8 11 rfl rfl) q23 (Tropic.Step.cmp_z q7 q3 q5 q9 q1)
                                                                                                    (Tropic.Mag.twoMark q7 q25) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 11 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q7 q19 1 q5 11 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) (@Tropic.checked q7 q19 _ 11 rfl rfl) :);
                                                                                                    have q43 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q36) q42 :); (Tropic.Mag.finish _ _ q43 :) :);
                                                                                                    have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 4 q8 11 rfl rfl) q44 :); have q46 := (Tropic.Lin.times _ _ _ _
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q45 2 :); have q53 := (fun (q50 : Tropic.Good q7 true true q5) =>
                                                                                                    Tropic.Step.cmp_z q7 q3 q5 q9 q1 (Tropic.Step.sign_zero q7 q5 q51 q50) :); have q55 := (fun (q13 : ¬Tropic.Promo q7 true q5 q16) =>
                                                                                                    have q47 := (Tropic.Lin.ofNotPromo q7 q19 q5 true q16 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q7 q19 2 q16 11 rfl rfl) q13 :);
                                                                                                    have q48 := (Tropic.Lin.plus q7 q19 true q5 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) 2) q46 (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.spot (Nat.pow 11 2))) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q22) _ q48 :);
                                                                                                    (Tropic.Lin.finish q7 q19 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q7 _ 1 q5 11 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 3)) 1) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                    (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) q49 0
                                                                                                    (@Tropic.checked q7 q19 _ 11 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :);
                                                                                                    have q57 := (Tropic.Step.cmp_link _ q24 _ _ q56 (Tropic.Step.cmp_z q7 q3 q5 q9 q1) :); have q59 := (Tropic.Mag.strong _ _ q3 _ _ _
                                                                                                    (Tropic.spot_intro q7 q19 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q9 11 rfl rfl) q58 q57 :);
                                                                                                    have q60 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q7 q19 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q16 11 rfl rfl) q56
                                                                                                    (Tropic.Step.cmp_z q7 q3 q5 q9 q1) (Tropic.Mag.twoMark q7 q3) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q7 q19 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q5 11 rfl rfl) q1 q12 _
                                                                                                    (Tropic.Mag.plus _ _ _ _ q59 _ q60) q61 :); (Tropic.Mag.finish _ _ q62 :)
                                                                                                  exact Classical.byContradiction q63))

end Params
end OAI.NumberTheory.RankCircuits.Square
