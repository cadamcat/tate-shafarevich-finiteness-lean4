-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Load

/-! Support conditions for spectator matrices used in packing. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA

variable {S A B : Obj.{0}} {m : ℕˢ}

def Fits (P : zMat S) (f g : S ⟶ᵢ B) : Prop :=
  ∀ i j, P i j ≠ 0 → f j = g i

lemma Fits.const (P : zMat S) (b : B) : Fits P (iconst S b) (iconst S b) :=
  fun _ _ _ => by simp only [iconst_apply]

lemma Fits.map {P : zMat S} {f g : S ⟶ᵢ B} (h : Fits P f g) (u : B ⟶ᵢ A) :
    Fits P (icomp u f) (icomp u g) := fun i j hp => by rw [icomp_apply,icomp_apply,h i j hp]

lemma Fits.inf {P : zMat A} {f g : A ⟶ᵢ B} (h : Fits P f g) (x : HP S A) :
    Fits (hpInf x P) (icomp f (hpGet x)) (icomp g (hpGet x)) := by
  (suffices q0 : ∀ {x9 : Type}, ∀ {x10 : Matrix x9 x9 ℤ}, ∀ {x11 : Type}, ∀ {x12 : x9 → x11}, ∀ {x13 : x9 → x11}, (∀ (i : x9), ∀ (j : x9), (@Not (@Eq ℤ (x10 i j) (@OfNat.ofNat ℤ
     (nat_lit 0) Zero.toOfNat0))) → x12 j = x13 i) → ∀ {x15 : Type}, ∀ (x16 : Port x15 x9), ∀ (i : x15), ∀ (j : x15), (@Not (@Eq ℤ (Port.infM x16 x10 i j) (@OfNat.ofNat ℤ
     (nat_lit 0) Zero.toOfNat0))) → (x12 ∘ x16.get) j = (x13 ∘ x16.get) i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q87 := icomp f (hpGet x)
      let q99 := icomp g (hpGet x)
      have q128 := fun (q1 : ShelfModel.Stage) => have q126 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q5 :);
        have q125 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) ℤ) (q9 : Rep q7.stage P q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _
        (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q123 := (fun (q10 : ShelfModel.Sample → Type) (q11 : Rep q7.stage B q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ B _ q10 q12 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q122 := (fun (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run i)) → q10
        (q15.run i)) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
        (Rep.reidx q3 q7) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q10 (q15.run i)) q18 (Rep.reidx q11 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q19 :); have q121 := (fun (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run (q21.run i))) → q10 (q15.run (q21.run i))) (q23 : Rep q21.stage g q22) => have q53 := (fun (q24 : Obj.El A)
        (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run (q21.run (q25.run i))))) (q27 : Rep q25.stage q24 q26) => have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q21) q25 :);
        have q41 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q15) q21) q25 :); have q51 := (fun (q29 : Obj.El A) (q30 : Reidx q25.stage) (q31 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run (q21.run (q25.run (q30.run i))))))
        (q32 : Rep q30.stage q29 q31) => have q33 := (Rep.reidx (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P q8 q9 q15) q21) q25) q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q15.run (q21.run (q25.run (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ A _ q28 q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q15.run (q21.run (q25.run (q30.run i)))))) q34 (Rep.reidx q28 q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) (HMatrix A A ℤ) _ P _ (fun i => q8
        (q15.run (q21.run (q25.run (q30.run i))))) q35 q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q24 _ (fun i => q26 (q30.run i)) q36 (@Rep.reidx _ A _ q24 q26 q27 q30) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q29 _ q31 q37 q32 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMatrix.entry._proof_1 A A ℤ P q24 q29) _ q38 :); have q40 := (Transfer.tr_eq _ _
        (HMatrix.entry P q24 q29) _ _ _ q39 (@Transfer.tr_std q30.stage ℤ 0) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q10 (q15.run (q21.run (q25.run (q30.run i))))) q34
        (Rep.reidx q41 q30) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A B) _ f _ (fun i => q16 (q21.run (q25.run (q30.run i)))) q42 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q16 q17 q21) q25) q30) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q29 _ q31 q43 q32 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A B f q29) _ q44 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A B) _ g _ (fun i => q22 (q25.run (q30.run i))) q42 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q22 q23 q25) q30) :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) A _ q24 _ (fun i => q26 (q30.run i)) q46 (Rep.reidx q27 q30) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A B g q24) _ q47 :); have q49 := (Transfer.tr_eq _ _ (ieval f q29)
        (ieval g q24) _ _ q45 q48 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q40) q49 :) :); (Transfer.tr_all _ _ (fun j => HMatrix.entry P q24 j ≠ 0 → ieval f j = ieval g q24) (fun i j => ¬q8 (q15.run (q21.run (q25.run i)))
        (q26 i) j = 0 → q16 (q21.run (q25.run i)) j = q22 (q25.run i) (q26 i)) q28 q51 :) :); have q54 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El A), HMatrix.entry P i j ≠ 0 → ieval f j = ieval g i) (fun i i_1 => ∀ (j : q2 (q7.run
        (q15.run (q21.run i)))), ¬q8 (q15.run (q21.run i)) i_1 j = 0 → q16 (q21.run i) j = q22 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q21) q53 :); have q120 := (fun (q55 : Reidx q21.stage) (q56 : ∀ (i : ShelfModel.Sample)
        (i_1 j : q2 (q7.run (q15.run (q21.run (q55.run i))))), ¬q8 (q15.run (q21.run (q55.run i))) i_1 j = 0 → q16 (q21.run (q55.run i)) j = q22 (q55.run i) i_1) => have q60 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q15) q21) q55 :); have q118 := (fun (q57 : ShelfModel.Sample → Type) (q58 : Rep q55.stage S q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q57
        (@Transfer.Prog.models_empty q55.stage) q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q15.run (q21.run (q55.run i))))) q59 q60 :);
        have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q61 :); have q117 := (fun (q63 : Reidx q55.stage) (q64 : (i : ShelfModel.Sample) → Port (q57 (q63.run i)) (q2 (q7.run (q15.run (q21.run (q55.run
        (q63.run i))))))) (q65 : Rep q63.stage x q64) => have q79 := (Rep.reidx (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P q8 q9 q15) q21) q55) q63 :); have q111 := (fun (q66 : Obj.El S) (q67 : Reidx q63.stage)
        (q68 : (i : ShelfModel.Sample) → q57 (q63.run (q67.run i))) (q69 : Rep q67.stage q66 q68) => have q90 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q16 q17 q21) q55) q63) q67 :); have q109 := (fun
        (q70 : Obj.El S) (q71 : Reidx q67.stage) (q72 : (i : ShelfModel.Sample) → q57 (q63.run (q67.run (q71.run i)))) (q73 : Rep q71.stage q70 q72) => have q74 := (@HMatrix.entry._proof_1 S S ℤ (hpInf x P) q66 q70 :);
        have q75 := (Rep.reidx (Rep.reidx (Rep.reidx q58 q63) q67) q71 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q57 (q63.run (q67.run (q71.run i))))
        (@Transfer.Prog.models_empty q71.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q15.run (q21.run (q55.run (q63.run (q67.run (q71.run i)))))))) q76
        (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ q60 q63) q67) q71) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q64 (q67.run (q71.run i))) q77
        (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q64 q65 q67) q71) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (zMat A) _ P _ (fun i => q8 (q15.run (q21.run (q55.run (q63.run (q67.run (q71.run i))))))) q78
        (Rep.reidx (Rep.reidx q79 q67) q71) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpInf._proof_1 S A x P) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q57
        (q63.run (q67.run (q71.run i)))) q76 q75 :); have q83 := (@Transfer.Prog.models_push q71.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) (hpInf x P) (fun i => ⟨⟨PUnit.unit, q57 (q63.run (q67.run (q71.run i)))⟩, q57 (q63.run
        (q67.run (q71.run i)))⟩) (fun i => Port.infM (q64 (q67.run (q71.run i))) (q8 (q15.run (q21.run (q55.run (q63.run (q67.run (q71.run i)))))))) q82 q81 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q66 _ (fun i =>
        q68 (q71.run i)) q83 (Rep.reidx q69 q71) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q70 _ q72 q84 q73 :); have q86 := (Transfer.tr_eq _ _ (HMatrix.entry (hpInf x P) q66 q70) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q85) (@Transfer.tr_std q71.stage ℤ 0) :); have q88 := (Rep.reidx (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (Rep.reidx (Rep.reidx q11 q15) q21) q55) q63) q67) q71 :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q10 (q15.run (q21.run (q55.run (q63.run (q67.run (q71.run i))))))) q76 q88 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ B _ (fun i => q10 (q15.run (q21.run (q55.run (q63.run (q67.run (q71.run i))))))) q77 q88 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A B) _ f _ (fun i => q16 (q21.run
        (q55.run (q63.run (q67.run (q71.run i)))))) q91 (Rep.reidx q90 q71) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 S A x) _ q78 :); have q94 := (@Transfer.Prog.models_push q71.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr S A) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A B)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) A) B) f) (hpGet x) (fun i => ⟨⟨⟨⟨PUnit.unit, q57 (q63.run (q67.run (q71.run i)))⟩, q2 (q7.run (q15.run (q21.run (q55.run (q63.run (q67.run (q71.run i)))))))⟩, q10 (q15.run (q21.run
        (q55.run (q63.run (q67.run (q71.run i))))))⟩, q16 (q21.run (q55.run (q63.run (q67.run (q71.run i)))))⟩) (fun i => (q64 (q67.run (q71.run i))).get) q92 q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 S A B f
        (hpGet x)) _ q94 :); have q96 := (@Transfer.Prog.models_push q71.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) B) q87 (fun i => ⟨⟨PUnit.unit, q57 (q63.run (q67.run (q71.run i)))⟩, q10 (q15.run (q21.run (q55.run (q63.run (q67.run (q71.run i))))))⟩)
        (fun i => q16 (q21.run (q55.run (q63.run (q67.run (q71.run i))))) ∘ (q64 (q67.run (q71.run i))).get) q89 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q70 _ q72 q96 q73 :);
        have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S B q87 q70) _ q97 :); have q100 := (Rep.reidx (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q22 q23 q55) q63) q67) q71 :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A B) _ g _ (fun i => q22 (q55.run (q63.run (q67.run (q71.run i))))) q91 q100 :); have q102 := (@Transfer.Prog.models_push q71.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr S A) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A B)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) A) B) g) (hpGet x) (fun i => ⟨⟨⟨⟨PUnit.unit, q57 (q63.run (q67.run (q71.run i)))⟩, q2 (q7.run (q15.run (q21.run (q55.run (q63.run (q67.run (q71.run i)))))))⟩, q10 (q15.run (q21.run
        (q55.run (q63.run (q67.run (q71.run i))))))⟩, q22 (q55.run (q63.run (q67.run (q71.run i))))⟩) (fun i => (q64 (q67.run (q71.run i))).get) q101 q93 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 S A B g
        (hpGet x)) _ q102 :); have q104 := (@Transfer.Prog.models_push q71.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) B) q99 (fun i => ⟨⟨PUnit.unit, q57 (q63.run (q67.run (q71.run i)))⟩, q10 (q15.run (q21.run (q55.run (q63.run (q67.run (q71.run i))))))⟩)
        (fun i => q22 (q55.run (q63.run (q67.run (q71.run i)))) ∘ (q64 (q67.run (q71.run i))).get) q89 q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q66 _ (fun i => q68 (q71.run i)) q104 (Rep.reidx q69 q71) :);
        have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S B q99 q66) _ q105 :); have q107 := (Transfer.tr_eq _ _ (ieval q87 q70) (ieval q99 q66) _ _ q98 q106 :); (Transfer.tr_arrow _ _ _ _
        (Transfer.tr_not _ _ q86) q107 :) :); (Transfer.tr_all _ _ (fun j => HMatrix.entry (hpInf x P) q66 j ≠ 0 → ieval q87 j = ieval q99 q66) (fun i j => ¬Port.infM (q64 (q67.run i)) (q8 (q15.run (q21.run (q55.run (q63.run
        (q67.run i)))))) (q68 i) j = 0 → (q16 (q21.run (q55.run (q63.run (q67.run i)))) ∘ (q64 (q67.run i)).get) j = (q22 (q55.run (q63.run (q67.run i))) ∘ (q64 (q67.run i)).get) (q68 i)) (Rep.reidx (Rep.reidx q58 q63) q67) q109 :) :);
        have q112 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S), HMatrix.entry (hpInf x P) i j ≠ 0 → ieval q87 j = ieval q99 i) (fun i i_1 => ∀ (j : q57 (q63.run i)), ¬Port.infM (q64 i) (q8 (q15.run (q21.run (q55.run
        (q63.run i))))) i_1 j = 0 → (q16 (q21.run (q55.run (q63.run i))) ∘ (q64 i).get) j = (q22 (q55.run (q63.run i)) ∘ (q64 i).get) i_1) (Rep.reidx q58 q63) q111 :); have q115 := (fun (q113 : ShelfModel.Sample) => @q0 _ _ _ _ _ (q56
        (q63.run q113)) (q57 (q63.run q113)) (q64 q113) :); have q116 := (Transfer.finish (Fits (hpInf x P) q87 q99) _ q112 q115 :); (Transfer.doneBase q63.stage _ q116 :) :); (Transfer.discharge _ _ (HP S A) _ _ q62 q117 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage (Type 1) Type) q118 :) :); (Transfer.dischargeProof _ _ _ h _ q54 q120 :) :); (Transfer.discharge _ _ (Arr A B) _ _ q20 q121 :) :); (Transfer.discharge _ _
        (Arr A B) _ _ q14 q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) Type) q123 :) :); (Transfer.discharge _ _ (zMat A) _ _ q6 q125 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q126 :)
      exact Transfer.doneClose _ _ q128); clear S A B inf P f g h x; intro A P B f g h S x)
  intro i j hp
  unfold Port.infM at hp
  rw [x.vary_of_fiber _ (x.fiber_of_vary_ne _ hp)] at hp
  exact h _ _ hp


lemma hpFree.const (x : HP S A) (b : B) : hpFree x (iconst S b) := by
  (suffices q0 : ∀ {S A B : Type} (x : Port S A) (b : B), Port.Free x fun x => b from (by
      set_option backward.isDefEq.respectTransparency false in
      have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q35 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q8 q5 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q33 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 B q6) => have q32 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Port (q2
        (q11.run i)) (q4 (q11.run i))) (q13 : Rep q11.stage x q12) => have q30 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → q6 (q11.run (q14.run i))) (q16 : Rep q14.stage b q15) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q11) q14) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q11.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q5 q11) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ B _ (fun i => q6 (q11.run (q14.run i))) q18 (Rep.reidx (Rep.reidx q7 q11) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q12 (q14.run i)) q19
        (@Rep.reidx _ _ _ x q12 q13 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q6 (q11.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q7 q11) q14) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) B _ b _ q15 q21 q16 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 B S b) _ q22 :); have q24 := (@Transfer.Prog.models_push q14.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S B) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) A) B) x) (iconst S b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q14.run i))⟩, q4 (q11.run (q14.run i))⟩, q6 (q11.run (q14.run i))⟩, q12 (q14.run i)⟩) (fun i x => q15 i) q20 q23 :);
        have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q24 :); have q28 := (fun (q26 : ShelfModel.Sample) => @q0 (q2 (q11.run (q14.run q26))) (q4 (q11.run (q14.run q26))) (q6 (q11.run (q14.run q26))) (q12
        (q14.run q26)) (q15 q26) :); have q29 := (Transfer.finish (hpFree x (iconst S b)) _ q25 q28 :); (Transfer.doneBase q14.stage _ q29 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q7 q11) q30 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q10 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q35 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :)
      exact Transfer.doneClose _ _ q39); clear S A B const x b; intro S A B x b); exact Port.free_const b

lemma hpFree.map {C : Obj.{0}} {x : HP S A} {f : S ⟶ᵢ B} (h : hpFree x f) (k : B ⟶ᵢ C) :
    hpFree x (icomp k f) := by (suffices q0 : ∀ {S A B : Type} {x : Port S A} {f : S → B}, Port.Free x f → ∀ {C : Type} (k : B → C), Port.Free x (k ∘ f) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q62 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                     (GermKit.U.standard Type) _ A _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q60 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 B q6) =>
                                     have q59 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Port (q2 (q11.run i)) (q4 (q11.run i))) (q13 : Rep q11.stage x q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                     (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                     (GermKit.U.standard Type) _ B _ (fun i => q6 (q11.run i)) q14 (Rep.reidx q7 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q58 := (fun (q17 : Reidx q11.stage)
                                     (q18 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run i)) → q6 (q11.run (q17.run i))) (q19 : Rep q17.stage f q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                     (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q11) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                     (GermKit.U.standard Type) _ A _ (fun i => q4 (q11.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q5 q11) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _
                                     (fun i => q6 (q11.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q7 q11) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q12 (q17.run i)) q22
                                     (@Rep.reidx _ _ _ x q12 q13 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S B) _ f _ q18 q23 q19 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                     Port.Free ρ.1.2 ρ.2) _ _ q24 :); have q57 := (fun (q26 : Reidx q17.stage) (q27 : ∀ (i : ShelfModel.Sample), Port.Free (q12 (q17.run (q26.run i))) (q18 (q26.run i))) =>
                                     have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q6 (q11.run (q17.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx
                                     (Rep.reidx q7 q11) q17) q26) :); have q55 := (fun (q28 : ShelfModel.Sample → Type) (q29 : Rep q26.stage C q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                     (GermKit.U.standard Type) _ C _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q54 := (fun (q33 : Reidx q26.stage) (q34 : (i : ShelfModel.Sample) → q6
                                     (q11.run (q17.run (q26.run (q33.run i)))) → q28 (q33.run i)) (q35 : Rep q33.stage k q34) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q17) q26) q33 :); have q37 := (Rep.reidx
                                     (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q26) q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run (q26.run (q33.run i)))))
                                     (@Transfer.Prog.models_empty q33.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q11.run (q17.run (q26.run
                                     (q33.run i))))) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ C _ (fun i => q28 (q33.run i)) q39 (Rep.reidx q29 q33) :);
                                     have q41 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q12 (q17.run (q26.run (q33.run i)))) q40 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
                                     (@Rep.reidx _ _ _ x q12 q13 q17) q26) q33) :); have q42 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q17) q26) q33 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                     (GermKit.U.standard Type) _ B _ (fun i => q6 (q11.run (q17.run (q26.run (q33.run i))))) q38 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ C _ (fun i => q28
                                     (q33.run i)) q43 (Rep.reidx q29 q33) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr B C) _ k _ q34 q44 q35 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                                     ρ.1.1.1.2 → ρ.1.1.2) (Arr S B) _ f _ (fun i => q18 (q26.run (q33.run i))) q45 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q18 q19 q26) q33) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@icomp._proof_1 S B C k f) _ q46 :); have q48 := (@Transfer.Prog.models_push q33.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.2)
                                     (Arr S C) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
                                     (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                     (GermKit.U.standard Type) Transfer.Prog.empty S) A) C) x) (icomp k f) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run (q26.run (q33.run i))))⟩, q4 (q11.run (q17.run (q26.run (q33.run i))))⟩, q28
                                     (q33.run i)⟩, q12 (q17.run (q26.run (q33.run i)))⟩) (fun i => q34 i ∘ q18 (q26.run (q33.run i))) q41 q47 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q48 :);
                                     have q52 := (fun (q50 : ShelfModel.Sample) => @q0 _ _ _ _ _ (q27 (q33.run q50)) (q28 (q33.run q50)) (q34 q50) :); (Transfer.doneBase q33.stage _ (Transfer.finish (hpFree x (icomp k f)) _ q49 q52) :) :);
                                     (Transfer.discharge _ _ (Arr B C) _ _ q32 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage (Type 1) Type) q55 :) :); (Transfer.dischargeProof _ _ _ h _ q25 q57 :) :);
                                     (Transfer.discharge _ _ (Arr S B) _ _ q16 q58 :) :); (Transfer.discharge _ _ (HP S A) _ _ q10 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q64 :)
                                   exact Transfer.doneClose _ _ q66); clear S A B map C x f h k; intro S A B x f h C k); exact h.map k

lemma hpOrth.get {x : HP S A} {y : HP S B} (h : hpOrth x y) :
    hpFree x (hpGet y) := by (suffices q0 : ∀ {S A B : Type} {x : Port S A} {y : Port S B}, Port.Orth x y → Port.Free x y.get from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q42 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                   (GermKit.U.standard Type) _ A _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q40 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 B q6) =>
                                   have q39 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Port (q2 (q11.run i)) (q4 (q11.run i))) (q13 : Rep q11.stage x q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                   (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                   (GermKit.U.standard Type) _ B _ (fun i => q6 (q11.run i)) q14 (Rep.reidx q7 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q15 :); have q38 := (fun (q17 : Reidx q11.stage)
                                   (q18 : (i : ShelfModel.Sample) → Port (q2 (q11.run (q17.run i))) (q6 (q11.run (q17.run i)))) (q19 : Rep q17.stage y q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                   (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q11) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                   (GermKit.U.standard Type) _ A _ (fun i => q4 (q11.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q5 q11) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _
                                   (fun i => q6 (q11.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q7 q11) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q12 (q17.run i)) q22
                                   (@Rep.reidx _ _ _ x q12 q13 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S B) _ y _ q18 q23 q19 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                   Port.Orth ρ.1.2 ρ.2) _ _ q24 :); have q37 := (fun (q26 : Reidx q17.stage) (q27 : ∀ (i : ShelfModel.Sample), Port.Orth (q12 (q17.run (q26.run i))) (q18 (q26.run i))) =>
                                   have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx
                                   (Rep.reidx q3 q11) q17) q26) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q11.run (q17.run (q26.run i)))) q28 (Rep.reidx (Rep.reidx
                                   (Rep.reidx q5 q11) q17) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q6 (q11.run (q17.run (q26.run i)))) q29 (Rep.reidx (Rep.reidx
                                   (Rep.reidx q7 q11) q17) q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q12 (q17.run (q26.run i))) q30 (@Rep.reidx _ _ _ x _
                                   (@Rep.reidx _ _ _ x q12 q13 q17) q26) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 S B y) _ (@Transfer.Prog.models_push _ _ _ _ _ y _ _ (@Transfer.Prog.models_push _ _ _ _ _ B _ _ q28
                                   (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q17) q26)) (@Rep.reidx _ _ _ y q18 q19 q26)) :); have q33 := (@Transfer.Prog.models_push q26.stage
                                   ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S B) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
                                   Port ρ.1.1.2 ρ.1.2) (HP S A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                   (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) B) x) (hpGet y) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run (q26.run i)))⟩, q4
                                   (q11.run (q17.run (q26.run i)))⟩, q6 (q11.run (q17.run (q26.run i)))⟩, q12 (q17.run (q26.run i))⟩) (fun i => (q18 (q26.run i)).get) q31 q32 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                   Port.Free ρ.1.2 ρ.2) _ _ q33 :); have q36 := (Transfer.finish (hpFree x (hpGet y)) _ q34 (fun (q35 : ShelfModel.Sample) => q0 (q27 q35)) :); (Transfer.doneBase q26.stage _ q36 :) :);
                                   (Transfer.dischargeProof _ _ _ h _ q25 q37 :) :); (Transfer.discharge _ _ (HP S B) _ _ q16 q38 :) :); (Transfer.discharge _ _ (HP S A) _ _ q10 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q1 (Type 1) Type) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q42 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q44 :)
                                 exact Transfer.doneClose _ _ q46); clear S A B get x y h; intro S A B x y h); exact h.free

lemma hpOrth.node {x : HP S A} {y : HP S (HFin m)} (h : hpOrth x y) :
    hpFree x (hpNode y) := by (suffices q0 : ∀ {S A : Type} {m : ℕ} {x : Port S A} {y : Port S (Fin m)}, Port.Orth x y → Port.Free (B := ℤ) x fun (s : S) => Nat.cast (y.get s).val from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q47 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                    (GermKit.U.standard Type) _ A _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q45 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 m q6) =>
                                    have q44 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Port (q2 (q11.run i)) (q4 (q11.run i))) (q13 : Rep q11.stage x q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                    (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q6
                                    (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q7 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q6 (q11.run i))) q14 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q17 :); have q42 := (fun
                                    (q19 : Reidx q11.stage) (q20 : (i : ShelfModel.Sample) → Port (q2 (q11.run (q19.run i))) (Fin (q6 (q11.run (q19.run i))))) (q21 : Rep q19.stage y q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q11) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q11.run (q19.run i))) q22 (Rep.reidx (Rep.reidx q5 q11) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q6
                                    (q11.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q7 q11) q19) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :);
                                    have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q6 (q11.run (q19.run i)))) q23 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q12 (q19.run i)) q26 (@Rep.reidx _ _ _ x q12 q13 q19) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S
                                    (HFin m)) _ y _ q20 q27 q21 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q28 :); have q41 := (fun (q30 : Reidx q19.stage) (q31 : ∀ (i : ShelfModel.Sample), Port.Orth
                                    (q12 (q19.run (q30.run i))) (q20 (q30.run i))) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q19.run (q30.run i))))
                                    (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q19) q30) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4
                                    (q11.run (q19.run (q30.run i)))) q32 (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q19) q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i =>
                                    ℤ) q33 (@Transfer.tr_std q30.stage Type ℤ) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q12 (q19.run (q30.run i))) q34 (@Rep.reidx _ _ _ x _
                                    (@Rep.reidx _ _ _ x q12 q13 q19) q30) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpNode._proof_1 S m y) _ (@Transfer.Prog.models_push _ _ _ _ _ y _ _
                                    (@Transfer.Prog.models_push _ _ _ _ _ m _ _ q32 (@Rep.reidx _ _ _ m _ (Rep.reidx (Rep.reidx q7 q11) q19) q30)) (@Rep.reidx _ _ _ y q20 q21 q30)) :); have q37 := (@Transfer.Prog.models_push q30.stage
                                    ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S (fixed ℤ)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
                                    (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (fixed ℤ)) x) (hpNode y) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q19.run
                                    (q30.run i)))⟩, q4 (q11.run (q19.run (q30.run i)))⟩, ℤ⟩, q12 (q19.run (q30.run i))⟩) (fun i s => Nat.cast ((q20 (q30.run i)).get s).val) q35 q36 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                    Port.Free ρ.1.2 ρ.2) _ _ q37 :); have q40 := (Transfer.finish (hpFree x (hpNode y)) _ q38 (fun (q39 : ShelfModel.Sample) => q0 (q31 q39)) :); (Transfer.doneBase q30.stage _ q40 :) :);
                                    (Transfer.dischargeProof _ _ _ h _ q29 q41 :) :); (Transfer.discharge _ _ (HP S (HFin m)) _ _ q18 q42 :) :); (Transfer.discharge _ _ (HP S A) _ _ q10 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std q1 Type ℕ) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q49 :)
                                  exact Transfer.doneClose _ _ q51); clear S A m node x y h; intro S A m x y h); exact h.free.map (fun i => (i : ℤ))

section
variable {x : HP S A} {P : zMat S} {f g : S ⟶ᵢ fixed ℤ}

lemma Fits.neg (h : Fits P f g) : Fits P (-f) (-g) :=
  fun i j hp => by rw [Arr.neg_apply,Arr.neg_apply,h i j hp]

lemma Fits.smul (a : ℤˢ) (h : Fits P f g) : Fits P (a • f) (a • g) :=
  fun i j hp => by rw [Arr.smul_apply,Arr.smul_apply,h i j hp]

lemma Fits.tick {f g : S ⟶ᵢ fixed ℝ} (h : Fits P f g) :
    Fits P (tickMany f) (tickMany g) :=
  fun i j hp => by rw [tickMany_apply,tickMany_apply,h i j hp]

lemma hpFree.neg (h : hpFree x f) : hpFree x (-f) := by
  (suffices q0 : ∀ {S A : Type} {x : Port S A} {f : S → ℤ}, Port.Free x f → Port.Free x (-f) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q39 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q7 :); have q38 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Port (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q12 (@Transfer.tr_std q9.stage Type ℤ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q36 := (fun (q15 : Reidx q9.stage)
        (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → ℤ) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run i)))
        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q15.run i))) q18 (Rep.reidx
        (Rep.reidx q5 q9) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q19 (@Transfer.tr_std q15.stage Type ℤ) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q10 (q15.run i)) q20 (@Rep.reidx _ _ _ x q10 q11 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S (fixed ℤ)) _ f _ q16 q21 q17 :);
        have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q22 :); have q35 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Port.Free (q10 (q15.run (q24.run i))) (q16 (q24.run i))) =>
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q24) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q15.run (q24.run i)))) q26 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q24) :); have q28 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q27 (@Transfer.tr_std q24.stage Type ℤ) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q10 (q15.run
        (q24.run i))) q28 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q10 q11 q15) q24) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegElArrFixed._proof_1 S ℤ Int.instNegInt f) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q26
        (@Rep.reidx _ _ _ f q16 q17 q24)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S (fixed ℤ)) _ (-f) _ (fun i => -q16 (q24.run i)) q29 q30 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Port.Free ρ.1.2 ρ.2) _ _ q31 :); have q34 := (Transfer.finish (hpFree x (-f)) _ q32 (fun (q33 : ShelfModel.Sample) => q0 (q25 q33)) :); (Transfer.doneBase q24.stage _ q34 :) :); (Transfer.dischargeProof _ _ _ h _ q23 q35 :) :);
        (Transfer.discharge _ _ (Arr S (fixed ℤ)) _ _ q14 q36 :) :); (Transfer.discharge _ _ (HP S A) _ _ q8 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q39 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
      exact Transfer.doneClose _ _ q43); clear S A x f neg h; intro S A x f h); exact h.map (-·)


lemma hpFree.zero (x : HP S A) : hpFree x (0 : S ⟶ᵢ fixed ℤ) := by
  (suffices q0 : ∀ {x4 : Type}, ∀ {x5 : Type}, ∀ (x6 : Port x4 x5), @Port.Free x4 x5 ℤ x6 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q16 := @instZeroElArrFixed._proof_1 S ℤ instMulZeroClassOfSemiring.toZero
      have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q24 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q7 :); have q23 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Port (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q13
        (@Transfer.tr_std q9.stage Type ℤ) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ q10 q14 q11 :); have q17 := (@Transfer.Prog.models_push q9.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S (fixed ℤ)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2)
        (HP S A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (fixed ℤ)) x) 0 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run i)⟩, q4 (q9.run i)⟩, ℤ⟩, q10 i⟩) (fun i => 0) q15
        (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q12) :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q17 :); have q21 := (fun (q19 : ShelfModel.Sample) => @q0 (q2 (q9.run q19)) (q4 (q9.run q19)) (q10 q19) :);
        have q22 := (Transfer.finish (@hpFree S A x (fixed ℤ) 0) _ q18 q21 :); (Transfer.doneBase q9.stage _ q22 :) :); (Transfer.discharge _ _ (HP S A) _ _ q8 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :)
      exact Transfer.doneClose _ _ q28); clear S A zero x; intro S A x); exact Port.free_const (0:ℤ)

lemma hpFree.smul (a : ℤˢ) (h : hpFree x f) : hpFree x (a • f) := by
  (suffices q0 : ∀ {x7 : Type}, ∀ {x8 : Type}, ∀ {x9 : Port x7 x8}, ∀ {x10 : x7 → ℤ}, (Port.Free x9 x10) → ∀ (x12 : ℤ), @Port.Free x7 x8 ℤ x9 (@HSMul.hSMul ℤ (x7 → ℤ) (x7 → ℤ) (@instHSMul ℤ (x7 → ℤ) Function.hasSMul) x12 x10) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q32 := @instSMulHyElArrFixed._proof_1 S ℤ ℤ instSMulOfMul a f
      have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q45 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q7 :); have q44 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Port (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q12 (@Transfer.tr_std q9.stage Type ℤ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q42 := (fun (q15 : Reidx q9.stage)
        (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → ℤ) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run i)))
        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q15.run i))) q18 (Rep.reidx
        (Rep.reidx q5 q9) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q19 (@Transfer.tr_std q15.stage Type ℤ) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q10 (q15.run i)) q20 (@Rep.reidx _ _ _ x q10 q11 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S (fixed ℤ)) _ f _ q16 q21 q17 :);
        have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q22 :); have q41 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Port.Free (q10 (q15.run (q24.run i))) (q16 (q24.run i))) =>
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q24) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q15.run (q24.run i)))) q28 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q24) :); have q30 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q29 (@Transfer.tr_std q24.stage Type ℤ) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q10 (q15.run
        (q24.run i))) q30 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q10 q11 q15) q24) :); have q39 := (fun (q26 : ShelfModel.Sample → ℤ) (q27 : Rep q24.stage a q26) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ q32 _
        (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ _ _ _ _ a _ q26 q28 q27) (@Rep.reidx _ _ _ f q16 q17 q24)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S (fixed ℤ)) _
        (a • f) _ (fun i => q26 i • q16 (q24.run i)) q31 q33 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q34 :); have q37 := (fun (q36 : ShelfModel.Sample) => q0 (q25 q36) (q26 q36) :);
        (Transfer.doneBase q24.stage _ (Transfer.finish (hpFree x (a • f)) _ q35 q37) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℤ) q39 :) :); (Transfer.dischargeProof _ _ _ h _ q23 q41 :) :);
        (Transfer.discharge _ _ (Arr S (fixed ℤ)) _ _ q14 q42 :) :); (Transfer.discharge _ _ (HP S A) _ _ q8 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q45 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :)
      exact Transfer.doneClose _ _ q49); clear S A x f smul a h; intro S A x f h a); exact h.map (a • ·)

lemma hpFree.add (hf : hpFree x f) (hg : hpFree x g) : hpFree x (f+g) := by
  (suffices q0 : ∀ {S A : Type} {x : Port S A} {f : S → ℤ}, Port.Free x f → ∀ {g : S → ℤ}, Port.Free x g → Port.Free x (f + g) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q19 := Arr S (fixed ℤ)
      have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q62 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
        have q61 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q13 (@Transfer.tr_std q10.stage Type ℤ) :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q60 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run i)) → ℤ) (q18 : Rep q16.stage f q17) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q10) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q5 (q10.run (q16.run i))) q20 (Rep.reidx (Rep.reidx q6 q10) q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q21 (@Transfer.tr_std q16.stage Type ℤ) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q11 (q16.run i)) q22 (@Rep.reidx _ _ _ x q11 q12 q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.2 → ρ.1.2) q19 _ f _ q17 q23 q18 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q24 :); have q59 := (fun (q26 : Reidx q16.stage) (q27 : ∀ (i : ShelfModel.Sample), Port.Free (q11 (q16.run
        (q26.run i))) (q17 (q26.run i))) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q16.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q10) q16) q26) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q28 (@Transfer.tr_std q26.stage Type ℤ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q29 :); have q58 := (fun (q31 : Reidx q26.stage) (q32 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run (q26.run (q31.run i)))) → ℤ) (q33 : Rep q31.stage g q32) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q10) q16) q26) q31 :); have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q26) q31 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q16.run (q26.run
        (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q16.run (q26.run (q31.run i))))) q36 q34 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q37 (@Transfer.tr_std q31.stage Type ℤ) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q11
        (q16.run (q26.run (q31.run i)))) q38 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q11 q12 q16) q26) q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) q19 _ g _ q32 q39 q33 :);
        have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q40 :); have q57 := (fun (q42 : Reidx q31.stage) (q43 : ∀ (i : ShelfModel.Sample), Port.Free (q11 (q16.run (q26.run (q31.run (q42.run i))))) (q32
        (q42.run i))) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q16.run (q26.run (q31.run (q42.run i)))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q4 _ S _ q35 q42) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q16.run (q26.run (q31.run (q42.run i)))))) q44 (Rep.reidx q34 q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (fixed ℤ) _ (fun i => ℤ) q45 (@Transfer.tr_std q42.stage Type ℤ) :); have q47 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q11 q12 q16) q26) q31) q42 :); have q48 := (Transfer.Prog.models_push _
        (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q11 (q16.run (q26.run (q31.run (q42.run i))))) q46 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℤ) q19 _ f _ (fun i => q17 (q26.run (q31.run
        (q42.run i)))) q44 (@Rep.reidx _ q19 _ f _ (@Rep.reidx _ q19 _ f _ (@Rep.reidx _ q19 _ f q17 q18 q26) q31) q42) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℤ) q19 _ g _ (fun i => q32 (q42.run i)) q49
        (@Rep.reidx _ q19 _ g q32 q33 q42) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddElArrFixed._proof_1 S ℤ Int.instAdd f g) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) q19 _ (f + g) _
        (fun i => q17 (q26.run (q31.run (q42.run i))) + q32 (q42.run i)) q48 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => q0 (q27 (q31.run
        (q42.run q54))) (q43 q54) :); (Transfer.doneBase q42.stage _ (Transfer.finish (hpFree x (f + g)) _ q53 q55) :) :); (Transfer.dischargeProof _ _ _ hg _ q41 q57 :) :); (Transfer.discharge _ _ q19 _ _ q30 q58 :) :);
        (Transfer.dischargeProof _ _ _ hf _ q25 q59 :) :); (Transfer.discharge _ _ q19 _ _ q15 q60 :) :); (Transfer.discharge _ _ (HP S A) _ _ q9 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q64 :)
      exact Transfer.doneClose _ _ q66); clear S A x f g add hf hg; intro S A x f hf g hg); exact hf.map₂ hg (·+·)

lemma hpFree.tick {f : S ⟶ᵢ fixed ℝ} (hf : hpFree x f) :
    hpFree x (tickMany f) := by
  (suffices q0 : ∀ {S A : Type} {x : Port S A} {f : S → ℝ}, Port.Free x f → ∀ (capture : ℝ), Port.Free x fun s => ⌊f s / capture⌋ from (by
      set_option backward.isDefEq.respectTransparency false in
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q44 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q7 :); have q43 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Port (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q12 (@Transfer.tr_std q9.stage Type ℝ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q41 := (fun (q15 : Reidx q9.stage)
        (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → ℝ) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run i)))
        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q15.run i))) q18 (Rep.reidx
        (Rep.reidx q5 q9) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q19 (@Transfer.tr_std q15.stage Type ℝ) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q10 (q15.run i)) q20 (@Rep.reidx _ _ _ x q10 q11 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S (fixed ℝ)) _ f _ q16 q21 q17 :);
        have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q22 :); have q40 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Port.Free (q10 (q15.run (q24.run i))) (q16 (q24.run i))) =>
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q24) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q15.run (q24.run i)))) q28 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q24) :); have q30 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q29 (@Transfer.tr_std q24.stage Type ℤ) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q10 (q15.run
        (q24.run i))) q30 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q10 q11 q15) q24) :); have q38 := (fun (q26 : ShelfModel.Sample → ℝ) (q27 : Rep q24.stage Pas.tick q26) => have q32 := (Transfer.Prog.rep_read _ _ _ _ _
        (@tickMany._proof_1 S f) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q26 (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q28 (@Rep.reidx _ _ _ f q16 q17 q24)) q27) :); have q33 := (@Transfer.Prog.models_push q24.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S (fixed ℤ)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2)
        (HP S A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (fixed ℤ)) x) (tickMany f) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run (q24.run i)))⟩, q4 (q9.run (q15.run (q24.run i)))⟩, ℤ⟩, q10
        (q15.run (q24.run i))⟩) (fun i s => ⌊q16 (q24.run i) s / q26 i⌋) q31 q32 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q33 :); have q36 := (fun (q35 : ShelfModel.Sample) => q0 (q25 q35)
        (q26 q35) :); have q37 := (Transfer.finish (hpFree x (tickMany f)) _ q34 q36 :); (Transfer.doneBase q24.stage _ q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℝ) q38 :) :);
        (Transfer.dischargeProof _ _ _ hf _ q23 q40 :) :); (Transfer.discharge _ _ (Arr S (fixed ℝ)) _ _ q14 q41 :) :); (Transfer.discharge _ _ (HP S A) _ _ q8 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :)
      exact Transfer.doneClose _ _ q48); clear S A x tick f hf; intro S A x f hf capture)
  intro s a; dsimp only; rw [hf]

end

lemma hpFree.fits {x : HP S A} {f : S ⟶ᵢ B} (hf : hpFree x f) (M : S ⟶ᵢ zMat A) :
    Fits (hpVary x M) f f := by
  (suffices q0 : ∀ {x8 : Type}, ∀ {x9 : Type}, ∀ {x10 : Type}, ∀ {x11 : Port x8 x9}, ∀ {x12 : x8 → x10}, (Port.Free x11 x12) → ∀ (x14 : x8 → Matrix x9 x9 ℤ), ∀ (i : x8), ∀ (j : x8), (@Not (@Eq ℤ (Port.vary x11 x14 i j) (@OfNat.ofNat ℤ
     (nat_lit 0) Zero.toOfNat0))) → x12 j = x12 i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q82 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q10 :);
        have q80 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 B q7) => have q79 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Port (q2 (q12.run i)) (q5 (q12.run i))) (q14 : Rep q12.stage x q13) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i =>
        q7 (q12.run i)) q15 (Rep.reidx q8 q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q78 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → q2 (q12.run (q18.run i)) → q7 (q12.run
        (q18.run i))) (q20 : Rep q18.stage f q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q12) q18) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q6 q12) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7 (q12.run
        (q18.run i))) q22 (Rep.reidx (Rep.reidx q8 q12) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q13 (q18.run i)) q23 (@Rep.reidx _ _ _ x q13 q14 q18) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S B) _ f _ q19 q24 q20 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q25 :); have q77 := (fun (q27 : Reidx q18.stage)
        (q28 : ∀ (i : ShelfModel.Sample), Port.Free (q13 (q18.run (q27.run i))) (q19 (q27.run i))) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run (q27.run i))))
        (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q27) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run (q27.run i))))
        (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run (q27.run i)))) q30 (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q12) q18) q27) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (zMat A) _ (fun i => Matrix (q5 (q12.run (q18.run
        (q27.run i)))) (q5 (q12.run (q18.run (q27.run i)))) ℤ) q29 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q75 := (fun (q35 : Reidx q27.stage) (q36 : (i : ShelfModel.Sample) → q2 (q12.run
        (q18.run (q27.run (q35.run i)))) → Matrix (q5 (q12.run (q18.run (q27.run (q35.run i))))) (q5 (q12.run (q18.run (q27.run (q35.run i))))) ℤ) (q37 : Rep q35.stage M q36) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q12) q18) q27) q35 :); have q70 := (fun (q39 : Obj.El S) (q40 : Reidx q35.stage) (q41 : (i : ShelfModel.Sample) → q2 (q12.run (q18.run (q27.run (q35.run (q40.run i)))))) (q42 : Rep q40.stage q39 q41) =>
        have q51 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q13 q14 q18) q27) q35) q40 :); have q68 := (fun (q43 : Obj.El S) (q44 : Reidx q40.stage) (q45 : (i : ShelfModel.Sample) → q2 (q12.run (q18.run
        (q27.run (q35.run (q40.run (q44.run i))))))) (q46 : Rep q44.stage q43 q45) => have q47 := (@HMatrix.entry._proof_1 S S ℤ (hpVary x M) q39 q43 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2
        (q12.run (q18.run (q27.run (q35.run (q40.run (q44.run i))))))) (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q38 q40) q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q12.run (q18.run (q27.run (q35.run (q40.run (q44.run i))))))) q48 (Rep.reidx (@Rep.reidx _ q4 _ S _ q38 q40) q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run
        (q27.run (q35.run (q40.run (q44.run i))))))) q48 (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q27) q35) q40) q44) :); have q52 := (Transfer.Prog.models_push _
        (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q13 (q18.run (q27.run (q35.run (q40.run (q44.run i)))))) q50 (Rep.reidx q51 q44) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ℤ) (Arr S
        (zMat A)) _ M _ (fun i => q36 (q40.run (q44.run i))) q52 (@Rep.reidx _ _ _ M _ (@Rep.reidx _ _ _ M q36 q37 q40) q44) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpVary._proof_1 S A x M) _ q53 :);
        have q55 := (@Transfer.Prog.models_push q44.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) (hpVary x M) (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run (q35.run (q40.run (q44.run i))))))⟩, q2 (q12.run (q18.run (q27.run (q35.run (q40.run
        (q44.run i))))))⟩) (fun i => Port.vary (q13 (q18.run (q27.run (q35.run (q40.run (q44.run i)))))) (q36 (q40.run (q44.run i)))) q49 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q39 _ (fun i => q41
        (q44.run i)) q55 (@Rep.reidx _ S _ q39 q41 q42 q44) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q43 _ q45 q56 q46 :); have q58 := (Transfer.tr_eq _ _ (HMatrix.entry (hpVary x M) q39 q43) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q57) (@Transfer.tr_std q44.stage ℤ 0) :); have q59 := (Rep.reidx (@Rep.reidx _ q4 _ B _ (@Rep.reidx _ q4 _ B _ (@Rep.reidx _ q4 _ B _ (Rep.reidx (Rep.reidx q8 q12) q18) q27) q35) q40) q44 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7 (q12.run (q18.run (q27.run (q35.run (q40.run (q44.run i))))))) q48 q59 :); have q61 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q19 q20 q27) q35) q40) q44 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S B) _ f _ (fun i => q19 (q27.run (q35.run (q40.run (q44.run i))))) q60 q61 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q43 _ q45 q62 q46 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S B f q43) _ q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 S B f q39) _ (@Transfer.Prog.models_push _ _ _ S _ q39 _ _ q62 (@Rep.reidx _ S _ q39 q41 q42 q44)) :); have q66 := (Transfer.tr_eq _ _ (ieval f q43) (ieval f q39) _ _ q64 q65 :); (Transfer.tr_arrow _ _ _ _
        (Transfer.tr_not _ _ q58) q66 :) :); (Transfer.tr_all _ _ (fun j => HMatrix.entry (hpVary x M) q39 j ≠ 0 → ieval f j = ieval f q39) (fun i j => ¬Port.vary (q13 (q18.run (q27.run (q35.run (q40.run i))))) (q36 (q40.run i))
        (q41 i) j = 0 → q19 (q27.run (q35.run (q40.run i))) j = q19 (q27.run (q35.run (q40.run i))) (q41 i)) (@Rep.reidx _ q4 _ S _ q38 q40) q68 :) :); have q71 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S), HMatrix.entry
        (hpVary x M) i j ≠ 0 → ieval f j = ieval f i) (fun i i_1 => ∀ (j : q2 (q12.run (q18.run (q27.run (q35.run i))))), ¬Port.vary (q13 (q18.run (q27.run (q35.run i)))) (q36 i) i_1 j = 0 → q19 (q27.run (q35.run i)) j = q19 (q27.run
        (q35.run i)) i_1) q38 q70 :); have q73 := (fun (q72 : ShelfModel.Sample) => q0 (q28 (q35.run q72)) (q36 q72) :); have q74 := (Transfer.finish (Fits (hpVary x M) f f) _ q71 q73 :); (Transfer.doneBase q35.stage _ q74 :) :);
        (Transfer.discharge _ _ (Arr S (zMat A)) _ _ q34 q75 :) :); (Transfer.dischargeProof _ _ _ hf _ q26 q77 :) :); (Transfer.discharge _ _ (Arr S B) _ _ q17 q78 :) :); (Transfer.discharge _ _ (HP S A) _ _ q11 q79 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q84 :)
      exact Transfer.doneClose _ _ q86); clear S A B fits x f hf M; intro S A B x f hf M)
  exact fun _ _ h => hf.fiber (x.fiber_of_vary_ne M h)

lemma hpFree.fits_inf {x : HP S A} {f : S ⟶ᵢ B} (hf : hpFree x f) (P : zMat A) :
    Fits (hpInf x P) f f := by
  (suffices q0 : ∀ {x8 : Type}, ∀ {x9 : Type}, ∀ {x10 : Type}, ∀ {x11 : Port x8 x9}, ∀ {x12 : x8 → x10}, (Port.Free x11 x12) → ∀ (x14 : Matrix x9 x9 ℤ), ∀ (i : x8), ∀ (j : x8), (@Not (@Eq ℤ (Port.infM x11 x14 i j) (@OfNat.ofNat ℤ
     (nat_lit 0) Zero.toOfNat0))) → x12 j = x12 i from (by
      set_option backward.isDefEq.respectTransparency false in
      have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q77 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q8 q5 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q75 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 B q6) => have q74 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Port (q2
        (q11.run i)) (q4 (q11.run i))) (q13 : Rep q11.stage x q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
        (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q6 (q11.run i)) q14 (Rep.reidx q7 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q15 :); have q73 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run i)) → q6 (q11.run (q17.run i))) (q19 : Rep q17.stage f q18) => have q20 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q11) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ A _ (fun i => q4 (q11.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q5 q11) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q6 (q11.run
        (q17.run i))) q21 (Rep.reidx (Rep.reidx q7 q11) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q12 (q17.run i)) q22 (@Rep.reidx _ _ _ x q12 q13 q17) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S B) _ f _ q18 q23 q19 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q24 :); have q72 := (fun (q26 : Reidx q17.stage)
        (q27 : ∀ (i : ShelfModel.Sample), Port.Free (q12 (q17.run (q26.run i))) (q18 (q26.run i))) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q11.run (q17.run (q26.run i))))
        (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q17) q26) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q11.run (q17.run
        (q26.run i)))) q28 (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q17) q26) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q29 :); have q71 := (fun (q31 : Reidx q26.stage)
        (q32 : (i : ShelfModel.Sample) → Matrix (q4 (q11.run (q17.run (q26.run (q31.run i))))) (q4 (q11.run (q17.run (q26.run (q31.run i))))) ℤ) (q33 : Rep q31.stage P q32) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q11) q17) q26) q31 :); have q66 := (fun (q35 : Obj.El S) (q36 : Reidx q31.stage) (q37 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run (q26.run (q31.run (q36.run i)))))) (q38 : Rep q36.stage q35 q37) =>
        have q47 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q12 q13 q17) q26) q31) q36 :); have q64 := (fun (q39 : Obj.El S) (q40 : Reidx q36.stage) (q41 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run
        (q26.run (q31.run (q36.run (q40.run i))))))) (q42 : Rep q40.stage q39 q41) => have q43 := (@HMatrix.entry._proof_1 S S ℤ (hpInf x P) q35 q39 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run (q26.run (q31.run (q36.run (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ q34 q36) q40) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run (q26.run (q31.run (q36.run (q40.run i))))))) q44 (Rep.reidx (@Rep.reidx _ _ _ S _ q34 q36) q40) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q11.run (q17.run (q26.run (q31.run (q36.run (q40.run i))))))) q44 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _
        (@Rep.reidx _ _ _ A _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q17) q26) q31) q36) q40) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q12 (q17.run (q26.run (q31.run (q36.run
        (q40.run i)))))) q46 (Rep.reidx q47 q40) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (zMat A) _ P _ (fun i => q32 (q36.run (q40.run i))) q48 (@Rep.reidx _ _ _ P _
        (@Rep.reidx _ _ _ P q32 q33 q36) q40) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpInf._proof_1 S A x P) _ q49 :); have q51 := (@Transfer.Prog.models_push q40.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Matrix ρ.1.2 ρ.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) (hpInf x P)
        (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q17.run (q26.run (q31.run (q36.run (q40.run i))))))⟩, q2 (q11.run (q17.run (q26.run (q31.run (q36.run (q40.run i))))))⟩) (fun i => Port.infM (q12 (q17.run (q26.run (q31.run (q36.run
        (q40.run i)))))) (q32 (q36.run (q40.run i)))) q45 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q35 _ (fun i => q37 (q40.run i)) q51 (@Rep.reidx _ S _ q35 q37 q38 q40) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q39 _ q41 q52 q42 :); have q54 := (Transfer.tr_eq _ _ (HMatrix.entry (hpInf x P) q35 q39) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q53)
        (@Transfer.tr_std q40.stage ℤ 0) :); have q55 := (Rep.reidx (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (Rep.reidx (Rep.reidx q7 q11) q17) q26) q31) q36) q40 :); have q56 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q6 (q11.run (q17.run (q26.run (q31.run (q36.run (q40.run i))))))) q44 q55 :); have q57 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q18 q19 q26) q31) q36) q40 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S B) _ f _ (fun i => q18 (q26.run (q31.run (q36.run (q40.run i))))) q56 q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q39 _ q41 q58 q42 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S B f q39) _ q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 S B f q35) _ (@Transfer.Prog.models_push _ _ _ S _ q35 _ _ q58 (@Rep.reidx _ S _ q35 q37 q38 q40)) :); have q62 := (Transfer.tr_eq _ _ (ieval f q39) (ieval f q35) _ _ q60 q61 :); (Transfer.tr_arrow _ _ _ _
        (Transfer.tr_not _ _ q54) q62 :) :); (Transfer.tr_all _ _ (fun j => HMatrix.entry (hpInf x P) q35 j ≠ 0 → ieval f j = ieval f q35) (fun i j => ¬Port.infM (q12 (q17.run (q26.run (q31.run (q36.run i))))) (q32 (q36.run i))
        (q37 i) j = 0 → q18 (q26.run (q31.run (q36.run i))) j = q18 (q26.run (q31.run (q36.run i))) (q37 i)) (@Rep.reidx _ _ _ S _ q34 q36) q64 :) :); have q67 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S), HMatrix.entry
        (hpInf x P) i j ≠ 0 → ieval f j = ieval f i) (fun i i_1 => ∀ (j : q2 (q11.run (q17.run (q26.run (q31.run i))))), ¬Port.infM (q12 (q17.run (q26.run (q31.run i)))) (q32 i) i_1 j = 0 → q18 (q26.run (q31.run i)) j = q18 (q26.run
        (q31.run i)) i_1) q34 q66 :); have q69 := (fun (q68 : ShelfModel.Sample) => q0 (q27 (q31.run q68)) (q32 q68) :); (Transfer.doneBase q31.stage _ (Transfer.finish (Fits (hpInf x P) f f) _ q67 q69) :) :); (Transfer.discharge _ _
        (zMat A) _ _ q30 q71 :) :); (Transfer.dischargeProof _ _ _ hf _ q25 q72 :) :); (Transfer.discharge _ _ (Arr S B) _ _ q16 q73 :) :); (Transfer.discharge _ _ (HP S A) _ _ q10 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q79 :)
      exact Transfer.doneClose _ _ q81); clear S A B fits_inf x f hf P; intro S A B x f hf P)
  exact fun _ _ h => hf.fiber (x.fiber_of_vary_ne _ h)

lemma hpFree.fits_shift {x : HP S (HFin m)} {f : S ⟶ᵢ B} (hf : hpFree x f)
    (z : S ⟶ᵢ fixed ℤ) : Fits (hpShift x z) f f := by
  (suffices q0 : ∀ {x8 : Type}, ∀ {x9 : ℕ}, ∀ {x10 : Type}, ∀ {x11 : Port x8 (Fin x9)}, ∀ {x12 : x8 → x10}, (Port.Free x11 x12) → ∀ (x14 : x8 → ℤ), ∀ (i : x8), ∀ (j : x8), (@Not (@Eq ℤ (Port.vary x11 (fun s => shiftM x9 (x14 s)) i j)
     (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0))) → x12 j = x12 i from (by
      set_option backward.isDefEq.respectTransparency false in
      have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q84 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q4 i)) q8 q10 :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q11 :); have q82 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 B q6) => have q80 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Port (q2
        (q13.run i)) (Fin (q4 (q13.run i)))) (q15 : Rep q13.stage x q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage)
        (Rep.reidx q3 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q6 (q13.run i)) q16 (Rep.reidx q7 q13) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q17 :); have q79 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → q2 (q13.run (q19.run i)) → q6 (q13.run (q19.run i))) (q21 : Rep q19.stage f q20) => have q22 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q13.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q13) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _
        (fun i => q4 (q13.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q5 q13) q19) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q4 (q13.run (q19.run i)))) q22 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q6 (q13.run
        (q19.run i))) q25 (Rep.reidx (Rep.reidx q7 q13) q19) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S (HFin m)) _ x _ (fun i => q14 (q19.run i)) q26 (@Rep.reidx _ _ _ x q14 q15 q19) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S B) _ f _ q20 q27 q21 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q28 :); have q78 := (fun (q30 : Reidx q19.stage)
        (q31 : ∀ (i : ShelfModel.Sample), Port.Free (q14 (q19.run (q30.run i))) (q20 (q30.run i))) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q13.run (q19.run (q30.run i))))
        (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q30) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q32
        (@Transfer.tr_std q30.stage Type ℤ) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q76 := (fun (q35 : Reidx q30.stage) (q36 : (i : ShelfModel.Sample) → q2 (q13.run (q19.run (q30.run
        (q35.run i)))) → ℤ) (q37 : Rep q35.stage z q36) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q30) q35 :); have q71 := (fun (q39 : Obj.El S) (q40 : Reidx q35.stage) (q41 : (i : ShelfModel.Sample) → q2
        (q13.run (q19.run (q30.run (q35.run (q40.run i)))))) (q42 : Rep q40.stage q39 q41) => have q52 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q14 q15 q19) q30) q35) q40 :); have q69 := (fun
        (q43 : Obj.El S) (q44 : Reidx q40.stage) (q45 : (i : ShelfModel.Sample) → q2 (q13.run (q19.run (q30.run (q35.run (q40.run (q44.run i))))))) (q46 : Rep q44.stage q43 q45) => have q47 := (@HMatrix.entry._proof_1 S S ℤ
        (hpShift x z) q39 q43 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q13.run (q19.run (q30.run (q35.run (q40.run (q44.run i))))))) (@Transfer.Prog.models_empty q44.stage)
        (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ q38 q40) q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q13.run (q19.run (q30.run (q35.run (q40.run (q44.run i))))))) q48
        (Rep.reidx (@Rep.reidx _ _ _ S _ q38 q40) q44) :); have q50 := (Rep.reidx (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _ (Rep.reidx (Rep.reidx q5 q13) q19) q30) q35) q40) q44 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q13.run (q19.run (q30.run (q35.run (q40.run (q44.run i))))))) q48 q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2))
        (HP S (HFin m)) _ x _ (fun i => q14 (q19.run (q30.run (q35.run (q40.run (q44.run i)))))) q51 (Rep.reidx q52 q44) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ) (Arr S (fixed ℤ)) _ z _ (fun i => q36 (q40.run
        (q44.run i))) q53 (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q36 q37 q40) q44) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpShift._proof_1 S m x z) _ q54 :); have q56 := (@Transfer.Prog.models_push q44.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) S) (hpShift x z) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q19.run (q30.run (q35.run (q40.run (q44.run i))))))⟩, q2 (q13.run (q19.run (q30.run (q35.run (q40.run (q44.run i))))))⟩)
        (fun i => Port.vary (q14 (q19.run (q30.run (q35.run (q40.run (q44.run i)))))) fun s => shiftM (q4 (q13.run (q19.run (q30.run (q35.run (q40.run (q44.run i))))))) (q36 (q40.run (q44.run i)) s)) q49 q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q39 _ (fun i => q41 (q44.run i)) q56 (@Rep.reidx _ S _ q39 q41 q42 q44) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q43 _ q45 q57 q46 :);
        have q59 := (Transfer.tr_eq _ _ (HMatrix.entry (hpShift x z) q39 q43) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q58) (@Transfer.tr_std q44.stage ℤ 0) :); have q60 := (Rep.reidx (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _
        (@Rep.reidx _ _ _ B _ (Rep.reidx (Rep.reidx q7 q13) q19) q30) q35) q40) q44 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q6 (q13.run (q19.run (q30.run (q35.run (q40.run
        (q44.run i))))))) q48 q60 :); have q62 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q20 q21 q30) q35) q40) q44 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S B) _ f _
        (fun i => q20 (q30.run (q35.run (q40.run (q44.run i))))) q61 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q43 _ q45 q63 q46 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 S B f q43) _ q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S B f q39) _ (@Transfer.Prog.models_push _ _ _ S _ q39 _ _ q63 (@Rep.reidx _ S _ q39 q41 q42 q44)) :);
        have q67 := (Transfer.tr_eq _ _ (ieval f q43) (ieval f q39) _ _ q65 q66 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q59) q67 :) :); (Transfer.tr_all _ _ (fun j => HMatrix.entry
        (hpShift x z) q39 j ≠ 0 → ieval f j = ieval f q39) (fun i j => ¬Port.vary (q14 (q19.run (q30.run (q35.run (q40.run i))))) (fun s => shiftM (q4 (q13.run (q19.run (q30.run (q35.run (q40.run i)))))) (q36 (q40.run i) s))
        (q41 i) j = 0 → q20 (q30.run (q35.run (q40.run i))) j = q20 (q30.run (q35.run (q40.run i))) (q41 i)) (@Rep.reidx _ _ _ S _ q38 q40) q69 :) :); have q72 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S), HMatrix.entry
        (hpShift x z) i j ≠ 0 → ieval f j = ieval f i) (fun i i_1 => ∀ (j : q2 (q13.run (q19.run (q30.run (q35.run i))))), ¬Port.vary (q14 (q19.run (q30.run (q35.run i)))) (fun s => shiftM (q4 (q13.run (q19.run (q30.run (q35.run i)))))
        (q36 i s)) i_1 j = 0 → q20 (q30.run (q35.run i)) j = q20 (q30.run (q35.run i)) i_1) q38 q71 :); have q74 := (fun (q73 : ShelfModel.Sample) => q0 (q31 (q35.run q73)) (q36 q73) :); have q75 := (Transfer.finish (Fits
        (hpShift x z) f f) _ q72 q74 :); (Transfer.doneBase q35.stage _ q75 :) :); (Transfer.discharge _ _ (Arr S (fixed ℤ)) _ _ q34 q76 :) :); (Transfer.dischargeProof _ _ _ hf _ q29 q78 :) :); (Transfer.discharge _ _
        (Arr S B) _ _ q18 q79 :) :); (Transfer.discharge _ _ (HP S (HFin m)) _ _ q12 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q86 :)
      exact Transfer.doneClose _ _ q88); clear S B m fits_shift x f hf z; intro S m B x f hf z)
  exact fun _ _ h => hf.fiber (x.fiber_of_vary_ne _ h)


lemma hpOrth.shift_inf [HIdx S] [ha : HFinite A]
    {x : HP S (HFin m)} {y : HP S A} (h : hpOrth x y)
    (P : zMat A) {z w : S ⟶ᵢ fixed ℤ} (hzw : Fits (hpInf y P) z w) :
    hpInf y P * hpShift x z = hpShift x w * hpInf y P := by
  (suffices q0 : ∀ {x13 : Type}, ∀ {x14 : ℕ}, ∀ {x15 : Type}, ∀ {x16 : Port x13 (Fin x14)}, ∀ {x17 : Port x13 x15}, (Port.Orth x16 x17) → ∀ [x19 : Finite x15], ∀ (x20 : Matrix x15 x15 ℤ), ∀ {x21 : x13 → ℤ}, ∀ {x22 : x13 → ℤ}, (∀ (i : x13), ∀ (j : x13), (@Not
     (@Eq ℤ (Port.infM x17 x20 i j) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0))) → x21 j = x22 i) → ∀ (capture : Fintype x13), @Eq (Matrix x13 x13 ℤ) (@HMul.hMul (Matrix x13 x13 ℤ) (Matrix x13 x13 ℤ) (Matrix x13 x13 ℤ)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x13 x13 x13 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (Port.infM x17 x20) (Port.vary x16 fun s => shiftM x14 (x21 s))) (@HMul.hMul (Matrix x13 x13 ℤ)
     (Matrix x13 x13 ℤ) (Matrix x13 x13 ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x13 x13 x13 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (Port.vary x16 fun s => shiftM x14 (x22 s)) (Port.infM x17 x20)) from
     (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q64 := hpInf y P
      let q75 := HMatrix S S ℤ
      have q102 := @HMatrix.mul._proof_1 S S S ℤ Int.instSemiring qi1 q64 (hpShift x z)
      have q123 := @HMatrix.mul._proof_1 S S S ℤ Int.instSemiring qi1 (hpShift x w) q64
      have q151 := fun (q1 : ShelfModel.Stage) => have q149 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q147 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 m q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q5 i)) q9 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q12 :);
        have q145 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 A q7) => have q143 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Port (q2 (q14.run i)) (Fin (q5 (q14.run i)))) (q16 : Rep q14.stage x q15) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i =>
        q7 (q14.run i)) q17 (Rep.reidx q8 q14) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q18 :); have q142 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Port (q2 (q14.run (q20.run i)))
        (q7 (q14.run (q20.run i)))) (q22 : Rep q20.stage y q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
        (Rep.reidx q3 q14) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q5 (q14.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q6 q14) q20) :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q5 (q14.run (q20.run i)))) q23 q25 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q14.run (q20.run i))) q26 (Rep.reidx (Rep.reidx q8 q14) q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S
        (HFin m)) _ x _ (fun i => q15 (q20.run i)) q27 (@Rep.reidx _ _ _ x q15 q16 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S A) _ y _ q21 q28 q22 :); have q30 := (Transfer.Prog.tr_readProp _
        (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q29 :); have q141 := (fun (q31 : Reidx q20.stage) (q32 : ∀ (i : ShelfModel.Sample), Port.Orth (q15 (q20.run (q31.run i))) (q21 (q31.run i))) => have q33 := (Transfer.tr_fact (IsHFinite A) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ A _ (Rep.reidx (Rep.reidx q8 q14) q20) q31))) :); have q140 := (fun
        (q34 : Reidx q31.stage) (q35 : ∀ (i : ShelfModel.Sample), Finite (q7 (q14.run (q20.run (q31.run (q34.run i)))))) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q14) q20) q31) q34 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q14.run (q20.run (q31.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q7 (q14.run (q20.run (q31.run (q34.run i))))) q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q38 :); have q139 := (fun (q40 : Reidx q34.stage)
        (q41 : (i : ShelfModel.Sample) → Matrix (q7 (q14.run (q20.run (q31.run (q34.run (q40.run i)))))) (q7 (q14.run (q20.run (q31.run (q34.run (q40.run i)))))) ℤ) (q42 : Rep q40.stage P q41) => have q43 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q20.run (q31.run (q34.run (q40.run i)))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx
        (Rep.reidx q3 q14) q20) q31) q34) q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q43 (@Transfer.tr_std q40.stage Type ℤ) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q44 :); have q117 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q15 q16 q20) q31) q34) q40 :); have q137 := (fun (q46 : Reidx q40.stage) (q47 : (i : ShelfModel.Sample) → q2 (q14.run
        (q20.run (q31.run (q34.run (q40.run (q46.run i)))))) → ℤ) (q48 : Rep q46.stage z q47) => have q49 := (Rep.reidx (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx
        (Rep.reidx q3 q14) q20) q31) q34) q40) q46 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run i)))))))
        (@Transfer.Prog.models_empty q46.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q50 (@Transfer.tr_std q46.stage Type ℤ) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q51 :); have q69 := (Rep.reidx (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q21 q22 q31) q34) q40) q46 :); have q114 := (Rep.reidx (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _
        (Rep.reidx (Rep.reidx q6 q14) q20) q31) q34) q40) q46 :); have q135 := (fun (q53 : Reidx q46.stage) (q54 : (i : ShelfModel.Sample) → q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run i))))))) → ℤ)
        (q55 : Rep q53.stage w q54) => have q93 := (fun (q56 : Obj.El S) (q57 : Reidx q53.stage) (q58 : (i : ShelfModel.Sample) → q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q57.run i)))))))))
        (q59 : Rep q57.stage q56 q58) => have q67 := (Rep.reidx (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q36 q40) q46) q53) q57 :); have q91 := (fun (q60 : Obj.El S) (q61 : Reidx q57.stage)
        (q62 : (i : ShelfModel.Sample) → q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q57.run (q61.run i)))))))))) (q63 : Rep q61.stage q60 q62) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q57.run (q61.run i)))))))))) (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _
        (@Rep.reidx _ q4 _ S _ q49 q53) q57) q61) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q57.run (q61.run i)))))))))) q65
        (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q49 q53) q57) q61) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run
        (q53.run (q57.run (q61.run i)))))))))) q65 (Rep.reidx q67 q61) :); have q70 := (Rep.reidx (Rep.reidx (Rep.reidx q69 q53) q57) q61 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ y _ (fun i => q21
        (q31.run (q34.run (q40.run (q46.run (q53.run (q57.run (q61.run i)))))))) q68 q70 :); have q72 := (Rep.reidx (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P q41 q42 q46) q53) q57) q61 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (zMat A) _ P _ (fun i => q41 (q46.run (q53.run (q57.run (q61.run i))))) q71 q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpInf._proof_1 S A y P) _ q73 :); have q76 := (@Transfer.Prog.models_push q61.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) q75 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) q64 (fun i => ⟨⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q57.run (q61.run i)))))))))⟩, q2 (q14.run (q20.run (q31.run
        (q34.run (q40.run (q46.run (q53.run (q57.run (q61.run i)))))))))⟩) (fun i => Port.infM (q21 (q31.run (q34.run (q40.run (q46.run (q53.run (q57.run (q61.run i)))))))) (q41 (q46.run (q53.run (q57.run (q61.run i)))))) q66 q74 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q56 _ (fun i => q58 (q61.run i)) q76 (@Rep.reidx _ S _ q56 q58 q59 q61) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q60 _ q62 q77 q63 :);
        have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMatrix.entry._proof_1 S S ℤ q64 q56 q60) _ q78 :); have q80 := (Transfer.tr_eq _ _ (HMatrix.entry q64 q56 q60) _ _ _ q79 (@Transfer.tr_std q61.stage ℤ 0) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q65 (@Transfer.tr_std q61.stage Type ℤ) :); have q82 := (Rep.reidx (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q47 q48 q53) q57) q61 :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed ℤ)) _ z _ (fun i => q47 (q53.run (q57.run (q61.run i)))) q81 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q60 _ q62 q83 q63 :);
        have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed ℤ) z q60) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed ℤ)) _ w _ (fun i => q54 (q57.run (q61.run i))) q81
        (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w q54 q55 q57) q61) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q56 _ (fun i => q58 (q61.run i)) q86 (Rep.reidx q59 q61) :);
        have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed ℤ) w q56) _ q87 :); have q89 := (Transfer.tr_eq _ _ (ieval z q60) (ieval w q56) _ _ q85 q88 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q80) q89 :) :);
        (Transfer.tr_all _ _ (fun j => HMatrix.entry q64 q56 j ≠ 0 → ieval z j = ieval w q56) (fun i j => ¬Port.infM (q21 (q31.run (q34.run (q40.run (q46.run (q53.run (q57.run i))))))) (q41 (q46.run (q53.run (q57.run i))))
        (q58 i) j = 0 → q47 (q53.run (q57.run i)) j = q54 (q57.run i) (q58 i)) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q49 q53) q57) q91 :) :); have q94 := (Transfer.tr_all _ _ (fun i =>
        ∀ (j : Obj.El S), HMatrix.entry q64 i j ≠ 0 → ieval z j = ieval w i) (fun i i_1 => ∀ (j : q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run i)))))))), ¬Port.infM (q21 (q31.run (q34.run (q40.run (q46.run
        (q53.run i)))))) (q41 (q46.run (q53.run i))) i_1 j = 0 → q47 (q53.run i) j = q54 i i_1) (@Rep.reidx _ q4 _ S _ q49 q53) q93 :); have q134 := (fun (q95 : Reidx q53.stage) (q96 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q14.run (q20.run
        (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run i))))))))), ¬Port.infM (q21 (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run i))))))) (q41 (q46.run (q53.run (q95.run i)))) i_1 j = 0 → q47 (q53.run (q95.run i)) j = q54
        (q95.run i) i_1) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run i))))))))) (@Transfer.Prog.models_empty q95.stage)
        (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q49 q53) q95) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q97 :); have q107 := (Rep.reidx (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _
        (@Rep.reidx _ q4 _ A _ q36 q40) q46) q53) q95 :); have q118 := (Rep.reidx (Rep.reidx (Rep.reidx q117 q46) q53) q95 :); have q133 := (fun (q99 : Reidx q95.stage) (q100 : (i : ShelfModel.Sample) → Fintype (q2 (q14.run (q20.run
        (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i))))))))))) (q101 : Rep q99.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run
        (q95.run (q99.run i))))))))))) idxFin q100) => have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i))))))))))
        (@Transfer.Prog.models_empty q99.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q49 q53) q95) q99) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q20.run
        (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))) q103 (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q49 q53) q95) q99) :); have q105 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))) q104 (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q49 q53) q95) q99) :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ q100 q105 q101 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q14.run (q20.run (q31.run (q34.run
        (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))) q103 (Rep.reidx q107 q99) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ y _ (fun i => q21 (q31.run (q34.run (q40.run (q46.run (q53.run
        (q95.run (q99.run i)))))))) q108 (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _ (Rep.reidx q69 q53) q95) q99) :); have q110 := (Rep.reidx (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P q41 q42 q46) q53) q95) q99 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (zMat A) _ P _ (fun i => q41 (q46.run (q53.run (q95.run (q99.run i))))) q109 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpInf._proof_1 S A y P) _ q111 :); have q113 := (@Transfer.Prog.models_push q99.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q75 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin) q64 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))⟩, q2 (q14.run
        (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))⟩, q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))⟩, q100 i⟩) (fun i => Port.infM (q21 (q31.run
        (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))) (q41 (q46.run (q53.run (q95.run (q99.run i)))))) q106 q112 :); have q115 := (Rep.reidx (Rep.reidx (Rep.reidx q114 q53) q95) q99 :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q5 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))) q103 q115 :); have q119 := (Transfer.Prog.models_push _
        (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m)) _ x _ (fun i => q15 (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i))))))))) q116 (Rep.reidx q118 q99) :); have q120 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → ℤ) (Arr S (fixed ℤ)) _ z _ (fun i => q47 (q53.run (q95.run (q99.run i)))) q119 (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q47 q48 q53) q95) q99) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpShift._proof_1 S m x z) _ q120 :); have q122 := (@Transfer.Prog.models_push q99.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q75 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q75 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin) q64) (hpShift x z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))⟩, q2
        (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))⟩, q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))⟩, q100 i⟩, Port.infM (q21 (q31.run (q34.run
        (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))) (q41 (q46.run (q53.run (q95.run (q99.run i)))))⟩) (fun i => Port.vary (q15 (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i))))))))) fun s => shiftM (q5
        (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))) (q47 (q53.run (q95.run (q99.run i))) s)) q113 q121 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpShift._proof_1 S m x w) _
        (@Transfer.Prog.models_push _ _ _ _ _ w _ _ q119 (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w q54 q55 q95) q99)) :); have q125 := (@Transfer.Prog.models_push q99.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q75 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin)
        (hpShift x w) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))⟩, q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run
        (q99.run i)))))))))⟩, q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))⟩, q100 i⟩) (fun i => Port.vary (q15 (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run
        (q99.run i))))))))) fun s => shiftM (q5 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))) (q54 (q95.run (q99.run i)) s)) q106 q124 :); have q126 := (@Transfer.Prog.models_push q99.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q75 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q75 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin)
        (hpShift x w)) q64 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))⟩, q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run
        (q99.run i)))))))))⟩, q2 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))⟩, q100 i⟩, Port.vary (q15 (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))
        fun s => shiftM (q5 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run i)))))))))) (q54 (q95.run (q99.run i)) s)⟩) (fun i => Port.infM (q21 (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run
        (q99.run i)))))))) (q41 (q46.run (q53.run (q95.run (q99.run i)))))) q125 q112 :); have q127 := (Transfer.tr_eq _ _ (q64 * hpShift x z) (hpShift x w * q64) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q122)
        (Transfer.Prog.rep_read _ _ _ _ _ q123 _ q126) :); have q131 : (∀ (q128 : ShelfModel.Sample), (Port.infM (q21 (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run q128)))))))) (q41 (q46.run (q53.run (q95.run
                                                             (q99.run q128))))) * Port.vary (q15 (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run q128))))))))) fun s => shiftM (q5 (q14.run (q20.run (q31.run (q34.run
                                                             (q40.run (q46.run (q53.run (q95.run (q99.run q128)))))))))) (q47 (q53.run (q95.run (q99.run q128))) s)) = (Port.vary (q15 (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run
                                                             (q95.run (q99.run q128))))))))) fun s => shiftM (q5 (q14.run (q20.run (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run q128)))))))))) (q54 (q95.run
                                                             (q99.run q128)) s)) * Port.infM (q21 (q31.run (q34.run (q40.run (q46.run (q53.run (q95.run (q99.run q128)))))))) (q41 (q46.run (q53.run (q95.run (q99.run q128)))))) := (fun
        (q128 : ShelfModel.Sample) => let q129 := (q40.run (q46.run (q53.run (q95.run (q99.run q128)))) :); (@q0 _ _ _ _ _ (q32 (q34.run q129)) (q35 q129) _ _ _ (q96 (q99.run q128)) (q100 q128) :) :); (Transfer.doneBase q99.stage _
        (Transfer.finish _ _ q127 q131) :) :); (Transfer.discharge _ _ (FintObj S) _ _ q98 q133 :) :); (Transfer.dischargeProof _ _ _ hzw _ q94 q134 :) :); (Transfer.discharge _ _ (Arr S (fixed ℤ)) _ _ q52 q135 :) :);
        (Transfer.discharge _ _ (Arr S (fixed ℤ)) _ _ q45 q137 :) :); (Transfer.discharge _ _ (zMat A) _ _ q39 q139 :) :); (Transfer.dischargeProof _ _ _ ha _ q33 q140 :) :); (Transfer.dischargeProof _ _ _ h _ q30 q141 :) :);
        (Transfer.discharge _ _ (HP S A) _ _ q19 q142 :) :); (Transfer.discharge _ _ (HP S (HFin m)) _ _ q13 q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q145 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q149 :)
      exact Transfer.doneClose _ _ q151); rename_i qc0; clear S A m shift_inf qc0 ha x y h P z w hzw; intro S m A x y h ha P z w hzw capture)
  let := Fintype.ofFinite A
  apply h.symm.intertwine
  intro s a ha
  exact congrArg (shiftM m) (hzw _ _ (by simpa [Port.infM,y.vary_put] using ha))

lemma hpOrth.shift_shift [HIdx S] {m' : ℕˢ}
    {x : HP S (HFin m)} {y : HP S (HFin m')} (h : hpOrth x y)
    {z w : S ⟶ᵢ fixed ℤ} (hz : hpFree y z) (hw : hpFree x w) :
    hpShift x z * hpShift y w = hpShift y w * hpShift x z := by
  (suffices q0 : ∀ {x12 : Type}, ∀ {x13 : ℕ}, ∀ {x14 : ℕ}, ∀ {x15 : Port x12 (Fin x13)}, ∀ {x16 : Port x12 (Fin x14)}, (Port.Orth x15 x16) → ∀ {x18 : x12 → ℤ}, (Port.Free x16 x18) → ∀ {x20 : x12 → ℤ}, (Port.Free x15 x20) → ∀ (capture : Fintype x12), @Eq
     (Matrix x12 x12 ℤ) (@HMul.hMul (Matrix x12 x12 ℤ) (Matrix x12 x12 ℤ) (Matrix x12 x12 ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (Port.vary x15
     fun s => shiftM x13 (x18 s)) (Port.vary x16 fun s => shiftM x14 (x20 s))) (@HMul.hMul (Matrix x12 x12 ℤ) (Matrix x12 x12 ℤ) (Matrix x12 x12 ℤ)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (Port.vary x16 fun s => shiftM x14 (x20 s)) (Port.vary x15 fun s => shiftM x13 (x18 s))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q41 := Arr S (fixed ℤ)
      have q77 := @HMatrix.mul._proof_1 S S S ℤ Int.instSemiring qi1 (hpShift x z) (hpShift y w)
      have q97 := @HMatrix.mul._proof_1 S S S ℤ Int.instSemiring qi1 (hpShift y w) (hpShift x z)
      have q121 := fun (q1 : ShelfModel.Stage) => have q119 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q117 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 m q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q5 i)) q9 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q12 :);
        have q115 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 m' q7) => have q113 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Port (q2 (q14.run i)) (Fin (q5 (q14.run i)))) (q16 : Rep q14.stage x q15) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m' _
        (fun i => q7 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q8 q14) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (HFin m') _ (fun i => Fin (q7 (q14.run i))) q17 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q20 :); have q111 := (fun (q22 : Reidx q14.stage) (q23 : (i : ShelfModel.Sample) → Port (q2 (q14.run
        (q22.run i))) (Fin (q7 (q14.run (q22.run i))))) (q24 : Rep q22.stage y q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
        (Rep.reidx q3 q14) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q5 (q14.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q6 q14) q22) :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q5 (q14.run (q22.run i)))) q25 q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m') _ (fun i => Fin (q7 (q14.run (q22.run i)))) q28 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m' _ _
        (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ _ _ m' _ (Rep.reidx q8 q14) q22))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S (HFin m)) _ x _ (fun i => q15 (q22.run i)) q29
        (@Rep.reidx _ _ _ x q15 q16 q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S (HFin m')) _ y _ q23 q30 q24 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q31 :);
        have q110 := (fun (q33 : Reidx q22.stage) (q34 : ∀ (i : ShelfModel.Sample), Port.Orth (q15 (q22.run (q33.run i))) (q23 (q33.run i))) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q22.run
        (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q22) q33) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q35
        (@Transfer.tr_std q33.stage Type ℤ) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q109 := (fun (q38 : Reidx q33.stage) (q39 : (i : ShelfModel.Sample) → q2 (q14.run (q22.run (q33.run
        (q38.run i)))) → ℤ) (q40 : Rep q38.stage z q39) => have q42 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q14) q22) q33) q38 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m' _ (fun i => q7 (q14.run
        (q22.run (q33.run (q38.run i))))) (@Transfer.Prog.models_empty q38.stage) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q43 :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q14) q22) q33) q38 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q22.run (q33.run (q38.run i))))) (@Transfer.Prog.models_empty q38.stage) q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m') _ (fun i => Fin (q7 (q14.run (q22.run (q33.run (q38.run i)))))) q46 q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i =>
        ℤ) q47 (@Transfer.tr_std q38.stage Type ℤ) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S (HFin m')) _ y _ (fun i => q23 (q33.run (q38.run i))) q48 (@Rep.reidx _ _ _ y _
        (@Rep.reidx _ _ _ y q23 q24 q33) q38) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) q41 _ z _ q39 q49 q40 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q50 :);
        have q108 := (fun (q52 : Reidx q38.stage) (q53 : ∀ (i : ShelfModel.Sample), Port.Free (q23 (q33.run (q38.run (q52.run i)))) (q39 (q52.run i))) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2
        (q14.run (q22.run (q33.run (q38.run (q52.run i)))))) (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ q4 _ S _ q45 q52) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q54
        (@Transfer.tr_std q52.stage Type ℤ) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q66 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x q15 q16 q22) q33) q38) q52 :); have q107 := (fun (q57 : Reidx q52.stage) (q58 : (i : ShelfModel.Sample) → q2 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run i)))))) → ℤ) (q59 : Rep q57.stage w q58) =>
        have q60 := (Rep.reidx (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _ (Rep.reidx (Rep.reidx q6 q14) q22) q33) q38) q52) q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q5
        (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run i))))))) (@Transfer.Prog.models_empty q57.stage) q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run i))))))) (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q45 q52) q57) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q5 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run i)))))))) q63 q62 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (fixed ℤ) _ (fun i => ℤ) q64 (@Transfer.tr_std q57.stage Type ℤ) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S (HFin m)) _ x _ (fun i => q15 (q22.run (q33.run (q38.run (q52.run (q57.run i)))))) q65
        (Rep.reidx q66 q57) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) q41 _ w _ q58 q67 q59 :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q68 :); have q92 := (Rep.reidx
        (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q23 q24 q33) q38) q52) q57 :); have q106 := (fun (q70 : Reidx q57.stage) (q71 : ∀ (i : ShelfModel.Sample), Port.Free (q15 (q22.run (q33.run (q38.run (q52.run (q57.run
        (q70.run i))))))) (q58 (q70.run i))) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run i)))))))) (@Transfer.Prog.models_empty q70.stage)
        (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q45 q52) q57) q70) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q72 :); have q105 := (fun (q74 : Reidx q70.stage)
        (q75 : (i : ShelfModel.Sample) → Fintype (q2 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i)))))))))) (q76 : Rep q74.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q14.run
        (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i)))))))))) idxFin q75) => have q78 := (Rep.reidx (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q45 q52) q57) q70) q74 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))))) (@Transfer.Prog.models_empty q74.stage) q78 :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))))) q79 q78 :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q2 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))))) q80 q78 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ q75 q81 q76 :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q5 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))))) q79 (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _ q60 q70) q74) :);
        have q84 := (Rep.reidx (@Rep.reidx _ _ _ x _ (Rep.reidx q66 q57) q70) q74 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m)) _ x _ (fun i => q15 (q22.run (q33.run (q38.run (q52.run (q57.run
        (q70.run (q74.run i)))))))) q83 q84 :); have q86 := (Rep.reidx (@Rep.reidx _ q41 _ z _ (@Rep.reidx _ q41 _ z _ (@Rep.reidx _ q41 _ z q39 q40 q52) q57) q70) q74 :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → ℤ) q41 _ z _ (fun i => q39 (q52.run (q57.run (q70.run (q74.run i))))) q85 q86 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpShift._proof_1 S m x z) _ q87 :); have q89 := (@Transfer.Prog.models_push q74.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2)
        (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) S) S) idxFin) (hpShift x z) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))))⟩, q2 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run
        (q70.run (q74.run i))))))))⟩, q2 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))))⟩, q75 i⟩) (fun i => Port.vary (q15 (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i)))))))) fun s =>
        shiftM (q5 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))))) (q39 (q52.run (q57.run (q70.run (q74.run i)))) s)) q82 q88 :); have q90 := (Rep.reidx (@Rep.reidx _ _ _ m' _ (@Rep.reidx _ _ _ m' _
        (@Rep.reidx _ _ _ m' _ q42 q52) q57) q70) q74 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m' _ (fun i => q7 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))))) q79 q90 :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m')) _ y _ (fun i => q23 (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))) q91 (Rep.reidx (Rep.reidx q92 q70) q74) :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ) q41 _ w _ (fun i => q58 (q70.run (q74.run i))) q93 (@Rep.reidx _ q41 _ w _ (@Rep.reidx _ q41 _ w q58 q59 q70) q74) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpShift._proof_1 S m' y w) _ q94 :); have q96 := (@Transfer.Prog.models_push q74.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin) (hpShift x z)) (hpShift y w) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))))⟩, q2
        (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))))⟩, q2 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))))⟩, q75 i⟩, Port.vary (q15 (q22.run (q33.run (q38.run (q52.run
        (q57.run (q70.run (q74.run i)))))))) fun s => shiftM (q5 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))))) (q39 (q52.run (q57.run (q70.run (q74.run i)))) s)⟩) (fun i => Port.vary (q23 (q33.run
        (q38.run (q52.run (q57.run (q70.run (q74.run i))))))) fun s => shiftM (q7 (q14.run (q22.run (q33.run (q38.run (q52.run (q57.run (q70.run (q74.run i))))))))) (q58 (q70.run (q74.run i)) s)) q89 q95 :);
        have q98 := (Transfer.Prog.rep_read _ _ _ _ _ q97 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q82 q95) q88) :); have q99 := (Transfer.tr_eq _ _ (hpShift x z * hpShift y w)
        (hpShift y w * hpShift x z) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q96) q98 :); have q103 := (fun (q100 : ShelfModel.Sample) => have q101 := (q34 (q38.run (q52.run (q57.run (q70.run (q74.run q100))))) :); (q0 q101 (q53 (q57.run
        (q70.run (q74.run q100)))) (q71 (q74.run q100)) (q75 q100) :) :); (Transfer.doneBase q74.stage _ (Transfer.finish _ _ q99 q103) :) :); (Transfer.discharge _ _ (FintObj S) _ _ q73 q105 :) :);
        (Transfer.dischargeProof _ _ _ hw _ q69 q106 :) :); (Transfer.discharge _ _ q41 _ _ q56 q107 :) :); (Transfer.dischargeProof _ _ _ hz _ q51 q108 :) :); (Transfer.discharge _ _ q41 _ _ q37 q109 :) :);
        (Transfer.dischargeProof _ _ _ h _ q32 q110 :) :); (Transfer.discharge _ _ (HP S (HFin m')) _ _ q21 q111 :) :); (Transfer.discharge _ _ (HP S (HFin m)) _ _ q13 q113 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q119 :)
      exact Transfer.doneClose _ _ q121); rename_i qc0; clear S m shift_shift qc0 m' x y h z w hz hw; intro S m m' x y h z hz w hw capture)
  exact h.vary_comm (hz.map (shiftM m)) (hw.map (shiftM m'))

end OAI.NumberTheory.RankCircuits.Pas
