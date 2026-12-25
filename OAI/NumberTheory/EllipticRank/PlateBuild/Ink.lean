-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Market
public import OAI.NumberTheory.EllipticRank.PlateBuild.Cast

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] font

variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable (p : Plate h X)

variable {k : Tag letters} {a : Target letters}
variable {I J K : NSA.Obj.{0}}

/-- Integer entry. -/
def dot (v : Coef k (tgt I)) (i : I) : ℤˢ := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × font.Tag) × Type) × font.Coef (delta% (delta% ρ.1).2) (delta% ρ.2)) × (delta% (delta% ρ.1).2)) (fun ρ => ℤ) (fun ρ => (delta% (delta% ρ.1).2)
  (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × font.Tag) × Type) × font.Coef (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2)) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × font.Tag) × Type)
  (fun ρ => font.Coef (delta% (delta% ρ.1).2) (delta% ρ.2)) (coefs k (tgt I)) (Transfer.Prog.push ((_ : PUnit.{1}) × font.Tag) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => font.Tag)
  (tags letters) Transfer.Prog.empty k) I) v) i) (fixed ℤ) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  have q31 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q1)
                                                    (@Transfer.tr_std q1 Alphabet font) :); have q29 := (fun (q2 : ShelfModel.Sample → font.Tag) (q3 : Rep q1 k q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag)
                                                    (tags letters) _ k _ q2 q8 q3 :); have q27 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                    (GermKit.U.standard Type) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q6 :); have q10 := (@Transfer.Prog.models_push q1
                                                    ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) (targets letters) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) (tags letters)
                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) (tgt I) (fun i => ⟨⟨PUnit.unit, font⟩, q2 i⟩) (fun i => q4 i) q9 q7 :);
                                                    have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q10 :); have q25 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → font.Coef (q2 (q12.run i)) (q4
                                                    (q12.run i))) (q14 : Rep q12.stage v q13) => have q23 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q4 (q12.run (q15.run i))) (q17 : Rep q15.stage i q16) =>
                                                    have q18 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) (tags letters) _ k _ (fun i => q2 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
                                                    (Rep.reidx q3 q12) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q12.run (q15.run i))) q18 (Rep.reidx
                                                    (Rep.reidx q5 q12) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) (coefs k (tgt I)) _ v _ (fun i => q13 (q15.run i)) q19
                                                    (@Rep.reidx _ _ _ v q13 q14 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q16 q20 q17 :); have q22 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _
                                                    (fixed ℤ) _ q21 (@Transfer.tr_std q15.stage Type ℤ) :); (Transfer.doneBase q15.stage _ q22 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q5 q12) q23 :) :); (Transfer.discharge _ _
                                                    (coefs k (tgt I)) _ _ q11 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :) :);
                                                    (Transfer.dischargeFixed _ _ (tags letters) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                       (@Transfer.tr_std q1 _ _))) q29 :)
                                                  exact Transfer.doneClose _ _ q31))

lemma coef_ext {v w : Coef k (tgt I)} (e : ∀ i, dot v i = dot w i) : v = w := by
  (suffices q0 : ∀ {I : Type} {k : font.Tag} {v w : font.Coef k I}, (∀ (i : I), v i = w i) → v = w from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := tags letters
      let q9 := fixed Alphabet
      let q12 := targets letters
      let q13 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q9 Transfer.Prog.empty letters) k
      let q19 := coefs k (tgt I)
      have q115 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Alphabet font) :); have q113 := (fun
        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
        (tgt._proof_1 I) _ q7 :); have q111 := (fun (q4 : ShelfModel.Sample → font.Tag) (q5 : Rep q1 k q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q6 _ k _ q4 q10 q5 :); have q14 := (@Transfer.Prog.models_push q1
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q12 q13 (tgt I) (fun i => ⟨⟨PUnit.unit, font⟩, q4 i⟩) (fun i => q2 i) q11 q8 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q14 :); have q110 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → font.Coef (q4 (q16.run i)) (q2 (q16.run i))) (q18 : Rep q16.stage v q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q9 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage Alphabet font) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q6 _ k _ (fun i => q4 (q16.run i)) q20
        (Rep.reidx q5 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :);
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q22 :); have q24 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q12 q13 (tgt I) (fun i =>
        ⟨⟨PUnit.unit, font⟩, q4 (q16.run i)⟩) (fun i => q2 (q16.run i)) q21 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q24 :); have q109 := (fun (q26 : Reidx q16.stage)
        (q27 : (i : ShelfModel.Sample) → font.Coef (q4 (q16.run (q26.run i))) (q2 (q16.run (q26.run i)))) (q28 : Rep q26.stage w q27) => have q102 := (fun (q29 : NSA.Obj.El I) (q30 : Reidx q26.stage) (q31 : (i : ShelfModel.Sample) → q2
        (q16.run (q26.run (q30.run i)))) (q32 : Rep q30.stage q29 q31) => have q62 := (fun (q33 : ShelfModel.Stage) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ letters _ (fun i => font)
        (@Transfer.Prog.models_empty q33) (@Transfer.tr_std q33 Alphabet font) :); have q60 := (fun (q34 : ShelfModel.Sample → font.Tag) (q35 : Rep q33 k q34) => have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Tag) q6 _ k _ q34 q38 q35 :); have q58 := (fun (q36 : ShelfModel.Sample → Type) (q37 : Rep q33 I q36) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q36
        (@Transfer.Prog.models_empty q33) q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q40 :); have q42 := (@Transfer.Prog.models_push q33 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ =>
        ρ.1.2.Target) q12 q13 (tgt I) (fun i => ⟨⟨PUnit.unit, font⟩, q34 i⟩) (fun i => q36 i) q39 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q42 :); have q57 := (fun (q44 : Reidx q33)
        (q45 : (i : ShelfModel.Sample) → font.Coef (q34 (q44.run i)) (q36 (q44.run i))) (q46 : Rep q44.stage v q45) => have q55 := (fun (q47 : Reidx q44.stage) (q48 : (i : ShelfModel.Sample) → q36 (q44.run (q47.run i)))
        (q49 : Rep q47.stage q29 q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q6 _ k _ (fun i => q34 (q44.run (q47.run i))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q35 q44) q47) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q36 (q44.run (q47.run i))) q50 (Rep.reidx (Rep.reidx q37 q44) q47) :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        font.Coef ρ.1.2 ρ.2) q19 _ v _ (fun i => q45 (q47.run i)) q51 (@Rep.reidx _ q19 _ v q45 q46 q47) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q29 _ q48 q52 q49 :); have q54 := (Transfer.Prog.fits _ (fun ρ => ℤ)
        (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q53 (@Transfer.tr_std q47.stage Type ℤ) :); (Transfer.doneBase q47.stage _ q54 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q37 q44) q55 :) :); (Transfer.discharge _ _ q19 _ _ q43 q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type 1) Type) q58 :) :); (Transfer.dischargeFixed _ _ q6 _ _ (@Transfer.Prog.rep_readType q33 _ _ _ _ (@Transfer.Prog.models_push q33 (PUnit.{1}) _ q9 _ _ _ _
        (@Transfer.Prog.models_empty q33) (@Transfer.tr_std q33 _ _))) q60 :) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q6 _ k _ (fun i => q4 (q16.run (q26.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q5 q16) q26) q30) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q16.run (q26.run (q30.run i)))) q63 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q16) q26) q30) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q19 _ v _ (fun i => q17 (q26.run (q30.run i))) q64 (@Rep.reidx _ q19 _ v _ (@Rep.reidx _ q19 _ v q17 q18 q26) q30) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q29 _ q31 q65 q32 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q66 :); have q97 := (fun (q68 : ShelfModel.Stage) =>
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q68) (@Transfer.tr_std q68 Alphabet font) :); have q95 := (fun (q69 : ShelfModel.Sample → font.Tag)
        (q70 : Rep q68 k q69) => have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q6 _ k _ q69 q73 q70 :); have q93 := (fun (q71 : ShelfModel.Sample → Type) (q72 : Rep q68 I q71) => have q75 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ I _ q71 (@Transfer.Prog.models_empty q68) q72 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q75 :); have q77 := (@Transfer.Prog.models_push q68
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q12 q13 (tgt I) (fun i => ⟨⟨PUnit.unit, font⟩, q69 i⟩) (fun i => q71 i) q74 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q77 :); have q92 := (fun (q79 : Reidx q68) (q80 : (i : ShelfModel.Sample) → font.Coef (q69 (q79.run i)) (q71 (q79.run i))) (q81 : Rep q79.stage w q80) => have q90 := (fun (q82 : Reidx q79.stage)
        (q83 : (i : ShelfModel.Sample) → q71 (q79.run (q82.run i))) (q84 : Rep q82.stage q29 q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q6 _ k _ (fun i => q69 (q79.run (q82.run i)))
        (@Transfer.Prog.models_empty q82.stage) (Rep.reidx (Rep.reidx q70 q79) q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q71 (q79.run (q82.run i))) q85 (Rep.reidx
        (Rep.reidx q72 q79) q82) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q19 _ w _ (fun i => q80 (q82.run i)) q86 (@Rep.reidx _ q19 _ w q80 q81 q82) :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) I _ q29 _ q83 q87 q84 :); have q89 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q88 (@Transfer.tr_std q82.stage Type ℤ) :); (Transfer.doneBase q82.stage _ q89 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q72 q79) q90 :) :); (Transfer.discharge _ _ q19 _ _ q78 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 1) Type) q93 :) :); (Transfer.dischargeFixed _ _ q6 _ _
        (@Transfer.Prog.rep_readType q68 _ _ _ _ (@Transfer.Prog.models_push q68 (PUnit.{1}) _ q9 _ _ _ _ (@Transfer.Prog.models_empty q68) (@Transfer.tr_std q68 _ _))) q95 :) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
        font.Coef ρ.1.2 ρ.2) q19 _ w _ (fun i => q27 (q30.run i)) q64 (@Rep.reidx _ q19 _ w q27 q28 q30) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q29 _ q31 q98 q32 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q97) _ q99 :); (Transfer.tr_eq _ _ (dot v q29) (dot w q29) _ _ q67 q100 :) :); have q103 := (@Transfer.tr_all q26.stage I (fun i => q2 (q16.run (q26.run i))) (fun i => dot v i = dot w i) (fun i i_1 => q17
        (q26.run i) i_1 = q27 i i_1) (Rep.reidx (Rep.reidx q3 q16) q26) q102 :); have q108 := (fun (q104 : Reidx q26.stage) (q105 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q16.run (q26.run (q104.run i)))), q17 (q26.run (q104.run i)) i_1 = q27
        (q104.run i) i_1) => have q107 := (Transfer.finish _ _ (@Transfer.tr_eq _ q19 _ v w _ _ (@Rep.reidx _ q19 _ v _ (@Rep.reidx _ q19 _ v q17 q18 q26) q104) (@Rep.reidx _ q19 _ w q27 q28 q104)) (fun (q106 : ShelfModel.Sample) => q0
        (q105 q106)) :); (Transfer.doneBase q104.stage _ q107 :) :); (Transfer.dischargeProof _ _ _ e _ q103 q108 :) :); (Transfer.discharge _ _ q19 _ _ q25 q109 :) :); (Transfer.discharge _ _ q19 _ _ q15 q110 :) :);
        (Transfer.dischargeFixed _ _ q6 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q111 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q113 :)
      exact Transfer.doneClose _ _ q115); clear k I coef_ext v w e; intro I k v w e); exact funext e

@[simp] lemma dot_zero (i : I) : dot (k := k) 0 i = 0 := by (suffices q0 : ∀ {k : font.Tag} {I : Type} (i : I), @Eq Int (@OfNat.ofNat (font.Coef k I) (nat_lit 0) (@Zero.toOfNat0 (font.Coef k I) (@NegZeroClass.toZero (font.Coef k I)
                                                               (@SubNegZeroMonoid.toNegZeroClass (font.Coef k I) (@SubtractionMonoid.toSubNegZeroMonoid (font.Coef k I) (@SubtractionCommMonoid.toSubtractionMonoid (font.Coef k I)
                                                               (@AddCommGroup.toDivisionAddCommMonoid (font.Coef k I) (font.group k I))))))) i) (@OfNat.ofNat Int (nat_lit 0) (@Zero.toOfNat0 Int (@MulZeroClass.toZero Int
                                                               (@instMulZeroClassOfSemiring Int Int.instSemiring)))) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q4 := tags letters
                                                                let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                  (fixed Alphabet) Transfer.Prog.empty letters) k
                                                                let q20 := tgt I
                                                                have q41 := fun (q10 : ShelfModel.Stage) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
                                                                  (@Transfer.Prog.models_empty q10) (@Transfer.tr_std q10 Alphabet font) :); have q39 := (fun (q11 : ShelfModel.Sample → font.Tag) (q12 : Rep q10 k q11) =>
                                                                  have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _ q11 q17 q12 :); have q37 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q10 I q13) =>
                                                                  have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q13 (@Transfer.Prog.models_empty q10) q14 :);
                                                                  have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q15 :); have q21 := (@Transfer.Prog.models_push q10 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ =>
                                                                  ρ.1.2.Target) (targets letters) q19 q20 (fun i => ⟨⟨PUnit.unit, font⟩, q11 i⟩) (fun i => q13 i) q18 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q21 :); have q36 := (fun (q23 : Reidx q10) (q24 : (i : ShelfModel.Sample) → font.Coef (q11 (q23.run i)) (q13 (q23.run i))) (q25 : @Rep q23.stage
                                                                  (coefs k q20) (fun i => font.Coef (q11 (q23.run i)) (q13 (q23.run i))) 0 q24) => have q34 := (fun (q26 : Reidx q23.stage) (q27 : (i : ShelfModel.Sample) → q13 (q23.run
                                                                  (q26.run i))) (q28 : Rep q26.stage i q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q11 (q23.run (q26.run i)))
                                                                  (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q12 q23) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
                                                                  (fun i => q13 (q23.run (q26.run i))) q29 (Rep.reidx (Rep.reidx q14 q23) q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) (coefs k q20) _ 0 _
                                                                  (fun i => q24 (q26.run i)) q30 (@Rep.reidx _ _ _ _ q24 q25 q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q27 q31 q28 :);
                                                                  have q33 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q32 (@Transfer.tr_std q26.stage Type ℤ) :); (Transfer.doneBase q26.stage _ q33 :) :);
                                                                  (Transfer.discharge _ _ _ _ _ (Rep.reidx q14 q23) q34 :) :); (Transfer.discharge _ _ (coefs k q20) _ _ q22 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10
                                                                  (Type 1) Type) q37 :) :); (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q10 _ _ _ _ (@Transfer.Prog.models_push q10 (PUnit.{1}) _ _ _ _ _ _
                                                                                               (@Transfer.Prog.models_empty q10) (@Transfer.tr_std q10 _ _))) q39 :)
                                                                have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → font.Tag) (q3 : Rep q1 k q2) => have q58 := (fun (q5 : ShelfModel.Sample → Type)
                                                                  (q6 : Rep q1 I q5) => have q57 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q5 (q7.run i)) (q9 : Rep q7.stage i q8) => have q42 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage Alphabet font) :);
                                                                  have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _ (fun i => q2 (q7.run i)) q42 (Rep.reidx q3 q7) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Type) (GermKit.U.standard Type) _ I _ (fun i => q5 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q6 q7) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (tgt._proof_1 I) _ q44 :); have q46 := (@Transfer.Prog.models_push q7.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) (targets letters) q19 q20
                                                                  (fun i => ⟨⟨PUnit.unit, font⟩, q2 (q7.run i)⟩) (fun i => q5 (q7.run i)) q43 q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@instZeroCoef._proof_1 letters k q20) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q2 (q7.run i))
                                                                  (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q5
                                                                  (q7.run i)) q48 (Rep.reidx q6 q7) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) (coefs k q20) _ 0 _ (fun i => 0) q49 q47 :);
                                                                  have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q8 q50 q9 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q51 :);
                                                                  have q53 := (Transfer.tr_eq _ _ (@dot k I 0 i) _ _ _ q52 (@Transfer.tr_std q7.stage ℤ 0) :); have q55 := (fun (q54 : ShelfModel.Sample) => @q0 (q2 (q7.run q54)) (q5
                                                                  (q7.run q54)) (q8 q54) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q53 q55) :) :); (Transfer.discharge _ _ _ _ _ q6 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                  (@Transfer.tr_std q1 (Type 1) Type) q58 :) :); (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                                                                    (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q60 :)
                                                                exact Transfer.doneClose _ _ q62); clear k I dot_zero i; intro k I i); rfl

@[simp] lemma dot_add (v w : Coef k (tgt I)) (i) :
    dot (v+w) i = dot v i + dot w i := by (suffices q0 : ∀ {k : font.Tag} {I : Type} (v w : font.Coef k I) (i : I), (v + w) i = v i + w i from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q4 := tags letters
                                              let q7 := GermKit.U.standard Type
                                              let q10 := fixed Alphabet
                                              let q13 := targets letters
                                              let q14 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q10 Transfer.Prog.empty letters) k
                                              let q15 := tgt I
                                              let q21 := coefs k q15
                                              have q63 := fun (q34 : ShelfModel.Stage) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q34)
                                                (@Transfer.tr_std q34 Alphabet font) :); have q61 := (fun (q35 : ShelfModel.Sample → font.Tag) (q36 : Rep q34 k q35) => have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.2.Tag) q4 _ k _ q35 q39 q36 :); have q59 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q34 I q37) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ q37
                                                (@Transfer.Prog.models_empty q34) q38 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q41 :); have q43 := (@Transfer.Prog.models_push q34
                                                ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q13 q14 q15 (fun i => ⟨⟨PUnit.unit, font⟩, q35 i⟩) (fun i => q37 i) q40 q42 :); have q44 := (Transfer.Prog.rep_readType _
                                                (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q43 :); have q58 := (fun (q45 : Reidx q34) (q46 : (i : ShelfModel.Sample) → font.Coef (q35 (q45.run i)) (q37 (q45.run i))) (q47 : Rep q45.stage
                                                (v + w) q46) => have q56 := (fun (q48 : Reidx q45.stage) (q49 : (i : ShelfModel.Sample) → q37 (q45.run (q48.run i))) (q50 : Rep q48.stage i q49) => have q51 := (Transfer.Prog.models_push _
                                                (fun ρ => font.Tag) q4 _ k _ (fun i => q35 (q45.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q36 q45) q48) :); have q52 := (Transfer.Prog.models_push _
                                                (fun ρ => Type) q7 _ I _ (fun i => q37 (q45.run (q48.run i))) q51 (Rep.reidx (Rep.reidx q38 q45) q48) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q21 _
                                                (v + w) _ (fun i => q46 (q48.run i)) q52 (@Rep.reidx _ q21 _ _ q46 q47 q48) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q49 q53 q50 :);
                                                have q55 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q54 (@Transfer.tr_std q48.stage Type ℤ) :); (Transfer.doneBase q48.stage _ q55 :) :);
                                                (Transfer.discharge _ _ _ _ _ (Rep.reidx q38 q45) q56 :) :); (Transfer.discharge _ _ q21 _ _ q44 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q59 :) :);
                                                (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q34 _ _ _ _ (@Transfer.Prog.models_push q34 (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q34)
                                                   (@Transfer.tr_std q34 _ _))) q61 :)
                                              have q77 := @instAddHy._proof_1 ℤ Int.instAdd (dot v i) (dot w i)
                                              have q107 := fun (q78 : ShelfModel.Stage) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q78)
                                                (@Transfer.tr_std q78 Alphabet font) :); have q105 := (fun (q79 : ShelfModel.Sample → font.Tag) (q80 : Rep q78 k q79) => have q84 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.2.Tag) q4 _ k _ q79 q83 q80 :); have q103 := (fun (q81 : ShelfModel.Sample → Type) (q82 : Rep q78 I q81) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ q81
                                                (@Transfer.Prog.models_empty q78) q82 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q85 :); have q87 := (@Transfer.Prog.models_push q78
                                                ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q13 q14 q15 (fun i => ⟨⟨PUnit.unit, font⟩, q79 i⟩) (fun i => q81 i) q84 q86 :); have q88 := (Transfer.Prog.rep_readType _
                                                (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q87 :); have q102 := (fun (q89 : Reidx q78) (q90 : (i : ShelfModel.Sample) → font.Coef (q79 (q89.run i)) (q81 (q89.run i))) (q91 : Rep q89.stage v q90) =>
                                                have q100 := (fun (q92 : Reidx q89.stage) (q93 : (i : ShelfModel.Sample) → q81 (q89.run (q92.run i))) (q94 : Rep q92.stage i q93) => have q95 := (Transfer.Prog.models_push _ (fun ρ =>
                                                font.Tag) q4 _ k _ (fun i => q79 (q89.run (q92.run i))) (@Transfer.Prog.models_empty q92.stage) (Rep.reidx (Rep.reidx q80 q89) q92) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Type) q7 _ I _ (fun i => q81 (q89.run (q92.run i))) q95 (Rep.reidx (Rep.reidx q82 q89) q92) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q21 _ v _ (fun i => q90
                                                (q92.run i)) q96 (@Rep.reidx _ q21 _ v q90 q91 q92) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q93 q97 q94 :); have q99 := (Transfer.Prog.fits _ (fun ρ => ℤ)
                                                (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q98 (@Transfer.tr_std q92.stage Type ℤ) :); (Transfer.doneBase q92.stage _ q99 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q82 q89) q100 :) :);
                                                (Transfer.discharge _ _ q21 _ _ q88 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 1) Type) q103 :) :);
                                                (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q78 _ _ _ _ (@Transfer.Prog.models_push q78 (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q78)
                                                   (@Transfer.tr_std q78 _ _))) q105 :)
                                              have q141 := fun (q112 : ShelfModel.Stage) => have q117 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q112)
                                                (@Transfer.tr_std q112 Alphabet font) :); have q139 := (fun (q113 : ShelfModel.Sample → font.Tag) (q114 : Rep q112 k q113) => have q118 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.2.Tag) q4 _ k _ q113 q117 q114 :); have q137 := (fun (q115 : ShelfModel.Sample → Type) (q116 : Rep q112 I q115) => have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ q115
                                                (@Transfer.Prog.models_empty q112) q116 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q119 :); have q121 := (@Transfer.Prog.models_push q112
                                                ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q13 q14 q15 (fun i => ⟨⟨PUnit.unit, font⟩, q113 i⟩) (fun i => q115 i) q118 q120 :);
                                                have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q121 :); have q136 := (fun (q123 : Reidx q112) (q124 : (i : ShelfModel.Sample) → font.Coef (q113 (q123.run i))
                                                (q115 (q123.run i))) (q125 : Rep q123.stage w q124) => have q134 := (fun (q126 : Reidx q123.stage) (q127 : (i : ShelfModel.Sample) → q115 (q123.run (q126.run i)))
                                                (q128 : Rep q126.stage i q127) => have q129 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q113 (q123.run (q126.run i))) (@Transfer.Prog.models_empty q126.stage)
                                                (Rep.reidx (Rep.reidx q114 q123) q126) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q115 (q123.run (q126.run i))) q129 (Rep.reidx
                                                (Rep.reidx q116 q123) q126) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q21 _ w _ (fun i => q124 (q126.run i)) q130 (@Rep.reidx _ q21 _ w q124 q125 q126) :);
                                                have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q127 q131 q128 :); have q133 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q132
                                                (@Transfer.tr_std q126.stage Type ℤ) :); (Transfer.doneBase q126.stage _ q133 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q116 q123) q134 :) :);
                                                (Transfer.discharge _ _ q21 _ _ q122 q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q112 (Type 1) Type) q137 :) :);
                                                (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q112 _ _ _ _ (@Transfer.Prog.models_push q112 (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q112)
                                                   (@Transfer.tr_std q112 _ _))) q139 :)
                                              have q159 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q1)
                                                (@Transfer.tr_std q1 Alphabet font) :); have q157 := (fun (q2 : ShelfModel.Sample → font.Tag) (q3 : Rep q1 k q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.2.Tag) q4 _ k _ q2 q11 q3 :); have q155 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ q5
                                                (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q8 :); have q16 := (@Transfer.Prog.models_push q1
                                                ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q13 q14 q15 (fun i => ⟨⟨PUnit.unit, font⟩, q2 i⟩) (fun i => q5 i) q12 q9 :); have q17 := (Transfer.Prog.rep_readType _
                                                (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q16 :); have q154 := (fun (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → font.Coef (q2 (q18.run i)) (q5 (q18.run i))) (q20 : Rep q18.stage v q19) =>
                                                have q22 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Alphabet font) :);
                                                have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _ (fun i => q2 (q18.run i)) q22 (Rep.reidx q3 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _
                                                (fun i => q5 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q6 q18) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q24 :);
                                                have q26 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q13 q14 q15 (fun i => ⟨⟨PUnit.unit, font⟩, q2 (q18.run i)⟩) (fun i => q5
                                                (q18.run i)) q23 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q26 :); have q153 := (fun (q28 : Reidx q18.stage)
                                                (q29 : (i : ShelfModel.Sample) → font.Coef (q2 (q18.run (q28.run i))) (q5 (q18.run (q28.run i)))) (q30 : Rep q28.stage w q29) => have q151 := (fun (q31 : Reidx q28.stage)
                                                (q32 : (i : ShelfModel.Sample) → q5 (q18.run (q28.run (q31.run i)))) (q33 : Rep q31.stage i q32) => have q64 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q2 (q18.run
                                                (q28.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q18) q28) q31) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _
                                                (fun i => q5 (q18.run (q28.run (q31.run i)))) q64 (Rep.reidx (Rep.reidx (Rep.reidx q6 q18) q28) q31) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ letters _ (fun i =>
                                                font) (@Transfer.Prog.models_empty q31.stage) (@Transfer.tr_std q31.stage Alphabet font) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _ (fun i => q2 (q18.run (q28.run
                                                (q31.run i)))) q66 (Rep.reidx (Rep.reidx (Rep.reidx q3 q18) q28) q31) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q5 (q18.run (q28.run (q31.run i))))
                                                (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q18) q28) q31) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q68 :);
                                                have q70 := (@Transfer.Prog.models_push q31.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q13 q14 q15 (fun i => ⟨⟨PUnit.unit, font⟩, q2 (q18.run (q28.run
                                                (q31.run i)))⟩) (fun i => q5 (q18.run (q28.run (q31.run i)))) q67 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) q21 _ v _ (fun i => q19 (q28.run
                                                (q31.run i))) q70 (@Rep.reidx _ q21 _ v _ (@Rep.reidx _ q21 _ v q19 q20 q28) q31) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2) q21 _ w _ (fun i => q29
                                                (q31.run i)) q71 (@Rep.reidx _ q21 _ w q29 q30 q31) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddCoef._proof_1 letters k q15 v w) _ q72 :);
                                                have q74 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q21 _ (v + w) _ (fun i => q19 (q28.run (q31.run i)) + q29 (q31.run i)) q65 q73 :);
                                                have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q32 q74 q33 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q75 :);
                                                have q108 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q21 _ v _ (fun i => q19 (q28.run (q31.run i))) q65 (@Rep.reidx _ q21 _ v _ (@Rep.reidx _ q21 _ v q19 q20 q28) q31) :);
                                                have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q32 q108 q33 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q107) _ q109 :);
                                                have q111 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (dot v i) _ (fun i => q19 (q28.run (q31.run i)) (q32 i)) (@Transfer.Prog.models_empty q31.stage) q110 :);
                                                have q142 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q21 _ w _ (fun i => q29 (q31.run i)) q65 (@Rep.reidx _ q21 _ w q29 q30 q31) :);
                                                have q143 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q32 q142 q33 :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q141) _ q143 :);
                                                have q145 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (dot w i) _ (fun i => q29 (q31.run i) (q32 i)) q111 q144 :); have q146 := (Transfer.tr_eq _ _ (dot (v + w) i) _ _ _ q76
                                                (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q145) :); have q149 := (fun (q147 : ShelfModel.Sample) => @q0 (q2 (q18.run (q28.run (q31.run q147)))) (q5 (q18.run (q28.run (q31.run q147)))) (q19
                                                (q28.run (q31.run q147))) (q29 (q31.run q147)) (q32 q147) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q146 q149) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                                                (Rep.reidx q6 q18) q28) q151 :) :); (Transfer.discharge _ _ q21 _ _ q27 q153 :) :); (Transfer.discharge _ _ q21 _ _ q17 q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                (Type 1) Type) q155 :) :); (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                                              (@Transfer.tr_std q1 _ _))) q157 :)
                                              exact Transfer.doneClose _ _ q159); clear k I dot_add v w i; intro k I v w i); rfl

@[simp] lemma dot_neg (v : Coef k (tgt I)) (i) :
    dot (-v) i = -dot v i := by (suffices q0 : ∀ {k : font.Tag} {I : Type} (v : font.Coef k I) (i : I), (-v) i = -v i from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    let q4 := tags letters
                                    let q9 := fixed Alphabet
                                    let q12 := targets letters
                                    let q13 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q9 Transfer.Prog.empty letters) k
                                    let q14 := tgt I
                                    let q20 := coefs k q14
                                    have q53 := fun (q24 : ShelfModel.Stage) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q24)
                                      (@Transfer.tr_std q24 Alphabet font) :); have q51 := (fun (q25 : ShelfModel.Sample → font.Tag) (q26 : Rep q24 k q25) => have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                      ρ.2.Tag) q4 _ k _ q25 q29 q26 :); have q49 := (fun (q27 : ShelfModel.Sample → Type) (q28 : Rep q24 I q27) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q27
                                      (@Transfer.Prog.models_empty q24) q28 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q31 :); have q33 := (@Transfer.Prog.models_push q24
                                      ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q12 q13 q14 (fun i => ⟨⟨PUnit.unit, font⟩, q25 i⟩) (fun i => q27 i) q30 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                      ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q33 :); have q48 := (fun (q35 : Reidx q24) (q36 : (i : ShelfModel.Sample) → font.Coef (q25 (q35.run i)) (q27 (q35.run i))) (q37 : Rep q35.stage (-v) q36) => have q46 := (fun
                                      (q38 : Reidx q35.stage) (q39 : (i : ShelfModel.Sample) → q27 (q35.run (q38.run i))) (q40 : Rep q38.stage i q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q25
                                      (q35.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q26 q35) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
                                      q27 (q35.run (q38.run i))) q41 (Rep.reidx (Rep.reidx q28 q35) q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q20 _ (-v) _ (fun i => q36 (q38.run i)) q42
                                      (@Rep.reidx _ q20 _ _ q36 q37 q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q39 q43 q40 :); have q45 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _
                                      (fixed ℤ) _ q44 (@Transfer.tr_std q38.stage Type ℤ) :); (Transfer.doneBase q38.stage _ q45 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q28 q35) q46 :) :);
                                      (Transfer.discharge _ _ q20 _ _ q34 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 1) Type) q49 :) :);
                                      (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q24 _ _ _ _ (@Transfer.Prog.models_push q24 (PUnit.{1}) _ q9 _ _ _ _ (@Transfer.Prog.models_empty q24)
                                         (@Transfer.tr_std q24 _ _))) q51 :)
                                    have q95 := fun (q66 : ShelfModel.Stage) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q66)
                                      (@Transfer.tr_std q66 Alphabet font) :); have q93 := (fun (q67 : ShelfModel.Sample → font.Tag) (q68 : Rep q66 k q67) => have q72 := (Transfer.Prog.models_push _ (fun ρ =>
                                      ρ.2.Tag) q4 _ k _ q67 q71 q68 :); have q91 := (fun (q69 : ShelfModel.Sample → Type) (q70 : Rep q66 I q69) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q69
                                      (@Transfer.Prog.models_empty q66) q70 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q73 :); have q75 := (@Transfer.Prog.models_push q66
                                      ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q12 q13 q14 (fun i => ⟨⟨PUnit.unit, font⟩, q67 i⟩) (fun i => q69 i) q72 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                      ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q75 :); have q90 := (fun (q77 : Reidx q66) (q78 : (i : ShelfModel.Sample) → font.Coef (q67 (q77.run i)) (q69 (q77.run i))) (q79 : Rep q77.stage v q78) => have q88 := (fun
                                      (q80 : Reidx q77.stage) (q81 : (i : ShelfModel.Sample) → q69 (q77.run (q80.run i))) (q82 : Rep q80.stage i q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q67
                                      (q77.run (q80.run i))) (@Transfer.Prog.models_empty q80.stage) (Rep.reidx (Rep.reidx q68 q77) q80) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
                                      q69 (q77.run (q80.run i))) q83 (Rep.reidx (Rep.reidx q70 q77) q80) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q20 _ v _ (fun i => q78 (q80.run i)) q84
                                      (@Rep.reidx _ q20 _ v q78 q79 q80) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q81 q85 q82 :); have q87 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _
                                      (fixed ℤ) _ q86 (@Transfer.tr_std q80.stage Type ℤ) :); (Transfer.doneBase q80.stage _ q87 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q70 q77) q88 :) :);
                                      (Transfer.discharge _ _ q20 _ _ q76 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 (Type 1) Type) q91 :) :);
                                      (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q66 _ _ _ _ (@Transfer.Prog.models_push q66 (PUnit.{1}) _ q9 _ _ _ _ (@Transfer.Prog.models_empty q66)
                                         (@Transfer.tr_std q66 _ _))) q93 :)
                                    have q112 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q1)
                                      (@Transfer.tr_std q1 Alphabet font) :); have q110 := (fun (q2 : ShelfModel.Sample → font.Tag) (q3 : Rep q1 k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _ q2 q10 q3 :);
                                      have q108 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :);
                                      have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q7 :); have q15 := (@Transfer.Prog.models_push q1 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q12 q13 q14
                                      (fun i => ⟨⟨PUnit.unit, font⟩, q2 i⟩) (fun i => q5 i) q11 q8 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q15 :); have q107 := (fun (q17 : Reidx q1)
                                      (q18 : (i : ShelfModel.Sample) → font.Coef (q2 (q17.run i)) (q5 (q17.run i))) (q19 : Rep q17.stage v q18) => have q105 := (fun (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q5 (q17.run
                                      (q21.run i))) (q23 : Rep q21.stage i q22) => have q54 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q2 (q17.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx
                                      (Rep.reidx q3 q17) q21) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q5 (q17.run (q21.run i))) q54 (Rep.reidx (Rep.reidx q6 q17) q21) :);
                                      have q56 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage Alphabet font) :);
                                      have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _ (fun i => q2 (q17.run (q21.run i))) q56 (Rep.reidx (Rep.reidx q3 q17) q21) :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
                                      Type) (GermKit.U.standard Type) _ I _ (fun i => q5 (q17.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q6 q17) q21) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (tgt._proof_1 I) _ q58 :); have q60 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q12 q13 q14 (fun i => ⟨⟨PUnit.unit, font⟩, q2 (q17.run
                                      (q21.run i))⟩) (fun i => q5 (q17.run (q21.run i))) q57 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) q20 _ v _ (fun i => q18 (q21.run i)) q60
                                      (@Rep.reidx _ q20 _ v q18 q19 q21) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegCoef._proof_1 letters k q14 v) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
                                      font.Coef ρ.1.2 ρ.2) q20 _ (-v) _ (fun i => -q18 (q21.run i)) q55 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q22 q63 q23 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (Transfer.doneClose _ _ q53) _ q64 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q20 _ v _ (fun i => q18 (q21.run i)) q55 (@Rep.reidx _ q20 _ v q18 q19 q21) :);
                                      have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q22 q96 q23 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q95) _ q97 :);
                                      have q99 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (dot v i) _ (fun i => q18 (q21.run i) (q22 i)) (@Transfer.Prog.models_empty q21.stage) q98 :);
                                      have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt (dot v i)) _ q99 :); have q103 := (fun (q101 : ShelfModel.Sample) => @q0 (q2 (q17.run (q21.run q101))) (q5 (q17.run
                                      (q21.run q101))) (q18 (q21.run q101)) (q22 q101) :); have q104 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (dot (-v) i) _ _ _ q65 q100) q103 :); (Transfer.doneBase q21.stage _ q104 :) :);
                                      (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q17) q105 :) :); (Transfer.discharge _ _ q20 _ _ q16 q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q108 :) :);
                                      (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q110 :)
                                    exact Transfer.doneClose _ _ q112); clear k I dot_neg v i; intro k I v i); rfl

@[simp] lemma dot_sub (v w : Coef k (tgt I)) (i) :
    dot (v-w) i = dot v i - dot w i := by (suffices q0 : ∀ {k : font.Tag} {I : Type} (v w : font.Coef k I) (i : I), (v - w) i = v i - w i from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q4 := tags letters
                                              let q7 := GermKit.U.standard Type
                                              let q10 := fixed Alphabet
                                              let q13 := targets letters
                                              let q14 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q10 Transfer.Prog.empty letters) k
                                              let q15 := tgt I
                                              let q21 := coefs k q15
                                              have q63 := fun (q34 : ShelfModel.Stage) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q34)
                                                (@Transfer.tr_std q34 Alphabet font) :); have q61 := (fun (q35 : ShelfModel.Sample → font.Tag) (q36 : Rep q34 k q35) => have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.2.Tag) q4 _ k _ q35 q39 q36 :); have q59 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q34 I q37) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ q37
                                                (@Transfer.Prog.models_empty q34) q38 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q41 :); have q43 := (@Transfer.Prog.models_push q34
                                                ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q13 q14 q15 (fun i => ⟨⟨PUnit.unit, font⟩, q35 i⟩) (fun i => q37 i) q40 q42 :); have q44 := (Transfer.Prog.rep_readType _
                                                (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q43 :); have q58 := (fun (q45 : Reidx q34) (q46 : (i : ShelfModel.Sample) → font.Coef (q35 (q45.run i)) (q37 (q45.run i))) (q47 : Rep q45.stage
                                                (v - w) q46) => have q56 := (fun (q48 : Reidx q45.stage) (q49 : (i : ShelfModel.Sample) → q37 (q45.run (q48.run i))) (q50 : Rep q48.stage i q49) => have q51 := (Transfer.Prog.models_push _
                                                (fun ρ => font.Tag) q4 _ k _ (fun i => q35 (q45.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q36 q45) q48) :); have q52 := (Transfer.Prog.models_push _
                                                (fun ρ => Type) q7 _ I _ (fun i => q37 (q45.run (q48.run i))) q51 (Rep.reidx (Rep.reidx q38 q45) q48) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q21 _
                                                (v - w) _ (fun i => q46 (q48.run i)) q52 (@Rep.reidx _ q21 _ _ q46 q47 q48) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q49 q53 q50 :);
                                                have q55 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q54 (@Transfer.tr_std q48.stage Type ℤ) :); (Transfer.doneBase q48.stage _ q55 :) :);
                                                (Transfer.discharge _ _ _ _ _ (Rep.reidx q38 q45) q56 :) :); (Transfer.discharge _ _ q21 _ _ q44 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q59 :) :);
                                                (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q34 _ _ _ _ (@Transfer.Prog.models_push q34 (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q34)
                                                   (@Transfer.tr_std q34 _ _))) q61 :)
                                              have q77 := @instSubHy._proof_1 ℤ Int.instSub (dot v i) (dot w i)
                                              have q107 := fun (q78 : ShelfModel.Stage) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q78)
                                                (@Transfer.tr_std q78 Alphabet font) :); have q105 := (fun (q79 : ShelfModel.Sample → font.Tag) (q80 : Rep q78 k q79) => have q84 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.2.Tag) q4 _ k _ q79 q83 q80 :); have q103 := (fun (q81 : ShelfModel.Sample → Type) (q82 : Rep q78 I q81) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ q81
                                                (@Transfer.Prog.models_empty q78) q82 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q85 :); have q87 := (@Transfer.Prog.models_push q78
                                                ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q13 q14 q15 (fun i => ⟨⟨PUnit.unit, font⟩, q79 i⟩) (fun i => q81 i) q84 q86 :); have q88 := (Transfer.Prog.rep_readType _
                                                (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q87 :); have q102 := (fun (q89 : Reidx q78) (q90 : (i : ShelfModel.Sample) → font.Coef (q79 (q89.run i)) (q81 (q89.run i))) (q91 : Rep q89.stage v q90) =>
                                                have q100 := (fun (q92 : Reidx q89.stage) (q93 : (i : ShelfModel.Sample) → q81 (q89.run (q92.run i))) (q94 : Rep q92.stage i q93) => have q95 := (Transfer.Prog.models_push _ (fun ρ =>
                                                font.Tag) q4 _ k _ (fun i => q79 (q89.run (q92.run i))) (@Transfer.Prog.models_empty q92.stage) (Rep.reidx (Rep.reidx q80 q89) q92) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Type) q7 _ I _ (fun i => q81 (q89.run (q92.run i))) q95 (Rep.reidx (Rep.reidx q82 q89) q92) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q21 _ v _ (fun i => q90
                                                (q92.run i)) q96 (@Rep.reidx _ q21 _ v q90 q91 q92) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q93 q97 q94 :); have q99 := (Transfer.Prog.fits _ (fun ρ => ℤ)
                                                (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q98 (@Transfer.tr_std q92.stage Type ℤ) :); (Transfer.doneBase q92.stage _ q99 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q82 q89) q100 :) :);
                                                (Transfer.discharge _ _ q21 _ _ q88 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 1) Type) q103 :) :);
                                                (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q78 _ _ _ _ (@Transfer.Prog.models_push q78 (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q78)
                                                   (@Transfer.tr_std q78 _ _))) q105 :)
                                              have q141 := fun (q112 : ShelfModel.Stage) => have q117 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q112)
                                                (@Transfer.tr_std q112 Alphabet font) :); have q139 := (fun (q113 : ShelfModel.Sample → font.Tag) (q114 : Rep q112 k q113) => have q118 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.2.Tag) q4 _ k _ q113 q117 q114 :); have q137 := (fun (q115 : ShelfModel.Sample → Type) (q116 : Rep q112 I q115) => have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ q115
                                                (@Transfer.Prog.models_empty q112) q116 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q119 :); have q121 := (@Transfer.Prog.models_push q112
                                                ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q13 q14 q15 (fun i => ⟨⟨PUnit.unit, font⟩, q113 i⟩) (fun i => q115 i) q118 q120 :);
                                                have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q121 :); have q136 := (fun (q123 : Reidx q112) (q124 : (i : ShelfModel.Sample) → font.Coef (q113 (q123.run i))
                                                (q115 (q123.run i))) (q125 : Rep q123.stage w q124) => have q134 := (fun (q126 : Reidx q123.stage) (q127 : (i : ShelfModel.Sample) → q115 (q123.run (q126.run i)))
                                                (q128 : Rep q126.stage i q127) => have q129 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q113 (q123.run (q126.run i))) (@Transfer.Prog.models_empty q126.stage)
                                                (Rep.reidx (Rep.reidx q114 q123) q126) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q115 (q123.run (q126.run i))) q129 (Rep.reidx
                                                (Rep.reidx q116 q123) q126) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q21 _ w _ (fun i => q124 (q126.run i)) q130 (@Rep.reidx _ q21 _ w q124 q125 q126) :);
                                                have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q127 q131 q128 :); have q133 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q132
                                                (@Transfer.tr_std q126.stage Type ℤ) :); (Transfer.doneBase q126.stage _ q133 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q116 q123) q134 :) :);
                                                (Transfer.discharge _ _ q21 _ _ q122 q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q112 (Type 1) Type) q137 :) :);
                                                (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q112 _ _ _ _ (@Transfer.Prog.models_push q112 (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q112)
                                                   (@Transfer.tr_std q112 _ _))) q139 :)
                                              have q159 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q1)
                                                (@Transfer.tr_std q1 Alphabet font) :); have q157 := (fun (q2 : ShelfModel.Sample → font.Tag) (q3 : Rep q1 k q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.2.Tag) q4 _ k _ q2 q11 q3 :); have q155 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ q5
                                                (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q8 :); have q16 := (@Transfer.Prog.models_push q1
                                                ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q13 q14 q15 (fun i => ⟨⟨PUnit.unit, font⟩, q2 i⟩) (fun i => q5 i) q12 q9 :); have q17 := (Transfer.Prog.rep_readType _
                                                (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q16 :); have q154 := (fun (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → font.Coef (q2 (q18.run i)) (q5 (q18.run i))) (q20 : Rep q18.stage v q19) =>
                                                have q22 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Alphabet font) :);
                                                have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _ (fun i => q2 (q18.run i)) q22 (Rep.reidx q3 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _
                                                (fun i => q5 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q6 q18) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q24 :);
                                                have q26 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q13 q14 q15 (fun i => ⟨⟨PUnit.unit, font⟩, q2 (q18.run i)⟩) (fun i => q5
                                                (q18.run i)) q23 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q26 :); have q153 := (fun (q28 : Reidx q18.stage)
                                                (q29 : (i : ShelfModel.Sample) → font.Coef (q2 (q18.run (q28.run i))) (q5 (q18.run (q28.run i)))) (q30 : Rep q28.stage w q29) => have q151 := (fun (q31 : Reidx q28.stage)
                                                (q32 : (i : ShelfModel.Sample) → q5 (q18.run (q28.run (q31.run i)))) (q33 : Rep q31.stage i q32) => have q64 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q2 (q18.run
                                                (q28.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q18) q28) q31) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _
                                                (fun i => q5 (q18.run (q28.run (q31.run i)))) q64 (Rep.reidx (Rep.reidx (Rep.reidx q6 q18) q28) q31) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ letters _ (fun i =>
                                                font) (@Transfer.Prog.models_empty q31.stage) (@Transfer.tr_std q31.stage Alphabet font) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _ (fun i => q2 (q18.run (q28.run
                                                (q31.run i)))) q66 (Rep.reidx (Rep.reidx (Rep.reidx q3 q18) q28) q31) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q5 (q18.run (q28.run (q31.run i))))
                                                (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q18) q28) q31) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q68 :);
                                                have q70 := (@Transfer.Prog.models_push q31.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q13 q14 q15 (fun i => ⟨⟨PUnit.unit, font⟩, q2 (q18.run (q28.run
                                                (q31.run i)))⟩) (fun i => q5 (q18.run (q28.run (q31.run i)))) q67 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) q21 _ v _ (fun i => q19 (q28.run
                                                (q31.run i))) q70 (@Rep.reidx _ q21 _ v _ (@Rep.reidx _ q21 _ v q19 q20 q28) q31) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2) q21 _ w _ (fun i => q29
                                                (q31.run i)) q71 (@Rep.reidx _ q21 _ w q29 q30 q31) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubCoef._proof_1 letters k q15 v w) _ q72 :);
                                                have q74 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q21 _ (v - w) _ (fun i => q19 (q28.run (q31.run i)) - q29 (q31.run i)) q65 q73 :);
                                                have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q32 q74 q33 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q75 :);
                                                have q108 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q21 _ v _ (fun i => q19 (q28.run (q31.run i))) q65 (@Rep.reidx _ q21 _ v _ (@Rep.reidx _ q21 _ v q19 q20 q28) q31) :);
                                                have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q32 q108 q33 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q107) _ q109 :);
                                                have q111 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (dot v i) _ (fun i => q19 (q28.run (q31.run i)) (q32 i)) (@Transfer.Prog.models_empty q31.stage) q110 :);
                                                have q142 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q21 _ w _ (fun i => q29 (q31.run i)) q65 (@Rep.reidx _ q21 _ w q29 q30 q31) :);
                                                have q143 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q32 q142 q33 :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q141) _ q143 :);
                                                have q145 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (dot w i) _ (fun i => q29 (q31.run i) (q32 i)) q111 q144 :); have q146 := (Transfer.tr_eq _ _ (dot (v - w) i) _ _ _ q76
                                                (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q145) :); have q149 := (fun (q147 : ShelfModel.Sample) => @q0 (q2 (q18.run (q28.run (q31.run q147)))) (q5 (q18.run (q28.run (q31.run q147)))) (q19
                                                (q28.run (q31.run q147))) (q29 (q31.run q147)) (q32 q147) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q146 q149) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                                                (Rep.reidx q6 q18) q28) q151 :) :); (Transfer.discharge _ _ q21 _ _ q27 q153 :) :); (Transfer.discharge _ _ q21 _ _ q17 q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                (Type 1) Type) q155 :) :); (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                                              (@Transfer.tr_std q1 _ _))) q157 :)
                                              exact Transfer.doneClose _ _ q159); clear k I dot_sub v w i; intro k I v w i); rfl

def striking (v : Coef k a) (x : ℤˢ) := Transfer.Prog.readProp ((_ : (ρ : (_ : (_ : PUnit.{1}) × font.Target) × font.Tag) × font.Coef (delta% ρ.2) (delta% (delta% ρ.1).2)) × ℤ) (fun ρ => ∃ i, (delta% (delta% ρ.1).2) i = (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × font.Target) × font.Tag) × font.Coef (delta% ρ.2) (delta% (delta% ρ.1).2)) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × font.Target) × font.Tag) (fun ρ => font.Coef
  (delta% ρ.2) (delta% (delta% ρ.1).2)) (coefs k a) (Transfer.Prog.push ((_ : PUnit.{1}) × font.Target) (fun ρ => font.Tag) (tags letters) (Transfer.Prog.push PUnit.{1} (fun ρ => font.Target)
  (targets letters) Transfer.Prog.empty a) k) v) x)

lemma strikes (v : Coef k (tgt I)) (x) : striking v x ↔ ∃ i, dot v i = x := by (suffices q0 : ∀ {I : Type} {k : font.Tag} (v : font.Coef k I) (x : ℤ), (∃ i, v i = x) ↔ ∃ i, v i = x from (by
                                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                                   let q6 := tags letters
                                                                                   let q11 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                                     (fixed Alphabet) Transfer.Prog.empty letters) k
                                                                                   let q17 := coefs k (tgt I)
                                                                                   have q78 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
                                                                                     (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Alphabet font) :); have q76 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) =>
                                                                                     have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                     have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q7 :); have q74 := (fun (q4 : ShelfModel.Sample → font.Tag) (q5 : Rep q1 k q4) =>
                                                                                     have q10 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q6 _ k _ q4 q9 q5 :); have q12 := (@Transfer.Prog.models_push q1
                                                                                     ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) (targets letters) q11 (tgt I) (fun i => ⟨⟨PUnit.unit, font⟩, q4 i⟩) (fun i =>
                                                                                     q2 i) q10 q8 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q12 :); have q73 := (fun (q14 : Reidx q1)
                                                                                     (q15 : (i : ShelfModel.Sample) → font.Coef (q4 (q14.run i)) (q2 (q14.run i))) (q16 : Rep q14.stage v q15) => have q20 := (Transfer.Prog.models_push _
                                                                                     (fun ρ => font.Target) (targets letters) _ (tgt I) _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                                                                                     (tgt._proof_1 I) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx q1 _ _ I q2 q3 q14))) :);
                                                                                     have q21 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q6 _ k _ (fun i => q4 (q14.run i)) q20 (Rep.reidx q5 q14) :);
                                                                                     have q22 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.2 ρ.1.2) q17 _ v _ q15 q21 q16 :); have q71 := (fun (q18 : ShelfModel.Sample → ℤ)
                                                                                     (q19 : Rep q14.stage x q18) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q18 q22 q19 :);
                                                                                     have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ i, ρ.1.2 i = ρ.2) _ _ q23 :); have q65 := (fun (q25 : NSA.Obj.El I) (q26 : Reidx q14.stage)
                                                                                     (q27 : (i : ShelfModel.Sample) → q2 (q14.run (q26.run i))) (q28 : Rep q26.stage q25 q27) => have q58 := (fun (q29 : ShelfModel.Stage) =>
                                                                                     have q34 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q29)
                                                                                     (@Transfer.tr_std q29 Alphabet font) :); have q56 := (fun (q30 : ShelfModel.Sample → font.Tag) (q31 : Rep q29 k q30) =>
                                                                                     have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q6 _ k _ q30 q34 q31 :); have q54 := (fun (q32 : ShelfModel.Sample → Type)
                                                                                     (q33 : Rep q29 I q32) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q32
                                                                                     (@Transfer.Prog.models_empty q29) q33 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q36 :);
                                                                                     have q38 := (@Transfer.Prog.models_push q29 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) (targets letters) q11 (tgt I) (fun i =>
                                                                                     ⟨⟨PUnit.unit, font⟩, q30 i⟩) (fun i => q32 i) q35 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q38 :);
                                                                                     have q53 := (fun (q40 : Reidx q29) (q41 : (i : ShelfModel.Sample) → font.Coef (q30 (q40.run i)) (q32 (q40.run i))) (q42 : Rep q40.stage v q41) =>
                                                                                     have q51 := (fun (q43 : Reidx q40.stage) (q44 : (i : ShelfModel.Sample) → q32 (q40.run (q43.run i))) (q45 : Rep q43.stage q25 q44) =>
                                                                                     have q46 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q6 _ k _ (fun i => q30 (q40.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage)
                                                                                     (Rep.reidx (Rep.reidx q31 q40) q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q32 (q40.run
                                                                                     (q43.run i))) q46 (Rep.reidx (Rep.reidx q33 q40) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q17 _ v _ (fun i => q41
                                                                                     (q43.run i)) q47 (@Rep.reidx _ q17 _ v q41 q42 q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q25 _ q44 q48 q45 :);
                                                                                     have q50 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q49 (@Transfer.tr_std q43.stage Type ℤ) :);
                                                                                     (Transfer.doneBase q43.stage _ q50 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q33 q40) q51 :) :); (Transfer.discharge _ _ q17 _ _ q39 q53 :) :);
                                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 1) Type) q54 :) :); (Transfer.dischargeFixed _ _ q6 _ _
                                                                                     (@Transfer.Prog.rep_readType q29 _ _ _ _ (@Transfer.Prog.models_push q29 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q29)
                                                                                     (@Transfer.tr_std q29 _ _))) q56 :) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q6 _ k _ (fun i => q4 (q14.run (q26.run i)))
                                                                                     (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q5 q14) q26) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                     (GermKit.U.standard Type) _ I _ (fun i => q2 (q14.run (q26.run i))) q59 (Rep.reidx (Rep.reidx q3 q14) q26) :); have q61 := (Transfer.Prog.models_push _
                                                                                     (fun ρ => font.Coef ρ.1.2 ρ.2) q17 _ v _ (fun i => q15 (q26.run i)) q60 (Rep.reidx q16 q26) :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                     ρ.1.2) I _ q25 _ q27 q61 q28 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q62 :); (Transfer.tr_eq _ _
                                                                                     (dot v q25) _ _ _ q63 (Rep.reidx q19 q26) :) :); have q66 := (Transfer.tr_ex _ _ (fun i => dot v i = x) (fun i i_1 => q15 i i_1 = q18 i)
                                                                                     (Rep.reidx q3 q14) q65 :); have q69 := (fun (q67 : ShelfModel.Sample) => @q0 (q2 (q14.run q67)) (q4 (q14.run q67)) (q15 q67) (q18 q67) :);
                                                                                     have q70 := (Transfer.finish _ _ (Transfer.tr_iff (striking v x) _ _ _ q24 q66) q69 :); (Transfer.doneBase q14.stage _ q70 :) :);
                                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℤ) q71 :) :); (Transfer.discharge _ _ q17 _ _ q13 q73 :) :);
                                                                                     (Transfer.dischargeFixed _ _ q6 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                                     (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q76 :)
                                                                                   exact Transfer.doneClose _ _ q78); clear k I strikes v x; intro I k v x); rfl

/-- All entries moderate. -/
def Small (D : Scale) (v : Coef k a) := ∀ x, striking v x → x ∈ D.intRing

lemma small_dot {v : Coef k (tgt I)} : Small D v ↔ ∀ i, dot v i ∈ D.intRing := by
  simp [Small,strikes]

def jars (D : Scale) (k : Tag letters) (a : Target letters) :
    AddSubgroup (Coef k a) where
  carrier := {v | Small D v}
  zero_mem' := by
    obtain ⟨I,rfl⟩ := tgt_surj a
    exact small_dot.mpr (by simp)
  add_mem' := by
    obtain ⟨I,rfl⟩ := tgt_surj a
    intro v w h g
    exact small_dot.mpr fun i => by rw [dot_add]; exact add_mem (small_dot.mp h i) (small_dot.mp g i)
  neg_mem' := by
    obtain ⟨I,rfl⟩ := tgt_surj a
    intro v h
    exact small_dot.mpr fun i => by rw [dot_neg]; exact neg_mem (small_dot.mp h i)

open scoped Classical

lemma small_sum [D.Small I] (S : HFinset I) (v : I ⟶ᵢ coefs k a)
    (hv : ∀ i, Small D (v i)) : Small D (Coef.sum S v) := by
  obtain ⟨J,rfl⟩ := tgt_surj a
  apply small_dot.mpr; intro j
  change D.Mod _
  have := D.small_hFinite I
  have e : (dot (Coef.sum S v) j : ℝˢ) =
      hsum (fun i => if i ∈ S then (dot (v i) j : ℝˢ) else 0) := by
    (suffices q0 : ∀ {x14 : font.Tag}, ∀ (x15 : Type), ∀ {x16 : Type}, ∀ (x17 : Finset x16), ∀ (x18 : x16 → font.Coef x14 x15), ∀ (x19 : x15), ∀ (x20 : Finite x16), @Eq ℝ (Int.cast (R := ℝ) ((∑ i ∈ x17, x18 i) x19)) (@FMeasure.eval x16
       (@FMeasure.count x16 (@Finset.univ x16 (@Fintype.ofFinite x16 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x16⟩, x20⟩)))) (fun (i : x16) => @ite ℝ (i ∈ x17) (Classical.propDecidable (i ∈ x17)) (Int.cast (R := ℝ) (x18 i x19)) 0)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := tags letters
        let q7 := GermKit.U.standard Type
        let q16 := targets letters
        let q17 := tgt J
        let q22 := coefs k q17
        let q28 := NSA.Arr I q22
        have q36 := @hintCast._proof_1 ℝ Real.instIntCast (dot (Coef.sum S v) j)
        have q66 := fun (q37 : ShelfModel.Stage) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q37) (@Transfer.tr_std q37 Alphabet font) :);
          have q64 := (fun (q38 : ShelfModel.Sample → font.Tag) (q39 : Rep q37 k q38) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _ q38 q42 q39 :); have q62 := (fun (q40 : ShelfModel.Sample → Type)
          (q41 : Rep q37 J q40) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ q40 (@Transfer.Prog.models_empty q37) q41 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ q44 :);
          have q46 := (@Transfer.Prog.models_push q37 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) q17 (fun i => ⟨⟨PUnit.unit, font⟩, q38 i⟩) (fun i => q40 i) q43 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q46 :);
          have q61 := (fun (q48 : Reidx q37) (q49 : (i : ShelfModel.Sample) → font.Coef (q38 (q48.run i)) (q40 (q48.run i))) (q50 : Rep q48.stage (Coef.sum S v) q49) => have q59 := (fun (q51 : Reidx q48.stage)
          (q52 : (i : ShelfModel.Sample) → q40 (q48.run (q51.run i))) (q53 : Rep q51.stage j q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q38 (q48.run (q51.run i)))
          (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx q39 q48) q51) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ (fun i => q40 (q48.run (q51.run i))) q54 (Rep.reidx (Rep.reidx q41 q48) q51) :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q22 _ (Coef.sum S v) _ (fun i => q49 (q51.run i)) q55 (@Rep.reidx _ q22 _ _ q49 q50 q51) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) J _ j _ q52 q56 q53 :); have q58 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q57 (@Transfer.tr_std q51.stage Type ℤ) :); (Transfer.doneBase q51.stage _ q58 :) :); (Transfer.discharge _ _ _ _ _
          (Rep.reidx q41 q48) q59 :) :); (Transfer.discharge _ _ q22 _ _ q47 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type 1) Type) q62 :) :);
          (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q37 _ _ _ _ (@Transfer.Prog.models_push q37 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q37) (@Transfer.tr_std q37 _ _))) q64 :)
        let q84 := HMeasure.count (HFinset.univ I)
        let q85 := opackOn (HFinset.pred (HMeasure.supp q84)) fun i => if i ∈ S then hintCast (α := ℝ) (dot (ieval v i) j) else 0
        have q178 := fun (q1 : ShelfModel.Stage) => have q176 := (fun (q2 : ShelfModel.Sample → font.Tag) (q3 : Rep q1 k q2) => have q174 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) => have q172 := (fun
          (q8 : ShelfModel.Sample → Type) (q9 : Rep q1 I q8) => have q170 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Finset (q8 (q10.run i))) (q12 : Rep q10.stage S q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q7 _ I _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ (fun i => q5 (q10.run i))
          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _
          (fun i => font) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Alphabet font) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _ (fun i => q2 (q10.run i)) q18 (Rep.reidx q3 q10) :);
          have q20 := (@Transfer.Prog.models_push q10.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) q17 (fun i => ⟨⟨PUnit.unit, font⟩, q2 (q10.run i)⟩) (fun i => q5 (q10.run i)) q19 q15 :); have q21 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q22 _ (fun i => font.Coef (q2 (q10.run i)) (q5 (q10.run i))) q13 q21 :); have q24 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q169 := (fun (q25 : Reidx q10.stage) (q26 : (i : ShelfModel.Sample) → q8 (q10.run (q25.run i)) → font.Coef (q2 (q10.run (q25.run i))) (q5 (q10.run (q25.run i))))
          (q27 : Rep q25.stage v q26) => have q167 := (fun (q29 : Reidx q25.stage) (q30 : (i : ShelfModel.Sample) → q5 (q10.run (q25.run (q29.run i)))) (q31 : Rep q29.stage j q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q7 _ I _ (fun i => q8 (q10.run (q25.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx (Rep.reidx q9 q10) q25) q29) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q32 :);
          have q165 := (fun (q34 : Reidx q29.stage) (q35 : ∀ (i : ShelfModel.Sample), Finite (q8 (q10.run (q25.run (q29.run (q34.run i)))))) => have q67 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q25) q29) q34 :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q2 (q10.run (q25.run (q29.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q67 :); have q69 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q6 q10) q25) q29) q34 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ (fun i => q5 (q10.run (q25.run (q29.run (q34.run i))))) q68 q69 :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q9 q10) q25) q29) q34 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q8 (q10.run (q25.run (q29.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q71 :);
          have q73 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) q72 (@Transfer.tr_std q34.stage Alphabet font) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _
          (fun i => q2 (q10.run (q25.run (q29.run (q34.run i))))) q73 q67 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ J _ _
          (@Transfer.Prog.models_empty q34.stage) q69) :); have q76 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q16 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Alphabet) (fun ρ => ρ.2.Tag) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Alphabet) (fixed Alphabet) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q7 Transfer.Prog.empty I) letters) k) q17 (fun i => ⟨⟨⟨PUnit.unit, q8 (q10.run (q25.run (q29.run (q34.run i))))⟩, font⟩, q2 (q10.run (q25.run (q29.run (q34.run i))))⟩) (fun i => q5 (q10.run (q25.run (q29.run
          (q34.run i))))) q74 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.1.2) (HFinset I) _ S _ (fun i => q11 (q25.run (q29.run (q34.run i)))) q76 (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _
          (@Rep.reidx _ _ _ S q11 q12 q25) q29) q34) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2) q28 _ v _ (fun i => q26 (q29.run (q34.run i))) q77 (@Rep.reidx _ q28 _ v _
          (@Rep.reidx _ q28 _ v q26 q27 q29) q34) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@Coef.sum._proof_1 letters q17 I k S v) _ q78 :); have q80 := (@Transfer.Prog.models_push q34.stage
          ((_ : (_ : PUnit.{1}) × font.Tag) × Type) (fun ρ => font.Coef ρ.1.2 ρ.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × font.Tag) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => font.Tag) q4 Transfer.Prog.empty k) J)
          (Coef.sum S v) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q25.run (q29.run (q34.run i))))⟩, q5 (q10.run (q25.run (q29.run (q34.run i))))⟩) (fun i => ∑ i_1 ∈ q11 (q25.run (q29.run (q34.run i))), q26 (q29.run (q34.run i)) i_1) q70 q79 :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q30 (q34.run i)) q80 (Rep.reidx q31 q34) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q66) _ q81 :);
          have q83 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (dot (Coef.sum S v) j) _ (fun i => (∑ i_1 ∈ q11 (q25.run (q29.run (q34.run i))), q26 (q29.run (q34.run i)) i_1) (q30 (q34.run i)))
          (@Transfer.Prog.models_empty q34.stage) q82 :); have q86 := (@Transfer.Prog.models_assumeProof q34.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty I) this
          (fun i => ⟨PUnit.unit, q8 (q10.run (q25.run (q29.run (q34.run i))))⟩) q35 q72 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ this) _ q86 :); have q88 := (@Transfer.Prog.models_push q34.stage
          ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q8 (q10.run (q25.run (q29.run (q34.run i))))⟩) (fun
          (i : ShelfModel.Sample) => @Finset.univ (q8 (q10.run (q25.run (q29.run (q34.run i))))) (Fintype.ofFinite (q8 (q10.run (q25.run (q29.run (q34.run i))))))) q72 q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q88 :); have q90 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q7 Transfer.Prog.empty I) q84 (fun i => ⟨PUnit.unit, q8 (q10.run (q25.run (q29.run (q34.run i))))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q8 (q10.run (q25.run (q29.run (q34.run i))))) (@Finset.univ (q8 (q10.run
          (q25.run (q29.run (q34.run i))))) (Fintype.ofFinite (q8 (q10.run (q25.run (q29.run (q34.run i)))))))) q72 q89 :);
          have q155 : (∀ (q91 : NSA.Obj.El I), ∀ (q92 : Reidx q34.stage), ∀ (q93 : (i : ShelfModel.Sample) → q8 (q10.run (q25.run (q29.run (q34.run (q92.run i)))))), (Rep q92.stage q91 q93) → @Rep q92.stage (fixed ℝ) (fun
            (i : ShelfModel.Sample) => (@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type)
            fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10
            (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25
            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))
            (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))))) (nat_lit 0) (@Zero.toOfNat0
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25
            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))))) Real.instZero))).1.1.1.2) (if q91 ∈ S then hintCast (α := ℝ) (dot
            (ieval v q91) j) else 0) (fun (i : ShelfModel.Sample) => @ite ((@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem
            (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25
            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))
            (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))))) (nat_lit 0) (@Zero.toOfNat0
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25
            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))))) Real.instZero))).1.1.1.2) ((@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) =>
            Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))
            (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))
            (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i)))
            (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))))) (nat_lit 0) (@Zero.toOfNat0 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type)
            fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem
            (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25
            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))))) Real.instZero))).1.1.2) (@Classical.propDecidable ((@Sigma.mk (@Sigma (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))
            (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i)))
            (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem
            (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25
            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))))) (nat_lit 0) (@Zero.toOfNat0 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type)
            (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))
            (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))))) Real.instZero))).1.1.2)) ((@Sigma.mk (@Sigma
            (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (fun
            (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25
            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))
            (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))))) (nat_lit 0) (@Zero.toOfNat0
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25
            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))))) Real.instZero))).1.2) ((@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) =>
            Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))
            (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))
            (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i)))
            (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))))) (nat_lit 0) (@Zero.toOfNat0 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type)
            fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit Real) (@Membership.mem
            (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (@SetLike.instMembership (Finset (q8 (@Reidx.run q1 q10 (@Reidx.run
            (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))) (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))) (@Finset.instSetLike (q8 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q25
            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34) q92 i)))))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))) (q93 i))) (@Int.cast Real Real.instIntCast (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q25) q29 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))) (q93 i) (q30 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q10) q25) q29) q34 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q25) q29) q34) q92 i))))))))) Real.instZero))).2))) := (fun (q91 : NSA.Obj.El I) (q92 : Reidx q34.stage)
          (q93 : (i : ShelfModel.Sample) → q8 (q10.run (q25.run (q29.run (q34.run (q92.run i)))))) (q94 : Rep q92.stage q91 q93) => let q95 := (dot (ieval v q91) j :); let q96 := (hintCast (α := ℝ) q95 :); have q97 := (@ite_internal
          (fixed ℝ) (q91 ∈ S) (Classical.propDecidable (q91 ∈ S)) q96 0 :); have q98 := (@icond._proof_1 (fixed ℝ) (truthData (q91 ∈ S)) q96 0 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ)
          (@Transfer.Prog.models_empty q92.stage) (@Transfer.tr_std q92.stage Type ℝ) :); have q100 := (Rep.reidx (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S q11 q12 q25) q29) q34) q92 :);
          have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q8 (q10.run (q25.run (q29.run (q34.run (q92.run i)))))) (@Transfer.Prog.models_empty q92.stage) (@Rep.reidx _ q7 _ I _ q71 q92) :);
          have q102 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ S _ (fun i => q11 (q25.run (q29.run (q34.run (q92.run i))))) q101 q100 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) I _ q91 _ q93 q102 q94 :); have q104 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (q91 ∈ S)) _ (fun i => q93 i ∈ q11
          (q25.run (q29.run (q34.run (q92.run i))))) q99 (Transfer.rep_truthData _ _ q104) :); have q135 := (fun (q106 : ShelfModel.Stage) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _
          (fun i => font) (@Transfer.Prog.models_empty q106) (@Transfer.tr_std q106 Alphabet font) :); have q133 := (fun (q107 : ShelfModel.Sample → font.Tag) (q108 : Rep q106 k q107) => have q112 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.2.Tag) q4 _ k _ q107 q111 q108 :); have q131 := (fun (q109 : ShelfModel.Sample → Type) (q110 : Rep q106 J q109) => have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ q109
          (@Transfer.Prog.models_empty q106) q110 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ q113 :); have q115 := (@Transfer.Prog.models_push q106 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ =>
          ρ.1.2.Target) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) q17 (fun i =>
          ⟨⟨PUnit.unit, font⟩, q107 i⟩) (fun i => q109 i) q112 q114 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q115 :); have q130 := (fun (q117 : Reidx q106)
          (q118 : (i : ShelfModel.Sample) → font.Coef (q107 (q117.run i)) (q109 (q117.run i))) (q119 : Rep q117.stage (ieval v q91) q118) => have q128 := (fun (q120 : Reidx q117.stage) (q121 : (i : ShelfModel.Sample) → q109 (q117.run
          (q120.run i))) (q122 : Rep q120.stage j q121) => have q123 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q107 (q117.run (q120.run i))) (@Transfer.Prog.models_empty q120.stage) (Rep.reidx
          (Rep.reidx q108 q117) q120) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ (fun i => q109 (q117.run (q120.run i))) q123 (Rep.reidx (Rep.reidx q110 q117) q120) :); have q125 := (Transfer.Prog.models_push _
          (fun ρ => font.Coef ρ.1.2 ρ.2) q22 _ (ieval v q91) _ (fun i => q118 (q120.run i)) q124 (@Rep.reidx _ q22 _ _ q118 q119 q120) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ q121 q125 q122 :);
          have q127 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q126 (@Transfer.tr_std q120.stage Type ℤ) :); (Transfer.doneBase q120.stage _ q127 :) :); (Transfer.discharge _ _ _ _ _
          (Rep.reidx q110 q117) q128 :) :); (Transfer.discharge _ _ q22 _ _ q116 q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 (Type 1) Type) q131 :) :); (Transfer.dischargeFixed _ _ q4 _ _
          (@Transfer.Prog.rep_readType q106 _ _ _ _ (@Transfer.Prog.models_push q106 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q106) (@Transfer.tr_std q106 _ _))) q133 :) :); have q136 := (Transfer.Prog.models_push _ (fun ρ =>
          Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q92.stage) (@Transfer.tr_std q92.stage Alphabet font) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _ (fun i => q2
          (q10.run (q25.run (q29.run (q34.run (q92.run i)))))) q136 (@Rep.reidx _ q4 _ k _ q67 q92) :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ J _ _
          (@Transfer.Prog.models_empty q92.stage) (@Rep.reidx _ q7 _ J _ q69 q92)) :); have q139 := (@Transfer.Prog.models_push q92.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q16 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) q17 (fun i => ⟨⟨PUnit.unit, font⟩, q2 (q10.run (q25.run (q29.run (q34.run
          (q92.run i)))))⟩) (fun i => q5 (q10.run (q25.run (q29.run (q34.run (q92.run i)))))) q137 q138 :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q139 :); have q141 := (Transfer.Prog.models_push _
          (fun ρ => Type) q7 _ q22 _ (fun i => font.Coef (q2 (q10.run (q25.run (q29.run (q34.run (q92.run i)))))) (q5 (q10.run (q25.run (q29.run (q34.run (q92.run i))))))) q101 q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q28 _ v _ (fun i => q26 (q29.run (q34.run (q92.run i)))) q141 (@Rep.reidx _ q28 _ v _ (@Rep.reidx _ q28 _ v _ (@Rep.reidx _ q28 _ v q26 q27 q29) q34) q92) :); have q143 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) I _ q91 _ q93 q142 q94 :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q22 v q91) _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q2 (q10.run (q25.run
          (q29.run (q34.run (q92.run i)))))) (@Transfer.Prog.models_empty q92.stage) (@Rep.reidx _ q4 _ k _ q67 q92) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ (fun i => q5 (q10.run (q25.run (q29.run (q34.run
          (q92.run i)))))) q145 (Rep.reidx q69 q92) :); have q147 := (@Transfer.Prog.models_push q92.stage ((_ : (_ : PUnit.{1}) × font.Tag) × Type) (fun ρ => font.Coef ρ.1.2 ρ.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × font.Tag)
          (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => font.Tag) q4 Transfer.Prog.empty k) J) (ieval v q91) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q25.run (q29.run (q34.run (q92.run i)))))⟩, q5 (q10.run (q25.run (q29.run
          (q34.run (q92.run i)))))⟩) (fun i => q26 (q29.run (q34.run (q92.run i))) (q93 i)) q146 q144 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q30 (q34.run (q92.run i))) q147 (@Rep.reidx _ J _ j _
          (Rep.reidx q31 q34) q92) :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q135) _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q95 _ (fun i => q26 (q29.run (q34.run
          (q92.run i))) (q93 i) (q30 (q34.run (q92.run i)))) (@Transfer.Prog.models_empty q92.stage) q149 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q95) _ q150 :);
          have q152 := (@Transfer.Prog.models_push q92.stage ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun ρ => ρ.1.2) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q7 Transfer.Prog.empty (fixed ℝ)) (truthData (q91 ∈ S))) q96 (fun i => ⟨⟨PUnit.unit, ℝ⟩, q93 i ∈ q11 (q25.run (q29.run (q34.run (q92.run i))))⟩) (fun i => Int.cast (R := ℝ) (q26 (q29.run (q34.run (q92.run i))) (q93 i) (q30
          (q34.run (q92.run i))))) q105 q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℝ) _ 0 _ (fun i => 0) q152 (@Transfer.tr_std q92.stage ℝ 0) :); (Transfer.rep_rewrite _ _ _ q97 _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q98 _ q153) :) :); have q156 := (opackOn_rep _ _ (fun i => if i ∈ S then hintCast (α := ℝ) (dot (ieval v i) j) else 0) _ _ (fun (i : ShelfModel.Sample) => fun (x78 : q8 (q10.run (q25.run (q29.run
          (q34.run i))))) => @ite ℝ (x78 ∈ q11 (q25.run (q29.run (q34.run i)))) (Classical.propDecidable (x78 ∈ q11 (q25.run (q29.run (q34.run i))))) (Int.cast (R := ℝ) (q26 (q29.run (q34.run i)) x78 (q30 (q34.run i)))) 0) q71
          (@Transfer.tr_std q34.stage Type ℝ) q155 (HFinset.pred (HMeasure.supp q84)) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (NSA.Arr I (fixed ℝ)) _ q85 _ (fun (i : ShelfModel.Sample) => fun (x78 : q8 (q10.run
          (q25.run (q29.run (q34.run i))))) => @ite ℝ (x78 ∈ q11 (q25.run (q29.run (q34.run i)))) (Classical.propDecidable (x78 ∈ q11 (q25.run (q29.run (q34.run i))))) (Int.cast (R := ℝ) (q26 (q29.run (q34.run i)) x78 (q30
          (q34.run i)))) 0) q90 q156 :); have q158 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I q84 q85) _ q157 :); have q159 := (Transfer.tr_eq _ _ (hintCast (α := ℝ) (dot (Coef.sum S v) j)) (hsum fun i =>
          if i ∈ S then hintCast (α := ℝ) (dot (ieval v i) j) else 0) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q83) q158 :);
          have q163 : (∀ (q160 : ShelfModel.Sample), @Eq ℝ (Int.cast (R := ℝ) ((∑ i ∈ q11 (q25.run (q29.run (q34.run q160))), q26 (q29.run (q34.run q160)) i) (q30 (q34.run q160)))) (@FMeasure.eval (q8 (q10.run (q25.run (q29.run
            (q34.run q160))))) (@FMeasure.count (q8 (q10.run (q25.run (q29.run (q34.run q160))))) (@Finset.univ (q8 (q10.run (q25.run (q29.run (q34.run q160))))) (Fintype.ofFinite (q8 (q10.run (q25.run (q29.run (q34.run q160)))))))) (fun
            (i : q8 (q10.run (q25.run (q29.run (q34.run q160))))) => @ite ℝ (i ∈ q11 (q25.run (q29.run (q34.run q160)))) (Classical.propDecidable (i ∈ q11 (q25.run (q29.run (q34.run q160))))) (Int.cast (R := ℝ) (q26 (q29.run
            (q34.run q160)) i (q30 (q34.run q160)))) 0))) := (fun (q160 : ShelfModel.Sample) => let q161 := (q25.run (q29.run (q34.run q160)) :); (@q0 (q2 (q10.run q161)) (q5 (q10.run q161)) _ (q11 q161) (q26 (q29.run (q34.run q160))) (q30
          (q34.run q160)) (q35 q160) :) :); (Transfer.doneBase q34.stage _ (Transfer.finish _ _ q159 q163) :) :); (Transfer.dischargeProof _ _ _ this _ (Transfer.tr_fact (IsHFinite I) _ q33) q165 :) :); (Transfer.discharge _ _ _ _ _
          (Rep.reidx (Rep.reidx q6 q10) q25) q167 :) :); (Transfer.discharge _ _ q28 _ _ q24 q169 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ q7 _ I _ q8 (@Transfer.Prog.models_empty q1) q9)) q170 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
          (Type 1) Type) q174 :) :); (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q176 :)
        exact Transfer.doneClose _ _ q178); rename_i qc0; clear k I qc0 S J v hv j this; intro k J I S v j this)
    simp
    rw [Finset.sum_apply,Int.cast_sum]
    refine Eq.trans ?_ (Finset.sum_subset (s₁ := S) ?_ ?_)
    · exact Finset.sum_congr rfl fun i h => (if_pos h).symm
    · let := Fintype.ofFinite I
      exact Finset.subset_univ _
    · exact fun i _ h => if_neg h
  rw [e]; refine heval_mod _ (by exact fun I_1 => plot_fun fun J_1 r x a => plot_ite (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push
                                   ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                   (GermKit.U.standard Type) Transfer.Prog.empty I) S) J_1) ‹Plot x›)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
                                   (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × font.Tag) × Type) × font.Coef ρ.1.2 ρ.2) × ρ.1.2) (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                                   ((ρ : (_ : (_ : PUnit.{1}) × font.Tag) × Type) × font.Coef ρ.1.2 ρ.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × font.Tag) × Type) (fun ρ => font.Coef ρ.1.2 ρ.2) (legal_auto
                                   (Transfer.Prog.push ((_ : PUnit.{1}) × font.Tag) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => font.Tag) (tags letters) Transfer.Prog.empty k) J) J_1) (Plot.app
                                   (legal_ieval_const v J_1) ‹Plot x›)) (legal_auto j J_1))))) (legal_auto 0 J_1)) (fun i _ => ?_)
  split; exact small_dot.mp (hv i) j
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
   have q6 := fun (q1 : ¬Scale.Mod D 0) => Tropic.Step.cmp_z q3 (Scale.v D) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
   exact Classical.byContradiction q6)

/-- Valid sensors and moderate coefficients. -/
def budget : Budget D letters where
  source _ := True
  sense := Valid p
  pool := jars D
  closed := small_sum

def mv {I J : Type} (A : I → J → ℤ) : (J → ℤ) →+ (I → ℤ) :=
  if h : Finite J then
    letI := h; letI := Fintype.ofFinite J
    { toFun := fun v i => ∑ j, A i j * v j
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib] }
  else 0

def mapRaw (A : I ⟶ᵢ J ⟶ᵢ ℤˢ) : WireMap (tgt J) (tgt I) :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2) → ℤ)) (fun ρ => font.Tag → ((delta% (delta% ρ.1).2) → ℤ) →+ (delta% (delta% (delta% ρ.1).1).2) → ℤ) (fun ρ x => mv (delta% ρ.2))
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) → (delta% ρ.2) → ℤ) (NSA.Arr I (NSA.Arr J (fixed ℤ))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) A) (maps (tgt J) (tgt I)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q28 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q7 (@Transfer.tr_std q1 Type ℤ) :); have q9 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NSA.Arr J (fixed ℤ)) _ (fun i => q4 i → ℤ) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q10 :); have q26 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → q4 (q12.run i) → ℤ) (q14 : Rep q12.stage A q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ I _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q4
         (q12.run i)) q15 (Rep.reidx q5 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 → ℤ) (NSA.Arr I (NSA.Arr J (fixed ℤ))) _ A _ q13 q16 q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
         (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage Alphabet font) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i =>
         q4 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q5 q12) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ q19 :); have q21 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Alphabet)
         (fun ρ => ρ.2.Target) (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt J) (fun i => ⟨PUnit.unit, font⟩) (fun i => q4 (q12.run i)) q18 q20 :);
         have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q15 :); have q23 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Target) (targets letters)
         (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt J)) (tgt I) (fun i =>
         ⟨⟨PUnit.unit, font⟩, q4 (q12.run i)⟩) (fun i => q2 (q12.run i)) q21 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) _ _ q23 :); have q25 := (@Transfer.Prog.fits q12.stage
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ℤ)) (fun ρ => font.Tag → (ρ.1.2 → ℤ) →+ ρ.1.1.2 → ℤ) (fun ρ x => mv ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → ℤ) (NSA.Arr I
         (NSA.Arr J (fixed ℤ))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) A) (maps (tgt J)
         (tgt I)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run i)⟩, q4 (q12.run i)⟩, q13 i⟩) q17 q24 :); (Transfer.doneBase q12.stage _ q25 :) :); (Transfer.discharge _ _ (NSA.Arr I (NSA.Arr J (fixed ℤ))) _ _ q11 q26 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
       exact Transfer.doneClose _ _ q32))

/-- Act on coefficients by a Little matrix (postcompose the output). -/
def route [D.Small I] [D.Small J] (A : D.MatZ I J) := mapRaw A.raw

lemma legal_route : Legal (@route D) := by unfold route; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Transfer.Prog.plot_read
                                             ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ℤ)) (fun ρ => font.Tag → (ρ.1.2 → ℤ) →+ ρ.1.1.2 → ℤ) (fun ρ x => mv ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
  (fun ρ => ρ.1.2 → ρ.2 → ℤ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app
  (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_raw J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app
  (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 i)))) (plot_proof fun i => x_3 (ieval r_3 i))) ‹Plot x_4›))

lemma mv_real [HFinite J] (A : I ⟶ᵢ J ⟶ᵢ ℤˢ) (v : Coef k (tgt J)) (i) :
    (dot ((mapRaw A).mapCoef v) i : ℝˢ) =
      hsum (fun j => (A i j : ℝˢ) * (dot v j : ℝˢ)) := by
  (suffices q0 : ∀ {x8 : font.Tag}, ∀ {x9 : Type}, ∀ {x10 : Type}, ∀ (x11 : x9 → x10 → ℤ), ∀ (x12 : font.Coef x8 x10), ∀ (x13 : x9), ∀ [x14 : Finite x10], @Eq ℝ (@Int.cast ℝ _ (@DFunLike.coe (font.Coef x8 x10 →+ font.Coef x8 x9)
     (font.Coef x8 x10) (fun x => font.Coef x8 x9) _ ((fun x => mv x11) x8) x12 x13)) (@FMeasure.eval x10 (@FMeasure.count x10 (@Finset.univ x10 (@Fintype.ofFinite x10 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x10⟩, x14⟩)))) (fun j => Int.cast
     (x11 x13 j) * Int.cast (x12 j))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := tags letters
      let q7 := GermKit.U.standard Type
      let q14 := NSA.Arr J (fixed ℤ)
      let q20 := NSA.Arr I q14
      let q23 := fixed Alphabet
      let q26 := targets letters
      let q27 := Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q23 Transfer.Prog.empty letters
      let q28 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q4 q27 k
      let q29 := tgt J
      let q35 := coefs k q29
      let q43 := tgt I
      let q44 := WireMap.mapCoef (mapRaw A) v
      let q45 := dot q44 i
      have q76 := fun (q47 : ShelfModel.Stage) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q23 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q47) (@Transfer.tr_std q47 Alphabet font) :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Tag) _ _ q48 :); have q75 := (fun (q50 : ShelfModel.Sample → font.Tag) (q51 : Rep q47 k q50) => have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Tag) q4 _ k _ q50 q48 q51 :); have q73 := (fun (q52 : ShelfModel.Sample → Type) (q53 : Rep q47 I q52) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ q52 (@Transfer.Prog.models_empty q47) q53 :);
        have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q55 :); have q57 := (@Transfer.Prog.models_push.{2, 1} q47 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q26 q28 q43 (fun i =>
        ⟨⟨PUnit.unit, font⟩, q50 i⟩) (fun i => q52 i) q54 q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q57 :); have q72 := (fun (q59 : Reidx q47) (q60 : (i : ShelfModel.Sample) → font.Coef (q50
        (q59.run i)) (q52 (q59.run i))) (q61 : Rep q59.stage q44 q60) => have q70 := (fun (q62 : Reidx q59.stage) (q63 : (i : ShelfModel.Sample) → q52 (q59.run (q62.run i))) (q64 : Rep q62.stage i q63) =>
        have q65 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q50 (q59.run (q62.run i))) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx (Rep.reidx q51 q59) q62) :); have q66 := (Transfer.Prog.models_push _
        (fun ρ => Type) q7 _ I _ (fun i => q52 (q59.run (q62.run i))) q65 (Rep.reidx (Rep.reidx q53 q59) q62) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) (coefs k q43) _ q44 _ (fun i => q60 (q62.run i)) q66
        (@Rep.reidx _ _ _ q44 q60 q61 q62) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q63 q67 q64 :); have q69 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q68
        (@Transfer.tr_std q62.stage Type ℤ) :); (Transfer.doneBase q62.stage _ q69 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q53 q59) q70 :) :); (Transfer.discharge _ _ (coefs k q43) _ _ q58 q72 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 1) Type) q73 :) :); (Transfer.dischargeFixed _ _ q4 _ _ q49 q75 :)
      have q81 := @WireMap.mapCoef._proof_1 letters q29 q43 k (mapRaw A) v
      let q87 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q26 q28 q29
      have q119 := fun (q89 : ShelfModel.Stage) => have q117 := (fun (q90 : ShelfModel.Sample → Type) (q91 : Rep q89 I q90) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ q90 (@Transfer.Prog.models_empty q89) q91 :);
        have q115 := (fun (q92 : ShelfModel.Sample → Type) (q93 : Rep q89 J q92) => have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ q92 (@Transfer.Prog.models_empty q89) q93 :); have q96 := (Transfer.Prog.models_push _
        (fun ρ => Type) q7 _ (fixed ℤ) _ (fun i => ℤ) q95 (@Transfer.tr_std q89 Type ℤ) :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q14 _
        (fun i => q92 i → ℤ) q94 q97 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q98 :); have q114 := (fun (q100 : Reidx q89) (q101 : (i : ShelfModel.Sample) → q90 (q100.run i) → q92 (q100.run i) → ℤ)
        (q102 : Rep q100.stage A q101) => have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q90 (q100.run i)) (@Transfer.Prog.models_empty q100.stage) (Rep.reidx q91 q100) :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ (fun i => q92 (q100.run i)) q103 (Rep.reidx q93 q100) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 → ℤ) q20 _ A _ q101 q104 q102 :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q23 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q100.stage) (@Transfer.tr_std q100.stage Alphabet font) :); have q107 := (Transfer.Prog.models_push _
        (fun ρ => Type) q7 _ J _ (fun i => q92 (q100.run i)) (@Transfer.Prog.models_empty q100.stage) (Rep.reidx q93 q100) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ q107 :);
        have q109 := (@Transfer.Prog.models_push q100.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q26 q27 q29 (fun i => ⟨PUnit.unit, font⟩) (fun i => q92 (q100.run i)) q106 q108 :);
        have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q103 :); have q111 := (@Transfer.Prog.models_push q100.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Target) q26 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q26 q27 q29) q43 (fun i => ⟨⟨PUnit.unit, font⟩, q92 (q100.run i)⟩) (fun i => q90 (q100.run i)) q109 q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) _ _ q111 :); have q113 := (@Transfer.Prog.fits q100.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ℤ)) (fun ρ => font.Tag → (ρ.1.2 → ℤ) →+ ρ.1.1.2 → ℤ) (fun ρ x => mv ρ.2)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → ℤ) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty I) J) A)
        (maps q29 q43) (fun i => ⟨⟨⟨PUnit.unit, q90 (q100.run i)⟩, q92 (q100.run i)⟩, q101 i⟩) q105 q112 :); (Transfer.doneBase q100.stage _ q113 :) :); (Transfer.discharge _ _ q20 _ _ q99 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q89 (Type 1) Type) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q89 (Type 1) Type) q117 :)
      let q133 := HMeasure.count (HFinset.univ J)
      let q134 : (NSA.Obj.El (NSA.Arr J (fixed ℝ))) := opackOn (HFinset.pred (HMeasure.supp q133)) fun j => hintCast (ieval (ieval A i) j) * hintCast (dot v j)
      let q135 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty J
      have q223 := fun (q1 : ShelfModel.Stage) => have q221 := (fun (q2 : ShelfModel.Sample → font.Tag) (q3 : Rep q1 k q2) => have q219 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) q7 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q217 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q1 J q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ q8
        (@Transfer.Prog.models_empty q1) q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℤ) _ (fun i => ℤ) q11 (@Transfer.tr_std q1 Type ℤ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q14 _ (fun i => q8 i → ℤ) q10 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q216 := (fun
        (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → q5 (q17.run i) → q8 (q17.run i) → ℤ) (q19 : Rep q17.stage A q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ (fun i => q8 (q17.run i))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q9 q17) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q23 _ letters _ (fun i => font)
        (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage Alphabet font) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _ (fun i => q2 (q17.run i)) q24 (Rep.reidx q3 q17) :);
        have q30 := (@Transfer.Prog.models_push q17.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q26 q28 q29 (fun i => ⟨⟨PUnit.unit, font⟩, q2 (q17.run i)⟩) (fun i => q8 (q17.run i)) q25 q22 :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q30 :); have q215 := (fun (q32 : Reidx q17.stage) (q33 : (i : ShelfModel.Sample) → font.Coef (q2 (q17.run (q32.run i))) (q8 (q17.run (q32.run i))))
        (q34 : Rep q32.stage v q33) => have q213 := (fun (q36 : Reidx q32.stage) (q37 : (i : ShelfModel.Sample) → q5 (q17.run (q32.run (q36.run i)))) (q38 : Rep q36.stage i q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q7 _ J _ (fun i => q8 (q17.run (q32.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q32) q36) :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q39 :);
        have q211 := (fun (q41 : Reidx q36.stage) (q42 : ∀ (i : ShelfModel.Sample), Finite (q8 (q17.run (q32.run (q36.run (q41.run i)))))) => let q46 := (q41.stage :); have q77 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q17) q32) q36) q41 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q2 (q17.run (q32.run (q36.run (q41.run i))))) (@Transfer.Prog.models_empty q46) q77 :); have q79 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q32) q36) q41 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q5 (q17.run (q32.run (q36.run (q41.run i))))) q78 q79 :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q23 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q46) (@Transfer.tr_std q46 Alphabet font) :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Tag) q4 _ k _ (fun i => q2 (q17.run (q32.run (q36.run (q41.run i))))) q82 q77 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ (@Transfer.Prog.models_push q46 (PUnit.{1}) _ q7 _ J _ _
        (@Transfer.Prog.models_empty q46) (@Rep.reidx _ q7 _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q32) q36) q41)) :); have q85 := (@Transfer.Prog.models_push q46 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ =>
        ρ.1.2.Target) q26 q28 q29 (fun i => ⟨⟨PUnit.unit, font⟩, q2 (q17.run (q32.run (q36.run (q41.run i))))⟩) (fun i => q8 (q17.run (q32.run (q36.run (q41.run i))))) q83 q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
        (tgt._proof_1 I) _ (@Transfer.Prog.models_push q46 (PUnit.{1}) _ q7 _ I _ _ (@Transfer.Prog.models_empty q46) q79) :); have q88 := (@Transfer.Prog.models_push q46 ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) × ρ.1.2.Target)
        (fun ρ => ρ.1.1.2.Target) q26 q87 q43 (fun i => ⟨⟨⟨PUnit.unit, font⟩, q2 (q17.run (q32.run (q36.run (q41.run i))))⟩, q8 (q17.run (q32.run (q36.run (q41.run i))))⟩) (fun i => q5 (q17.run (q32.run (q36.run (q41.run i))))) q85 q86 :);
        have q120 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q32) q36) q41 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q5 (q17.run (q32.run (q36.run (q41.run i)))))
        (@Transfer.Prog.models_empty q46) q79 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ (fun i => q8 (q17.run (q32.run (q36.run (q41.run i))))) q121 q120 :); have q123 := (Rep.reidx (@Rep.reidx _ q20 _ A _
        (@Rep.reidx _ q20 _ A q18 q19 q32) q36) q41 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 → ℤ) q20 _ A _ (fun i => q18 (q32.run (q36.run (q41.run i)))) q122 q123 :);
        have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q119) _ q124 :); have q126 := (@Transfer.Prog.models_push q46 ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) × ρ.1.2.Target) × ρ.1.1.2.Target) (fun ρ =>
        Alphabet.WireMap ρ.1.1.1.2 ρ.1.2 ρ.2) (maps q29 q43) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) × ρ.1.2.Target) (fun ρ => ρ.1.1.2.Target) q26 q87 q43) (mapRaw A) (fun i => ⟨⟨⟨⟨PUnit.unit, font⟩, q2
        (q17.run (q32.run (q36.run (q41.run i))))⟩, q8 (q17.run (q32.run (q36.run (q41.run i))))⟩, q5 (q17.run (q32.run (q36.run (q41.run i))))⟩) (fun i x => mv (q18 (q32.run (q36.run (q41.run i))))) q88 q125 :);
        have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2.Coef ρ.1.1.1.2 ρ.1.1.2) q35 _ v _ (fun i => q33 (q36.run (q41.run i))) q126 (@Rep.reidx _ q35 _ v _ (@Rep.reidx _ q35 _ v q33 q34 q36) q41) :);
        have q128 := (@Transfer.Prog.models_push q46 ((_ : (_ : PUnit.{1}) × font.Tag) × Type) (fun ρ => font.Coef ρ.1.2 ρ.2) (coefs k q43) (Transfer.Prog.push ((_ : PUnit.{1}) × font.Tag) (fun ρ => Type) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => font.Tag) q4 Transfer.Prog.empty k) I) q44 (fun i => ⟨⟨PUnit.unit, q2 (q17.run (q32.run (q36.run (q41.run i))))⟩, q5 (q17.run (q32.run (q36.run (q41.run i))))⟩) (fun i => DFunLike.coe (mv (q18
        (q32.run (q36.run (q41.run i))))) (q33 (q36.run (q41.run i)))) q80 (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q127) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q37 (q41.run i)) q128
        (Rep.reidx q38 q41) :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q76) _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q45 _ (fun i => DFunLike.coe (mv (q18 (q32.run
        (q36.run (q41.run i))))) (q33 (q36.run (q41.run i))) (q37 (q41.run i))) (@Transfer.Prog.models_empty q46) q130 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q45) _ q131 :);
        have q136 := (@Transfer.Prog.models_assumeProof q46 ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q135 qi1 (fun i => ⟨PUnit.unit, q8 (q17.run (q32.run (q36.run (q41.run i))))⟩) q42 (@Transfer.Prog.models_push q46
        (PUnit.{1}) _ q7 _ J _ _ (@Transfer.Prog.models_empty q46) q120) :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _
        (fun i => q8 (q17.run (q32.run (q36.run (q41.run i))))) (@Transfer.Prog.models_empty q46) q120 :); have q139 := (@Transfer.Prog.models_push q46 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset J) q135 (HFinset.univ J)
        (fun i => ⟨PUnit.unit, q8 (q17.run (q32.run (q36.run (q41.run i))))⟩) (fun (x88 : ShelfModel.Sample) => @Finset.univ (q8 (q17.run (q32.run (q36.run (q41.run x88))))) (Fintype.ofFinite (q8 (q17.run (q32.run (q36.run
        (q41.run x88))))))) q138 q137 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 J (HFinset.univ J)) _ q139 :); have q141 := (@Transfer.Prog.models_push q46 ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2)
        (HMeasure J) q135 q133 (fun i => ⟨PUnit.unit, q8 (q17.run (q32.run (q36.run (q41.run i))))⟩) (fun (x90 : ShelfModel.Sample) => @FMeasure.count (q8 (q17.run (q32.run (q36.run (q41.run x90))))) (@Finset.univ (q8 (q17.run (q32.run
        (q36.run (q41.run x90))))) (Fintype.ofFinite (q8 (q17.run (q32.run (q36.run (q41.run x90)))))))) q138 q140 :); have q201 := (fun (q142 : NSA.Obj.El J) (q143 : Reidx q46) (q144 : (i : ShelfModel.Sample) → q8 (q17.run (q32.run
        (q36.run (q41.run (q143.run i)))))) (q145 : Rep q143.stage q142 q144) => let q146 := (ieval (ieval A i) q142 :); have q147 := (@instMulHy._proof_1 ℝ Real.instMul (hintCast q146) (hintCast (dot v q142)) :);
        have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ (fun i => q8 (q17.run (q32.run (q36.run (q41.run (q143.run i)))))) (@Transfer.Prog.models_empty q143.stage) (@Rep.reidx q46 q7 _ J _ q120 q143) :);
        have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℤ) _ (fun i => ℤ) q148 (@Transfer.tr_std q143.stage Type ℤ) :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q149 :);
        have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q5 (q17.run (q32.run (q36.run (q41.run (q143.run i)))))) (@Transfer.Prog.models_empty q143.stage) (@Rep.reidx q46 q7 _ I _ q79 q143) :);
        have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q14 _ (fun i => q8 (q17.run (q32.run (q36.run (q41.run (q143.run i))))) → ℤ) q151 q150 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q20 _ A _
        (fun i => q18 (q32.run (q36.run (q41.run (q143.run i))))) q152 (@Rep.reidx q46 q20 _ A _ q123 q143) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q37 (q41.run (q143.run i))) q153
        (@Rep.reidx q46 I _ i _ (Rep.reidx q38 q41) q143) :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q14 A i) _ q154 :); have q156 := (@Transfer.Prog.models_push q143.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 q135 (fixed ℤ)) (ieval A i) (fun i => ⟨⟨PUnit.unit, q8 (q17.run (q32.run (q36.run (q41.run (q143.run i)))))⟩, ℤ⟩) (fun i => q18 (q32.run
        (q36.run (q41.run (q143.run i)))) (q37 (q41.run (q143.run i)))) q149 q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q142 _ q144 q156 q145 :); have q158 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 J (fixed ℤ) (ieval A i) q142) _ q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q146 _ (fun i => q18 (q32.run (q36.run (q41.run (q143.run i)))) (q37 (q41.run (q143.run i))) (q144 i))
        (@Transfer.Prog.models_empty q143.stage) q158 :); have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q146) _ q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (hintCast q146) _ (fun i => Int.cast (q18 (q32.run (q36.run (q41.run (q143.run i)))) (q37 (q41.run (q143.run i))) (q144 i))) (@Transfer.Prog.models_empty q143.stage) q160 :); have q162 := (@hintCast._proof_1 ℝ Real.instIntCast
        (dot v q142) :); have q192 := (fun (q163 : ShelfModel.Stage) => have q164 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q23 _ letters _ (fun i => font) (@Transfer.Prog.models_empty q163)
        (@Transfer.tr_std q163 Alphabet font) :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Tag) _ _ q164 :); have q191 := (fun (q166 : ShelfModel.Sample → font.Tag) (q167 : Rep q163 k q166) =>
        have q170 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q4 _ k _ q166 q164 q167 :); have q189 := (fun (q168 : ShelfModel.Sample → Type) (q169 : Rep q163 J q168) => have q171 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q7 _ J _ q168 (@Transfer.Prog.models_empty q163) q169 :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ q171 :); have q173 := (@Transfer.Prog.models_push.{2, 1} q163
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q26 q28 q29 (fun i => ⟨⟨PUnit.unit, font⟩, q166 i⟩) (fun i => q168 i) q170 q172 :); have q174 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q173 :); have q188 := (fun (q175 : Reidx q163) (q176 : (i : ShelfModel.Sample) → font.Coef (q166 (q175.run i)) (q168 (q175.run i))) (q177 : Rep q175.stage v q176) => have q186 := (fun
        (q178 : Reidx q175.stage) (q179 : (i : ShelfModel.Sample) → q168 (q175.run (q178.run i))) (q180 : Rep q178.stage q142 q179) => have q181 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q166 (q175.run
        (q178.run i))) (@Transfer.Prog.models_empty q178.stage) (Rep.reidx (Rep.reidx q167 q175) q178) :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ (fun i => q168 (q175.run (q178.run i))) q181 (Rep.reidx
        (Rep.reidx q169 q175) q178) :); have q183 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q35 _ v _ (fun i => q176 (q178.run i)) q182 (@Rep.reidx _ q35 _ v q176 q177 q178) :); have q184 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) J _ q142 _ q179 q183 q180 :); have q185 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q184 (@Transfer.tr_std q178.stage Type ℤ) :); (Transfer.doneBase q178.stage _ q185 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q169 q175) q186 :) :); (Transfer.discharge _ _ q35 _ _ q174 q188 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q163 (Type 1) Type) q189 :) :);
        (Transfer.dischargeFixed _ _ q4 _ _ q165 q191 :) :); have q193 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q4 _ k _ (fun i => q2 (q17.run (q32.run (q36.run (q41.run (q143.run i)))))) (@Transfer.Prog.models_empty q143.stage)
        (@Rep.reidx q46 q4 _ k _ q77 q143) :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ J _ (fun i => q8 (q17.run (q32.run (q36.run (q41.run (q143.run i)))))) q193 (Rep.reidx q120 q143) :); have q195 := (Rep.reidx
        (@Rep.reidx _ q35 _ v _ (@Rep.reidx _ q35 _ v q33 q34 q36) q41) q143 :); have q196 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q35 _ v _ (fun i => q33 (q36.run (q41.run (q143.run i)))) q194 q195 :);
        have q197 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q142 _ q144 q196 q145 :); have q198 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q192) _ q197 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ (dot v q142) _ (fun i => q33 (q36.run (q41.run (q143.run i))) (q144 i)) (@Transfer.Prog.models_empty q143.stage) q198 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (dot v q142)) _
        (fun i => Int.cast (q33 (q36.run (q41.run (q143.run i))) (q144 i))) q161 (Transfer.Prog.rep_read _ _ _ _ _ q162 _ q199) :); (Transfer.Prog.rep_read _ _ _ _ _ q147 _ q200 :) :); have q202 := (opackOn_rep _ _ (fun j => hintCast (ieval
        (ieval A i) j) * hintCast (dot v j)) _ _ (fun i j => Int.cast (q18 (q32.run (q36.run (q41.run i))) (q37 (q41.run i)) j) * Int.cast (q33 (q36.run (q41.run i)) j)) q120 (@Transfer.tr_std q46 Type ℝ) q201 (HFinset.pred
        (HMeasure.supp q133)) :); have q203 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (NSA.Arr J (fixed ℝ)) _ q134 _ (fun i j => Int.cast (q18 (q32.run (q36.run (q41.run i))) (q37 (q41.run i)) j) * Int.cast (q33 (q36.run
        (q41.run i)) j)) q141 q202 :); have q204 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 J q133 q134) _ q203 :); have q205 := (Transfer.tr_eq _ _ (hintCast q45) (hsum fun j => hintCast (ieval (ieval A i) j) * hintCast
        (dot v j)) _ _ q132 q204 :); have q209 := (fun (q206 : ShelfModel.Sample) => let q207 := (q32.run (q36.run (q41.run q206)) :); (@q0 (q2 (q17.run q207)) (q5 (q17.run q207)) _ (q18 q207) (q33 (q36.run (q41.run q206))) (q37
        (q41.run q206)) (q42 q206) :) :); (Transfer.doneBase q46 _ (Transfer.finish _ _ q205 q209) :) :); (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_fact (IsHFinite J) _ q40) q211 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
        (Rep.reidx q6 q17) q32) q213 :) :); (Transfer.discharge _ _ q35 _ _ q31 q215 :) :); (Transfer.discharge _ _ q20 _ _ q16 q216 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q217 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q219 :) :); (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                                              (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q221 :)
      exact Transfer.doneClose _ _ q223); rename_i qc0; clear k I J mv_real qc0 A v i; intro k I J A v i _)
  change (mv A v i : ℝ) = _
  rw [mv,dif_pos (inferInstance : Finite J)]
  simp

lemma route_safe [D.Small I] [D.Small J] (A : D.MatZ I J)
    (v : Coef k (tgt J)) (hv : Small D v) : Small D ((route A).mapCoef v) := by
  apply small_dot.mpr
  intro i; change D.Mod _
  have := D.small_hFinite J
  rw [route,mv_real]
  refine heval_mod _ (by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
    (legal_auto Transfer.Prog.empty J_1) (Plot.app (legal_ieval_const (ieval (MatZ.raw A) i) J_1) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
    (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × font.Tag) × Type) × font.Coef ρ.1.2 ρ.2) × ρ.1.2) (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × font.Tag) × Type) × font.Coef ρ.1.2 ρ.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × font.Tag) × Type) (fun ρ => font.Coef ρ.1.2 ρ.2) (coefs k (tgt J)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × font.Tag) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => font.Tag) (tags letters) Transfer.Prog.empty k) J) v) J_1) ‹Plot x›)))))) fun j _ => Mod.mul ?_ (small_dot.mp hv j)
  rw [A.raw_apply]; exact (A i j).prop

lemma raw_comp [D.Small I] [D.Small J] [D.Small K] [HFinite J]
    (A : D.MatZ I J) (B : D.MatZ J K) (i k) :
    ((A.comp B).raw i k : ℝˢ) =
      hsum (fun j => (A.raw i j : ℝˢ) * (B.raw j k : ℝˢ)) := by
  simp_rw [MatZ.raw_apply]
  rw [MatZ.comp_entry]
  change Integer.real _ = _
  rw [Integer.real_sum (hf := by exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El J) (β := fun i x => Integer D) fun J_1 r x a => Plot.app (α := fun i => Integer D) (β := fun i x => Integer D) (f := fun i_1 b => A.entry i (x i_1) * b)
                                   (Plot.app (α := fun i => Integer D) (β := fun i x => Integer D → Integer D) (Integer.legal_mul J_1) (x := fun i_1 => A.entry i (x i_1)) (Plot.app (α := fun i => NSA.Obj.El J) (β := fun i x => Integer D)
                                   (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => NSA.Obj.El J → Integer D) (Plot.app (α := fun i => MatZ D I J) (β := fun i x => NSA.Obj.El I → NSA.Obj.El J → Integer D) (Plot.app (α := fun i =>
                                   Scale.Small D J) (β := fun i x => MatZ D I J → NSA.Obj.El I → NSA.Obj.El J → Integer D) (Plot.app (α := fun i => Scale.Small D I) (β := fun i x =>
                                   [Scale.Small D J] → MatZ D I J → NSA.Obj.El I → NSA.Obj.El J → Integer D) (Plot.app (α := fun i => Obj) (β := fun i x =>
                                   [Scale.Small D I] → [Scale.Small D x] → MatZ D I x → NSA.Obj.El I → NSA.Obj.El x → Integer D) (Plot.app (α := fun i => Obj) (β := fun i x =>
                                   {J : Obj.{0}} → [Scale.Small D x] → [Scale.Small D J] → MatZ D x J → NSA.Obj.El x → NSA.Obj.El J → Integer D) (MatZ.legal_entry J_1) (legal_auto I J_1)) (legal_auto J J_1)) (x := fun i =>
                                   ‹Scale.Small D I›) (plot_proof (p := fun i => Scale.Small D I) fun i => ‹Scale.Small D I›)) (x := fun i => ‹Scale.Small D J›) (plot_proof (p := fun i => Scale.Small D J) fun i => ‹Scale.Small D J›))
                                   (legal_auto A J_1)) (legal_auto i J_1)) (x := fun i => x i) ‹Plot (α := fun i => NSA.Obj.El J) (S := internalSpace Dyn) x›)) (x := fun i => B.entry (x i) k) (Plot.app (α := fun i => NSA.Obj.El K)
    (β := fun i x => Integer D) (f := fun i => B.entry (x i)) (Plot.app (α := fun i => NSA.Obj.El J) (β := fun i x => NSA.Obj.El K → Integer D) (Plot.app (α := fun i => MatZ D J K) (β := fun i x => NSA.Obj.El J → NSA.Obj.El K → Integer D)
    (Plot.app (α := fun i => Scale.Small D K) (β := fun i x => MatZ D J K → NSA.Obj.El J → NSA.Obj.El K → Integer D) (Plot.app (α := fun i => Scale.Small D J) (β := fun i x =>
    [Scale.Small D K] → MatZ D J K → NSA.Obj.El J → NSA.Obj.El K → Integer D) (Plot.app (α := fun i => Obj) (β := fun i x => [Scale.Small D J] → [Scale.Small D x] → MatZ D J x → NSA.Obj.El J → NSA.Obj.El x → Integer D) (Plot.app
    (α := fun i => Obj) (β := fun i x => {J : Obj.{0}} → [Scale.Small D x] → [Scale.Small D J] → MatZ D x J → NSA.Obj.El x → NSA.Obj.El J → Integer D) (MatZ.legal_entry J_1) (legal_auto J J_1)) (legal_auto K J_1)) (x := fun i =>
    ‹Scale.Small D J›) (plot_proof (p := fun i => Scale.Small D J) fun i => ‹Scale.Small D J›)) (x := fun i => ‹Scale.Small D K›) (plot_proof (p := fun i => Scale.Small D K) fun i => ‹Scale.Small D K›)) (legal_auto B J_1)) (x := fun i =>
    x i) ‹Plot (α := fun i => NSA.Obj.El J) (S := internalSpace Dyn) x›) (legal_auto k J_1)))]
  simp only [Integer.real_mul]; rfl

set_option maxHeartbeats 4000000 in
lemma route_comp [D.Small I] [D.Small J] [D.Small K]
    (A : D.MatZ I J) (B : D.MatZ J K) (v : Coef k (tgt K)) :
    (route (A.comp B)).mapCoef v = (route A).mapCoef ((route B).mapCoef v) := by
  have := D.small_hFinite J; have := D.small_hFinite K
  apply coef_ext; intro i
  suffices (dot ((route (A.comp B)).mapCoef v) i : ℝˢ) =
      (dot ((route A).mapCoef ((route B).mapCoef v)) i : ℝˢ) by exact_mod_cast this

  simp_rw [route,mv_real,raw_comp]
  generalize A.raw = f; generalize B.raw = g
  (suffices q0 : ∀ {x17 : Type}, ∀ (x18 : Finite x17), ∀ {x19 : Type}, ∀ (x20 : Finite x19), ∀ {x21 : Type}, ∀ (x22 : x21 → x19 → ℤ), ∀ (x23 : x21), ∀ (x24 : x19 → x17 → ℤ), ∀ {x25 : font.Tag}, ∀ (x26 : font.Coef x25 x17), @Eq ℝ
     (@FMeasure.eval x17 (@FMeasure.count x17 (@Finset.univ x17 (@Fintype.ofFinite x17 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x17⟩, x18⟩)))) (fun (j : x17) => @HMul.hMul ℝ ℝ ℝ _ (@FMeasure.eval x19 (@FMeasure.count x19 (@Finset.univ x19
     (@Fintype.ofFinite x19 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x19⟩, x20⟩)))) (fun j_1 => Int.cast (R := ℝ) (x22 x23 j_1) * Int.cast (R := ℝ) (x24 j_1 j))) (Int.cast (R := ℝ) (x26 j)))) (@FMeasure.eval x19 (@FMeasure.count x19
     (@Finset.univ x19 (@Fintype.ofFinite x19 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x19⟩, x20⟩)))) (fun (j : x19) => @HMul.hMul ℝ ℝ ℝ _ (Int.cast (R := ℝ) (x22 x23 j)) (@FMeasure.eval x17 (@FMeasure.count x17 (@Finset.univ x17
     (@Fintype.ofFinite x17 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x17⟩, x18⟩)))) (fun j_1 => Int.cast (R := ℝ) (x24 j j_1) * Int.cast (R := ℝ) (x26 j_1))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q19 := NSA.Arr J (fixed ℤ)
      let q25 := NSA.Arr I q19
      let q34 := NSA.Arr K (fixed ℤ)
      let q40 := NSA.Arr J q34
      let q43 := tags letters
      let q52 := coefs k (tgt K)
      let q53 := HMeasure.count (HFinset.univ K)
      let q54 := fixed ℝ
      let q55 := HFinset.pred (HMeasure.supp q53)
      let q56 := ieval f i
      let q57 := opackOn q55 fun j => (hsum fun j_1 => hintCast (α := ℝ) (ieval q56 j_1) * hintCast (α := ℝ) (ieval (ieval g j_1) j)) * hintCast (α := ℝ) (dot v j)
      let q73 := HMeasure.count (HFinset.univ J)
      let q74 := HFinset.pred (HMeasure.supp q73)
      have q124 := @instMulHy._proof_1 ℝ Real.instMul
      let q172 := opackOn q74 fun j => hintCast (α := ℝ) (ieval q56 j) * hsum fun j_1 => hintCast (α := ℝ) (ieval (ieval g j) j_1) * hintCast (α := ℝ) (dot v j_1)
      have q303 := fun (q1 : ShelfModel.Stage) => have q301 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 K q2) => have q5 := (Transfer.tr_fact (IsHFinite K) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ K _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q300 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q298 := (fun (q8 : ShelfModel.Sample → Type)
        (q9 : Rep q6.stage J q8) => have q10 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ q8 (@Transfer.Prog.models_empty _) q9)) :); have q297 := (fun
        (q11 : Reidx q6.stage) (q12 : ∀ (i : ShelfModel.Sample), Finite (q8 (q11.run i))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
        (Rep.reidx q9 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q16 (@Transfer.tr_std q11.stage Type ℤ) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :);
        have q295 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q11.stage I q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q13 (@Transfer.Prog.models_empty q11.stage) q14 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q8 (q11.run i) → ℤ) q15 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q294 := (fun (q22 : Reidx q11.stage)
        (q23 : (i : ShelfModel.Sample) → q13 (q22.run i) → q8 (q11.run (q22.run i)) → ℤ) (q24 : Rep q22.stage f q23) => have q292 := (fun (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q13 (q22.run (q26.run i)))
        (q28 : Rep q26.stage i q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q8 (q11.run (q22.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q9 q11) q22) q26) :); have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q22) q26 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q6.run (q11.run (q22.run
        (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q31 (@Transfer.tr_std q26.stage Type ℤ) :);
        have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q34 _ (fun i => q2 (q6.run (q11.run (q22.run (q26.run i)))) → ℤ) q29 q33 :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q291 := (fun (q37 : Reidx q26.stage) (q38 : (i : ShelfModel.Sample) → q8 (q11.run (q22.run (q26.run (q37.run i)))) → q2 (q6.run (q11.run (q22.run
        (q26.run (q37.run i))))) → ℤ) (q39 : Rep q37.stage g q38) => have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 K) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ K _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ K _ q30 q37)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q37.stage) (@Transfer.tr_std q37.stage Alphabet font) :);
        have q95 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q22) q26) q37 :); have q289 := (fun (q41 : ShelfModel.Sample → font.Tag) (q42 : Rep q37.stage k q41) => have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Tag) q43 _ k _ q41 q45 q42 :); have q47 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) (targets letters) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
        ρ.2.Tag) q43 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) (tgt K) (fun i => ⟨⟨PUnit.unit, font⟩, q41 i⟩) (fun i => q2 (q6.run (q11.run (q22.run (q26.run
        (q37.run i)))))) q46 q44 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q47 :); have q288 := (fun (q49 : Reidx q37.stage) (q50 : (i : ShelfModel.Sample) → font.Coef (q41 (q49.run i)) (q2 (q6.run
        (q11.run (q22.run (q26.run (q37.run (q49.run i)))))))) (q51 : Rep q49.stage v q50) => have q60 := (fun (q58 : ShelfModel.Sample) => q7 (q11.run (q22.run (q26.run (q37.run (q49.run q58))))) :);
        have q61 := (@Transfer.Prog.models_assumeProof q49.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty K) this (fun i => ⟨PUnit.unit, q2 (q6.run (q11.run
        (q22.run (q26.run (q37.run (q49.run i))))))⟩) q60 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ K _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ K _ (@Rep.reidx _ q4 _ K _ q30 q37) q49)) :);
        have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ this) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run i)))))))
        (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ q4 _ K _ (@Rep.reidx _ q4 _ K _ q30 q37) q49) :); have q64 := (@Transfer.Prog.models_push q49.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset K)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty K) (HFinset.univ K) (fun i => ⟨PUnit.unit, q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run i))))))⟩) (fun (x78 : ShelfModel.Sample) => @Finset.univ (q2
        (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run x78))))))) (Fintype.ofFinite (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run x78))))))))) q63 q62 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HMeasure.count._proof_1 K (HFinset.univ K)) _ q64 :); have q66 := (@Transfer.Prog.models_push q49.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure K) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty K) q53 (fun i => ⟨PUnit.unit, q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run i))))))⟩) (fun (x81 : ShelfModel.Sample) => @FMeasure.count (q2 (q6.run (q11.run (q22.run (q26.run (q37.run
        (q49.run x81))))))) (@Finset.univ (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run x81))))))) (Fintype.ofFinite (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run x81)))))))))) q63 q65 :);
        have q168 : (∀ (q67 : NSA.Obj.El K), ∀ (q68 : Reidx q49.stage), ∀ (q69 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run i)))))))), (Rep q68.stage q67 q69) → @Rep q68.stage q54 (fun i => ℝ)
          (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q54 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q54 Transfer.Prog.empty (hsum fun j =>
          hintCast (α := ℝ) (ieval q56 j) * hintCast (α := ℝ) (ieval (ieval g j) q67))) (hintCast (α := ℝ) (dot v q67))) q54 (q124 (hsum fun j => hintCast (α := ℝ) (ieval q56 j) * hintCast (α := ℝ) (ieval (ieval g j) q67)) (hintCast
          (α := ℝ) (dot v q67)))) (fun (x90 : ShelfModel.Sample) => @HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Real) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Real) => Real) (@Sigma.mk Unit (fun (ρ : Unit) =>
          Real) Unit.unit (@FMeasure.eval (q8 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90))))))) (@FMeasure.count (q8 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run
          (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90))))))) (@Finset.univ (q8 (@Reidx.run
          (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90))))))) (@Fintype.ofFinite (q8 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90))))))) (q12 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage
          (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90))))))))) fun (j : q8 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90))))))) => @HMul.hMul Real Real Real
          (@instHMul Real Real.instMul) (@Int.cast Real Real.instIntCast (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90)))) (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90)))) j))
          (@Int.cast Real Real.instIntCast (q38 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90)) j (q69 x90))))) (@Int.cast Real Real.instIntCast (q50 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90) (q69 x90)))).1.2) ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Real) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Real) => Real) (@Sigma.mk Unit (fun (ρ : Unit) => Real) Unit.unit
          (@FMeasure.eval (q8 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90))))))) (@FMeasure.count (q8 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90))))))) (@Finset.univ (q8 (@Reidx.run
          (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90))))))) (@Fintype.ofFinite (q8 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90))))))) (q12 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage
          (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90))))))))) fun (j : q8 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90))))))) => @HMul.hMul Real Real Real
          (@instHMul Real Real.instMul) (@Int.cast Real Real.instIntCast (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90)))) (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90)))) j))
          (@Int.cast Real Real.instIntCast (q38 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90)) j (q69 x90))))) (@Int.cast Real Real.instIntCast (q50 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 x90) (q69 x90)))).2))) := (fun (q67 : NSA.Obj.El K) (q68 : Reidx q49.stage) (q69 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run
        (q68.run i)))))))) (q70 : Rep q68.stage q67 q69) => let q71 := (hsum fun j => hintCast (α := ℝ) (ieval q56 j) * hintCast (α := ℝ) (ieval (ieval g j) q67) :); have q72 := (@instMulHy._proof_1 ℝ Real.instMul q71 (hintCast (α := ℝ)
        (dot v q67)) :); let q75 := (opackOn q74 fun j => hintCast (α := ℝ) (ieval q56 j) * hintCast (α := ℝ) (ieval (ieval g j) q67) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q8 (q11.run (q22.run
        (q26.run (q37.run (q49.run (q68.run i))))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q9 q11) q22) q26) q37) q49) q68) :);
        have q79 := (fun (q77 : ShelfModel.Sample) => q12 (q22.run (q26.run (q37.run (q49.run (q68.run q77))))) :); have q80 := (@Transfer.Prog.models_assumeProof q68.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) qi1 (fun i => ⟨PUnit.unit, q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run i))))))⟩) q79 q76 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.univ._proof_2 _ qi1) _ q80 :); have q82 := (@Transfer.Prog.models_push q68.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J)
        (HFinset.univ J) (fun i => ⟨PUnit.unit, q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run i))))))⟩) (fun (x95 : ShelfModel.Sample) => @Finset.univ (q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run x95)))))))
        (Fintype.ofFinite (q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run x95))))))))) q76 q81 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 J (HFinset.univ J)) _ q82 :);
        have q84 := (@Transfer.Prog.models_push q68.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) q73 (fun i => ⟨PUnit.unit, q8 (q11.run (q22.run
        (q26.run (q37.run (q49.run (q68.run i))))))⟩) (fun (x97 : ShelfModel.Sample) => @FMeasure.count (q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run x97))))))) (@Finset.univ (q8 (q11.run (q22.run (q26.run (q37.run (q49.run
        (q68.run x97))))))) (Fintype.ofFinite (q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run x97)))))))))) q76 q83 :); have q99 := (Rep.reidx (@Rep.reidx _ q25 _ f _ (@Rep.reidx _ q25 _ f _
        (@Rep.reidx _ q25 _ f q23 q24 q26) q37) q49) q68 :); have q125 : (∀ (q85 : NSA.Obj.El J), ∀ (q86 : Reidx q68.stage), ∀ (q87 : (i : ShelfModel.Sample) → q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run
                                                               (q86.run i)))))))), (Rep q86.stage q85 q87) → @Rep q86.stage q54 (fun i => ℝ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2)
                                                               (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q54 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q54 Transfer.Prog.empty (hintCast (α := ℝ) (ieval q56 q85))) (hintCast
                                                               (α := ℝ) (ieval (ieval g q85) q67))) q54 (q124 (hintCast (α := ℝ) (ieval q56 q85)) (hintCast (α := ℝ) (ieval (ieval g q85) q67)))) (fun (x105 : ShelfModel.Sample) =>
                                                               @HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Real) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Real) => Real) (@Sigma.mk Unit (fun (ρ : Unit) => Real) Unit.unit
                                                               (@Int.cast Real Real.instIntCast (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                               (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run
                                                               (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                               (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68) q86 x105))))) (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                               (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run
                                                               (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                               (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68) q86 x105))))) (q87 x105)))) (@Int.cast Real Real.instIntCast (q38 (@Reidx.run
                                                               (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                               (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                               (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68) q86 x105))) (q87 x105) (q69 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                               (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68) q86 x105))))).1.2) ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Real) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Real) => Real)
                                                               (@Sigma.mk Unit (fun (ρ : Unit) => Real) Unit.unit (@Int.cast Real Real.instIntCast (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run
                                                               (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                               (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68
                                                               (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68) q86 x105))))) (q27 (@Reidx.run
                                                               (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                               (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68
                                                               (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68) q86 x105))))) (q87 x105))))
                                                               (@Int.cast Real Real.instIntCast (q38 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage
                                                               (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                               (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68) q86 x105))) (q87 x105) (q69 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                               (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q68) q86 x105))))).2))) := (fun (q85 : NSA.Obj.El J) (q86 : Reidx q68.stage)
        (q87 : (i : ShelfModel.Sample) → q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run (q86.run i)))))))) (q88 : Rep q86.stage q85 q87) => let q89 := (ieval q56 q85 :); let q90 := (ieval (ieval g q85) q67 :);
        have q91 := (@instMulHy._proof_1 ℝ Real.instMul (hintCast (α := ℝ) q89) (hintCast (α := ℝ) q90) :); have q92 := (Rep.reidx (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx
        (Rep.reidx q9 q11) q22) q26) q37) q49) q68) q86 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run (q86.run i))))))))
        (@Transfer.Prog.models_empty q86.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q93 (@Transfer.tr_std q86.stage Type ℤ) :); have q96 := (Rep.reidx (Rep.reidx
        (Rep.reidx q95 q49) q68) q86 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q13 (q22.run (q26.run (q37.run (q49.run (q68.run (q86.run i))))))) (@Transfer.Prog.models_empty q86.stage) q96 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run (q86.run i))))))) → ℤ) q97 (@Transfer.Prog.rep_readType _ _ _ _ _ q94) :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q25 _ f _ (fun i => q23 (q26.run (q37.run (q49.run (q68.run (q86.run i)))))) q98 (Rep.reidx q99 q86) :); have q101 := (Rep.reidx (@Rep.reidx _ I _ i _
        (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i q27 q28 q37) q49) q68) q86 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q27 (q37.run (q49.run (q68.run (q86.run i))))) q100 q101 :);
        have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q19 f i) _ q102 :); have q104 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q19 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) (fixed ℤ)) q56 (fun i => ⟨⟨PUnit.unit, q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run
        (q86.run i)))))))⟩, ℤ⟩) (fun i => q23 (q26.run (q37.run (q49.run (q68.run (q86.run i))))) (q27 (q37.run (q49.run (q68.run (q86.run i)))))) q94 q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) J _ q85 _ q87 q104 q88 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (fixed ℤ) q56 q85) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q89 _ (fun i => q23 (q26.run
        (q37.run (q49.run (q68.run (q86.run i))))) (q27 (q37.run (q49.run (q68.run (q86.run i))))) (q87 i)) (@Transfer.Prog.models_empty q86.stage) q106 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hintCast._proof_1 ℝ Real.instIntCast q89) _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ (hintCast (α := ℝ) q89) _ (fun i => Int.cast (R := ℝ) (q23 (q26.run (q37.run (q49.run (q68.run (q86.run i))))) (q27
        (q37.run (q49.run (q68.run (q86.run i))))) (q87 i))) (@Transfer.Prog.models_empty q86.stage) q108 :); have q110 := (Rep.reidx (@Rep.reidx _ q4 _ K _ (@Rep.reidx _ q4 _ K _ (@Rep.reidx _ q4 _ K _ q30 q37) q49) q68) q86 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run (q86.run i))))))))) (@Transfer.Prog.models_empty q86.stage) q110 :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q111 (@Transfer.tr_std q86.stage Type ℤ) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q34 _ (fun i => q2 (q6.run (q11.run
        (q22.run (q26.run (q37.run (q49.run (q68.run (q86.run i)))))))) → ℤ) q93 (@Transfer.Prog.rep_readType _ _ _ _ _ q112) :); have q114 := (Rep.reidx (@Rep.reidx _ q40 _ g _ (@Rep.reidx _ q40 _ g q38 q39 q49) q68) q86 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q40 _ g _ (fun i => q38 (q49.run (q68.run (q86.run i)))) q113 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q85 _ q87 q115 q88 :);
        have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q34 g q85) _ q116 :); have q118 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q34 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty K) (fixed ℤ)) (ieval g q85) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run
        (q86.run i))))))))⟩, ℤ⟩) (fun i => q38 (q49.run (q68.run (q86.run i))) (q87 i)) q112 q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) K _ q67 _ (fun i => q69 (q86.run i)) q118
        (@Rep.reidx _ K _ q67 q69 q70 q86) :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K (fixed ℤ) (ieval g q85) q67) _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q90 _ (fun i => q38
        (q49.run (q68.run (q86.run i))) (q87 i) (q69 (q86.run i))) (@Transfer.Prog.models_empty q86.stage) q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q90) _ q121 :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ (hintCast (α := ℝ) q90) _ (fun i => Int.cast (R := ℝ) (q38 (q49.run (q68.run (q86.run i))) (q87 i) (q69 (q86.run i)))) q109 q122 :);
        (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q123 :) :); have q126 := (opackOn_rep _ _ (fun j => hintCast (α := ℝ) (ieval q56 j) * hintCast (α := ℝ) (ieval (ieval g j) q67)) _ _ (fun i j => Int.cast (R := ℝ) (q23 (q26.run (q37.run
        (q49.run (q68.run i)))) (q27 (q37.run (q49.run (q68.run i)))) j) * Int.cast (R := ℝ) (q38 (q49.run (q68.run i)) j (q69 i))) (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx
        (Rep.reidx q9 q11) q22) q26) q37) q49) q68) (@Transfer.tr_std q68.stage Type ℝ) q125 q74 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (NSA.Arr J q54) _ q75 _ (fun i j => Int.cast (R := ℝ) (q23 (q26.run (q37.run
        (q49.run (q68.run i)))) (q27 (q37.run (q49.run (q68.run i)))) j) * Int.cast (R := ℝ) (q38 (q49.run (q68.run i)) j (q69 i))) q84 q126 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 J q73 q75) _ q127 :);
        have q129 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ q71 _ (fun (x105 : ShelfModel.Sample) => @FMeasure.eval (q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run x105))))))) (@FMeasure.count (q8 (q11.run (q22.run
        (q26.run (q37.run (q49.run (q68.run x105))))))) (@Finset.univ (q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run x105))))))) (Fintype.ofFinite (q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q68.run x105)))))))))) (fun j =>
        Int.cast (R := ℝ) (q23 (q26.run (q37.run (q49.run (q68.run x105)))) (q27 (q37.run (q49.run (q68.run x105)))) j) * Int.cast (R := ℝ) (q38 (q49.run (q68.run x105)) j (q69 x105)))) (@Transfer.Prog.models_empty q68.stage) q128 :);
        have q130 := (@hintCast._proof_1 ℝ Real.instIntCast (dot v q67) :); have q160 := (fun (q131 : ShelfModel.Stage) => have q136 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
        (@Transfer.Prog.models_empty q131) (@Transfer.tr_std q131 Alphabet font) :); have q158 := (fun (q132 : ShelfModel.Sample → font.Tag) (q133 : Rep q131 k q132) => have q137 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Tag) q43 _ k _ q132 q136 q133 :); have q156 := (fun (q134 : ShelfModel.Sample → Type) (q135 : Rep q131 K q134) => have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ q134
        (@Transfer.Prog.models_empty q131) q135 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 K) _ q138 :); have q140 := (@Transfer.Prog.models_push q131 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ =>
        ρ.1.2.Target) (targets letters) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q43 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) (tgt K) (fun i =>
        ⟨⟨PUnit.unit, font⟩, q132 i⟩) (fun i => q134 i) q137 q139 :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q140 :); have q155 := (fun (q142 : Reidx q131)
        (q143 : (i : ShelfModel.Sample) → font.Coef (q132 (q142.run i)) (q134 (q142.run i))) (q144 : Rep q142.stage v q143) => have q153 := (fun (q145 : Reidx q142.stage) (q146 : (i : ShelfModel.Sample) → q134 (q142.run (q145.run i)))
        (q147 : Rep q145.stage q67 q146) => have q148 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q43 _ k _ (fun i => q132 (q142.run (q145.run i))) (@Transfer.Prog.models_empty q145.stage) (Rep.reidx (Rep.reidx q133 q142) q145) :);
        have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q134 (q142.run (q145.run i))) q148 (Rep.reidx (Rep.reidx q135 q142) q145) :); have q150 := (Transfer.Prog.models_push _ (fun ρ =>
        font.Coef ρ.1.2 ρ.2) q52 _ v _ (fun i => q143 (q145.run i)) q149 (@Rep.reidx _ q52 _ v q143 q144 q145) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) K _ q67 _ q146 q150 q147 :); have q152 := (Transfer.Prog.fits _
        (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q151 (@Transfer.tr_std q145.stage Type ℤ) :); (Transfer.doneBase q145.stage _ q152 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q135 q142) q153 :) :);
        (Transfer.discharge _ _ q52 _ _ q141 q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q131 (Type 1) Type) q156 :) :); (Transfer.dischargeFixed _ _ q43 _ _ (@Transfer.Prog.rep_readType q131 _ _ _ _
        (@Transfer.Prog.models_push q131 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q131) (@Transfer.tr_std q131 _ _))) q158 :) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q43 _ k _ (fun i => q41 (q49.run
        (q68.run i))) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx (Rep.reidx q42 q49) q68) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run
        (q68.run i)))))))) q161 (@Rep.reidx _ q4 _ K _ (@Rep.reidx _ q4 _ K _ (@Rep.reidx _ q4 _ K _ q30 q37) q49) q68) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q52 _ v _ (fun i => q50 (q68.run i)) q162
        (@Rep.reidx _ q52 _ v q50 q51 q68) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) K _ q67 _ q69 q163 q70 :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q160) _ q164 :);
        have q166 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (dot v q67) _ (fun i => q50 (q68.run i) (q69 i)) (@Transfer.Prog.models_empty q68.stage) q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _
        (hintCast (α := ℝ) (dot v q67)) _ (fun i => Int.cast (R := ℝ) (q50 (q68.run i) (q69 i))) q129 (Transfer.Prog.rep_read _ _ _ _ _ q130 _ q166) :); (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q167 :) :); have q169 := (opackOn_rep _ _
        (fun j => (hsum fun j_1 => hintCast (α := ℝ) (ieval q56 j_1) * hintCast (α := ℝ) (ieval (ieval g j_1) j)) * hintCast (α := ℝ) (dot v j)) _ _ (fun (x87 : ShelfModel.Sample) => fun (j : q2 (q6.run (q11.run (q22.run (q26.run (q37.run
        (q49.run x87))))))) => @HMul.hMul ℝ ℝ ℝ _ (@FMeasure.eval (q8 (q11.run (q22.run (q26.run (q37.run (q49.run x87)))))) (@FMeasure.count (q8 (q11.run (q22.run (q26.run (q37.run (q49.run x87)))))) (@Finset.univ (q8 (q11.run (q22.run
        (q26.run (q37.run (q49.run x87)))))) (Fintype.ofFinite (q8 (q11.run (q22.run (q26.run (q37.run (q49.run x87))))))))) (fun j_1 => Int.cast (R := ℝ) (q23 (q26.run (q37.run (q49.run x87))) (q27 (q37.run (q49.run x87))) j_1) * Int.cast
        (R := ℝ) (q38 (q49.run x87) j_1 j))) (Int.cast (R := ℝ) (q50 x87 j))) (@Rep.reidx _ q4 _ K _ (@Rep.reidx _ q4 _ K _ q30 q37) q49) (@Transfer.tr_std q49.stage Type ℝ) q168 q55 :); have q170 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℝ) (NSA.Arr K q54) _ q57 _ (fun (x87 : ShelfModel.Sample) => fun (j : q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run x87))))))) => @HMul.hMul ℝ ℝ ℝ _ (@FMeasure.eval (q8 (q11.run (q22.run (q26.run (q37.run
        (q49.run x87)))))) (@FMeasure.count (q8 (q11.run (q22.run (q26.run (q37.run (q49.run x87)))))) (@Finset.univ (q8 (q11.run (q22.run (q26.run (q37.run (q49.run x87)))))) (Fintype.ofFinite (q8 (q11.run (q22.run (q26.run (q37.run
        (q49.run x87))))))))) (fun j_1 => Int.cast (R := ℝ) (q23 (q26.run (q37.run (q49.run x87))) (q27 (q37.run (q49.run x87))) j_1) * Int.cast (R := ℝ) (q38 (q49.run x87) j_1 j))) (Int.cast (R := ℝ) (q50 x87 j))) q66 q169 :);
        have q171 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 K q53 q57) _ q170 :); have q174 := (fun (q173 : ShelfModel.Sample) => q12 (q22.run (q26.run (q37.run (q49.run q173)))) :);
        have q175 := (@Transfer.Prog.models_assumeProof q49.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) qi1 (fun i => ⟨PUnit.unit, q8 (q11.run (q22.run
        (q26.run (q37.run (q49.run i)))))⟩) q174 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx
        (Rep.reidx q9 q11) q22) q26) q37) q49)) :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q8 (q11.run (q22.run
        (q26.run (q37.run (q49.run i)))))) (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q9 q11) q22) q26) q37) q49) :);
        have q178 := (@Transfer.Prog.models_push q49.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) (HFinset.univ J) (fun i => ⟨PUnit.unit, q8
        (q11.run (q22.run (q26.run (q37.run (q49.run i)))))⟩) (fun (x94 : ShelfModel.Sample) => @Finset.univ (q8 (q11.run (q22.run (q26.run (q37.run (q49.run x94)))))) (Fintype.ofFinite (q8 (q11.run (q22.run (q26.run (q37.run
        (q49.run x94)))))))) q177 q176 :); have q179 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 J (HFinset.univ J)) _ q178 :); have q180 := (@Transfer.Prog.models_push q49.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        FMeasure ρ.2) (HMeasure J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) q73 (fun i => ⟨PUnit.unit, q8 (q11.run (q22.run (q26.run (q37.run (q49.run i)))))⟩) (fun (x97 : ShelfModel.Sample) => @FMeasure.count
        (q8 (q11.run (q22.run (q26.run (q37.run (q49.run x97)))))) (@Finset.univ (q8 (q11.run (q22.run (q26.run (q37.run (q49.run x97)))))) (Fintype.ofFinite (q8 (q11.run (q22.run (q26.run (q37.run (q49.run x97))))))))) q177 q179 :);
        have q278 : (∀ (q181 : NSA.Obj.El J), ∀ (q182 : Reidx q49.stage), ∀ (q183 : (i : ShelfModel.Sample) → q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run i))))))), (Rep q182.stage q181 q183) → @Rep q182.stage q54 (fun i => ℝ)
          (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q54 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q54 Transfer.Prog.empty (hintCast
          (α := ℝ) (ieval q56 q181))) (hsum fun j => hintCast (α := ℝ) (ieval (ieval g q181) j) * hintCast (α := ℝ) (dot v j))) q54 (q124 (hintCast (α := ℝ) (ieval q56 q181)) (hsum fun j => hintCast (α := ℝ) (ieval
          (ieval g q181) j) * hintCast (α := ℝ) (dot v j)))) (fun (x102 : ShelfModel.Sample) => @HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Real) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Real) => Real) (@Sigma.mk Unit (fun
          (ρ : Unit) => Real) Unit.unit (@Int.cast Real Real.instIntCast (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))) (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))) (q183 x102))))
          (@FMeasure.eval (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run
          (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage
          (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))))))) (@FMeasure.count (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage
          (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))))))) (@Finset.univ (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))))))) (@Fintype.ofFinite (q2
          (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))))))) (q7 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))))))))) fun (j : q2 (@Reidx.run q1 q6
          (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))))))) => @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Int.cast Real Real.instIntCast (q38 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)) (q183 x102) j))
          (@Int.cast Real Real.instIntCast (q50 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102) j)))).1.2) ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) =>
          Real) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Real) => Real) (@Sigma.mk Unit (fun (ρ : Unit) => Real) Unit.unit (@Int.cast Real Real.instIntCast (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26
          (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run
          (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))) (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37
          (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))) (q183 x102)))) (@FMeasure.eval (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run
          (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))))))) (@FMeasure.count (q2 (@Reidx.run q1 q6
          (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))))))) (@Finset.univ (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run
          (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))))))) (@Fintype.ofFinite (q2
          (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))))))) (q7 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))))))))) fun (j : q2 (@Reidx.run q1 q6
          (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)))))))) => @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Int.cast Real Real.instIntCast (q38 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102)) (q183 x102) j))
          (@Int.cast Real Real.instIntCast (q50 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 x102) j)))).2))) := (fun (q181 : NSA.Obj.El J)
        (q182 : Reidx q49.stage) (q183 : (i : ShelfModel.Sample) → q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run i))))))) (q184 : Rep q182.stage q181 q183) => let q185 := (ieval q56 q181 :); let q186 := (hsum fun j => hintCast
        (α := ℝ) (ieval (ieval g q181) j) * hintCast (α := ℝ) (dot v j) :); have q187 := (@instMulHy._proof_1 ℝ Real.instMul (hintCast (α := ℝ) q185) q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q8
        (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run i))))))) (@Transfer.Prog.models_empty q182.stage) (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx
        (Rep.reidx q9 q11) q22) q26) q37) q49) q182) :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q188 (@Transfer.tr_std q182.stage Type ℤ) :); have q190 := (Rep.reidx (@Rep.reidx _ q25 _ f _
        (@Rep.reidx _ q25 _ f _ (@Rep.reidx _ q25 _ f q23 q24 q26) q37) q49) q182 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q13 (q22.run (q26.run (q37.run (q49.run (q182.run i))))))
        (@Transfer.Prog.models_empty q182.stage) (@Rep.reidx _ q4 _ I _ (Rep.reidx q95 q49) q182) :); have q192 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q189 :); have q193 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q19 _ (fun i => q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run i)))))) → ℤ) q191 q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q25 _ f _ (fun i => q23 (q26.run (q37.run (q49.run
        (q182.run i))))) q193 q190 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q27 (q37.run (q49.run (q182.run i)))) q194 (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _
        (@Rep.reidx _ I _ i q27 q28 q37) q49) q182) :); have q196 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q19 f i) _ q195 :); have q197 := (@Transfer.Prog.models_push q182.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) (fixed ℤ)) q56 (fun i => ⟨⟨PUnit.unit, q8 (q11.run (q22.run (q26.run
        (q37.run (q49.run (q182.run i))))))⟩, ℤ⟩) (fun i => q23 (q26.run (q37.run (q49.run (q182.run i)))) (q27 (q37.run (q49.run (q182.run i))))) q189 q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) J _ q181 _ q183 q197 q184 :); have q199 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (fixed ℤ) q56 q181) _ q198 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q185 _ (fun i => q23 (q26.run
        (q37.run (q49.run (q182.run i)))) (q27 (q37.run (q49.run (q182.run i)))) (q183 i)) (@Transfer.Prog.models_empty q182.stage) q199 :); have q201 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hintCast._proof_1 ℝ Real.instIntCast q185) _ q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ (hintCast (α := ℝ) q185) _ (fun i => Int.cast (R := ℝ) (q23 (q26.run (q37.run (q49.run (q182.run i)))) (q27
        (q37.run (q49.run (q182.run i)))) (q183 i))) (@Transfer.Prog.models_empty q182.stage) q201 :); let q203 := (opackOn q55 fun j => hintCast (α := ℝ) (ieval (ieval g q181) j) * hintCast (α := ℝ) (dot v j) :);
        have q204 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run i)))))))) (@Transfer.Prog.models_empty q182.stage) (@Rep.reidx _ q4 _ K _
        (@Rep.reidx _ q4 _ K _ (@Rep.reidx _ q4 _ K _ q30 q37) q49) q182) :); have q207 := (fun (q205 : ShelfModel.Sample) => q7 (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run q205)))))) :);
        have q208 := (@Transfer.Prog.models_assumeProof q182.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty K) this (fun i => ⟨PUnit.unit, q2 (q6.run (q11.run
        (q22.run (q26.run (q37.run (q49.run (q182.run i)))))))⟩) q207 q204 :); have q209 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ this) _ q208 :); have q210 := (@Transfer.Prog.models_push q182.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty K) (HFinset.univ K) (fun i => ⟨PUnit.unit, q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run
        (q182.run i)))))))⟩) (fun (x125 : ShelfModel.Sample) => @Finset.univ (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run x125)))))))) (Fintype.ofFinite (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run
        (q182.run x125)))))))))) q204 q209 :); have q211 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 K (HFinset.univ K)) _ q210 :); have q212 := (@Transfer.Prog.models_push q182.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        FMeasure ρ.2) (HMeasure K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty K) q53 (fun i => ⟨PUnit.unit, q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run i)))))))⟩) (fun
        (x127 : ShelfModel.Sample) => @FMeasure.count (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run x127)))))))) (@Finset.univ (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run x127))))))))
        (Fintype.ofFinite (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run x127))))))))))) q204 q211 :);
        have q273 : (∀ (q213 : NSA.Obj.El K), ∀ (q214 : Reidx q182.stage), ∀ (q215 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run
          (q214.run i))))))))), (Rep q214.stage q213 q215) → @Rep q214.stage q54 (fun i => ℝ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q54
          (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q54 Transfer.Prog.empty (hintCast (α := ℝ) (ieval (ieval g q181) q213))) (hintCast (α := ℝ) (dot v q213))) q54 (q124 (hintCast (α := ℝ) (ieval (ieval g q181) q213)) (hintCast (α := ℝ)
          (dot v q213)))) (fun (x132 : ShelfModel.Sample) => @HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Real) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Real) => Real) (@Sigma.mk Unit (fun (ρ : Unit) => Real) Unit.unit
          (@Int.cast Real Real.instIntCast (q38 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182) q214 x132)))
          (q183 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182) q214 x132)) (q215 x132)))) (@Int.cast Real Real.instIntCast (q50 (@Reidx.run
          (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182) q214 x132)) (q215 x132)))).1.2) ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Real) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Real) => Real) (@Sigma.mk Unit (fun (ρ : Unit) =>
          Real) Unit.unit (@Int.cast Real Real.instIntCast (q38 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182) q214 x132))) (q183 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182) q214 x132))
          (q215 x132)))) (@Int.cast Real Real.instIntCast (q50 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q22) q26) q37) q49) q182) q214 x132)) (q215 x132)))).2))) := (fun (q213 : NSA.Obj.El K) (q214 : Reidx q182.stage)
        (q215 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run (q214.run i))))))))) (q216 : Rep q214.stage q213 q215) => let q217 := (ieval (ieval g q181) q213 :);
        have q218 := (@instMulHy._proof_1 ℝ Real.instMul (hintCast (α := ℝ) q217) (hintCast (α := ℝ) (dot v q213)) :); have q219 := (Rep.reidx (@Rep.reidx _ q4 _ K _ (@Rep.reidx _ q4 _ K _ (@Rep.reidx _ q4 _ K _ q30 q37) q49) q182) q214 :);
        have q220 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run (q214.run i))))))))) (@Transfer.Prog.models_empty q214.stage) q219 :);
        have q221 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q220 (@Transfer.tr_std q214.stage Type ℤ) :); have q222 := (Rep.reidx (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _
        (Rep.reidx (Rep.reidx (Rep.reidx q9 q11) q22) q26) q37) q49) q182) q214 :); have q223 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q8 (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run (q214.run i))))))))
        (@Transfer.Prog.models_empty q214.stage) q222 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q34 _ (fun i => q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run (q214.run i)))))))) → ℤ) q223
        (@Transfer.Prog.rep_readType _ _ _ _ _ q221) :); have q225 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q40 _ g _ (fun i => q38 (q49.run (q182.run (q214.run i)))) q224 (@Rep.reidx _ q40 _ g _ (@Rep.reidx _ q40 _ g _
        (@Rep.reidx _ q40 _ g q38 q39 q49) q182) q214) :); have q226 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q181 _ (fun i => q183 (q214.run i)) q225 (@Rep.reidx _ J _ q181 q183 q184 q214) :);
        have q227 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q34 g q181) _ q226 :); have q228 := (@Transfer.Prog.models_push q214.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q34 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty K) (fixed ℤ)) (ieval g q181) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run
        (q214.run i))))))))⟩, ℤ⟩) (fun i => q38 (q49.run (q182.run (q214.run i))) (q183 (q214.run i))) q221 q227 :); have q229 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) K _ q213 _ q215 q228 q216 :);
        have q230 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K (fixed ℤ) (ieval g q181) q213) _ q229 :); have q231 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q217 _ (fun i => q38 (q49.run (q182.run (q214.run i)))
        (q183 (q214.run i)) (q215 i)) (@Transfer.Prog.models_empty q214.stage) q230 :); have q232 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q217) _ q231 :); have q233 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q54 _ (hintCast (α := ℝ) q217) _ (fun i => Int.cast (R := ℝ) (q38 (q49.run (q182.run (q214.run i))) (q183 (q214.run i)) (q215 i))) (@Transfer.Prog.models_empty q214.stage) q232 :);
        have q234 := (@hintCast._proof_1 ℝ Real.instIntCast (dot v q213) :); have q264 := (fun (q235 : ShelfModel.Stage) => have q240 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
        (@Transfer.Prog.models_empty q235) (@Transfer.tr_std q235 Alphabet font) :); have q262 := (fun (q236 : ShelfModel.Sample → font.Tag) (q237 : Rep q235 k q236) => have q241 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Tag) q43 _ k _ q236 q240 q237 :); have q260 := (fun (q238 : ShelfModel.Sample → Type) (q239 : Rep q235 K q238) => have q242 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ q238
        (@Transfer.Prog.models_empty q235) q239 :); have q243 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 K) _ q242 :); have q244 := (@Transfer.Prog.models_push q235 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ =>
        ρ.1.2.Target) (targets letters) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q43 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) (tgt K) (fun i =>
        ⟨⟨PUnit.unit, font⟩, q236 i⟩) (fun i => q238 i) q241 q243 :); have q245 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q244 :); have q259 := (fun (q246 : Reidx q235)
        (q247 : (i : ShelfModel.Sample) → font.Coef (q236 (q246.run i)) (q238 (q246.run i))) (q248 : Rep q246.stage v q247) => have q257 := (fun (q249 : Reidx q246.stage) (q250 : (i : ShelfModel.Sample) → q238 (q246.run (q249.run i)))
        (q251 : Rep q249.stage q213 q250) => have q252 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q43 _ k _ (fun i => q236 (q246.run (q249.run i))) (@Transfer.Prog.models_empty q249.stage) (Rep.reidx (Rep.reidx q237 q246) q249) :);
        have q253 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q238 (q246.run (q249.run i))) q252 (Rep.reidx (Rep.reidx q239 q246) q249) :); have q254 := (Transfer.Prog.models_push _ (fun ρ =>
        font.Coef ρ.1.2 ρ.2) q52 _ v _ (fun i => q247 (q249.run i)) q253 (@Rep.reidx _ q52 _ v q247 q248 q249) :); have q255 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) K _ q213 _ q250 q254 q251 :); have q256 := (Transfer.Prog.fits _
        (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q255 (@Transfer.tr_std q249.stage Type ℤ) :); (Transfer.doneBase q249.stage _ q256 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q239 q246) q257 :) :);
        (Transfer.discharge _ _ q52 _ _ q245 q259 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q235 (Type 1) Type) q260 :) :); (Transfer.dischargeFixed _ _ q43 _ _ (@Transfer.Prog.rep_readType q235 _ _ _ _
        (@Transfer.Prog.models_push q235 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q235) (@Transfer.tr_std q235 _ _))) q262 :) :); have q265 := (Rep.reidx (Rep.reidx (Rep.reidx q42 q49) q182) q214 :);
        have q266 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q43 _ k _ (fun i => q41 (q49.run (q182.run (q214.run i)))) (@Transfer.Prog.models_empty q214.stage) q265 :); have q267 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ K _ (fun i => q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run (q214.run i))))))))) q266 q219 :); have q268 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q52 _ v _ (fun i => q50 (q182.run
        (q214.run i))) q267 (@Rep.reidx _ q52 _ v _ (@Rep.reidx _ q52 _ v q50 q51 q182) q214) :); have q269 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) K _ q213 _ q215 q268 q216 :); have q270 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q264) _ q269 :); have q271 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (dot v q213) _ (fun i => q50 (q182.run (q214.run i)) (q215 i)) (@Transfer.Prog.models_empty q214.stage) q270 :);
        have q272 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ (hintCast (α := ℝ) (dot v q213)) _ (fun i => Int.cast (R := ℝ) (q50 (q182.run (q214.run i)) (q215 i))) q233 (Transfer.Prog.rep_read _ _ _ _ _ q234 _ q271) :);
        (Transfer.Prog.rep_read _ _ _ _ _ q218 _ q272 :) :); have q274 := (opackOn_rep _ _ (fun j => hintCast (α := ℝ) (ieval (ieval g q181) j) * hintCast (α := ℝ) (dot v j)) _ _ (fun i j => Int.cast (R := ℝ) (q38 (q49.run (q182.run i))
        (q183 i) j) * Int.cast (R := ℝ) (q50 (q182.run i) j)) (@Rep.reidx _ q4 _ K _ (@Rep.reidx _ q4 _ K _ (@Rep.reidx _ q4 _ K _ q30 q37) q49) q182) (@Transfer.tr_std q182.stage Type ℝ) q273 q55 :);
        have q275 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (NSA.Arr K q54) _ q203 _ (fun i j => Int.cast (R := ℝ) (q38 (q49.run (q182.run i)) (q183 i) j) * Int.cast (R := ℝ) (q50 (q182.run i) j)) q212 q274 :);
        have q276 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 K q53 q203) _ q275 :); have q277 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ q186 _ (fun (x132 : ShelfModel.Sample) => @FMeasure.eval (q2 (q6.run
        (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run x132)))))))) (@FMeasure.count (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run x132)))))))) (@Finset.univ (q2 (q6.run (q11.run (q22.run (q26.run (q37.run
        (q49.run (q182.run x132)))))))) (Fintype.ofFinite (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run (q182.run x132))))))))))) (fun j => Int.cast (R := ℝ) (q38 (q49.run (q182.run x132)) (q183 x132) j) * Int.cast (R := ℝ) (q50
        (q182.run x132) j))) q202 q276 :); (Transfer.Prog.rep_read _ _ _ _ _ q187 _ q277 :) :); have q279 := (opackOn_rep _ _ (fun j => hintCast (α := ℝ) (ieval q56 j) * hsum fun j_1 => hintCast (α := ℝ) (ieval (ieval g j) j_1) * hintCast
        (α := ℝ) (dot v j_1)) _ _ (fun (x99 : ShelfModel.Sample) => fun (j : q8 (q11.run (q22.run (q26.run (q37.run (q49.run x99)))))) => @HMul.hMul ℝ ℝ ℝ _ (Int.cast (R := ℝ) (q23 (q26.run (q37.run (q49.run x99))) (q27 (q37.run
        (q49.run x99))) j)) (@FMeasure.eval (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run x99))))))) (@FMeasure.count (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run x99))))))) (@Finset.univ (q2 (q6.run (q11.run (q22.run
        (q26.run (q37.run (q49.run x99))))))) (Fintype.ofFinite (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run x99)))))))))) (fun j_1 => Int.cast (R := ℝ) (q38 (q49.run x99) j j_1) * Int.cast (R := ℝ) (q50 x99 j_1))))
        (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q9 q11) q22) q26) q37) q49) (@Transfer.tr_std q49.stage Type ℝ) q278 q74 :); have q280 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
        (NSA.Arr J q54) _ q172 _ (fun (x99 : ShelfModel.Sample) => fun (j : q8 (q11.run (q22.run (q26.run (q37.run (q49.run x99)))))) => @HMul.hMul ℝ ℝ ℝ _ (Int.cast (R := ℝ) (q23 (q26.run (q37.run (q49.run x99))) (q27 (q37.run
        (q49.run x99))) j)) (@FMeasure.eval (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run x99))))))) (@FMeasure.count (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run x99))))))) (@Finset.univ (q2 (q6.run (q11.run (q22.run
        (q26.run (q37.run (q49.run x99))))))) (Fintype.ofFinite (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run x99)))))))))) (fun j_1 => Int.cast (R := ℝ) (q38 (q49.run x99) j j_1) * Int.cast (R := ℝ)
        (q50 x99 j_1)))) q180 q279 :); have q281 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 J q73 q172) _ q280 :); have q282 := (Transfer.tr_eq _ _ (hsum fun j => (hsum fun j_1 => hintCast (α := ℝ)
        (ieval q56 j_1) * hintCast (α := ℝ) (ieval (ieval g j_1) j)) * hintCast (α := ℝ) (dot v j)) (hsum fun j => hintCast (α := ℝ) (ieval q56 j) * hsum fun j_1 => hintCast (α := ℝ) (ieval (ieval g j) j_1) * hintCast (α := ℝ)
        (dot v j_1)) _ _ q171 q281 :); have q286 : (∀ (q283 : ShelfModel.Sample), @Eq ℝ (@FMeasure.eval (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run q283))))))) (@FMeasure.count (q2 (q6.run (q11.run (q22.run (q26.run (q37.run
                                         (q49.run q283))))))) (@Finset.univ (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run q283))))))) (Fintype.ofFinite (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run q283)))))))))) (fun
                                         (j : q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run q283))))))) => @HMul.hMul ℝ ℝ ℝ _ (@FMeasure.eval (q8 (q11.run (q22.run (q26.run (q37.run (q49.run q283)))))) (@FMeasure.count (q8
                                         (q11.run (q22.run (q26.run (q37.run (q49.run q283)))))) (@Finset.univ (q8 (q11.run (q22.run (q26.run (q37.run (q49.run q283)))))) (Fintype.ofFinite (q8 (q11.run (q22.run (q26.run (q37.run
                                         (q49.run q283))))))))) (fun j_1 => Int.cast (R := ℝ) (q23 (q26.run (q37.run (q49.run q283))) (q27 (q37.run (q49.run q283))) j_1) * Int.cast (R := ℝ) (q38 (q49.run q283) j_1 j))) (Int.cast (R := ℝ)
                                         (q50 q283 j)))) (@FMeasure.eval (q8 (q11.run (q22.run (q26.run (q37.run (q49.run q283)))))) (@FMeasure.count (q8 (q11.run (q22.run (q26.run (q37.run (q49.run q283)))))) (@Finset.univ (q8 (q11.run
                                         (q22.run (q26.run (q37.run (q49.run q283)))))) (Fintype.ofFinite (q8 (q11.run (q22.run (q26.run (q37.run (q49.run q283))))))))) (fun (j : q8 (q11.run (q22.run (q26.run (q37.run (q49.run q283)))))) =>
                                         @HMul.hMul ℝ ℝ ℝ _ (Int.cast (R := ℝ) (q23 (q26.run (q37.run (q49.run q283))) (q27 (q37.run (q49.run q283))) j)) (@FMeasure.eval (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run q283)))))))
                                         (@FMeasure.count (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run q283))))))) (@Finset.univ (q2 (q6.run (q11.run (q22.run (q26.run (q37.run (q49.run q283))))))) (Fintype.ofFinite (q2 (q6.run
                                         (q11.run (q22.run (q26.run (q37.run (q49.run q283)))))))))) (fun j_1 => Int.cast (R := ℝ) (q38 (q49.run q283) j j_1) * Int.cast (R := ℝ) (q50 q283 j_1)))))) := (fun (q283 : ShelfModel.Sample) =>
        let q284 := (q22.run (q26.run (q37.run (q49.run q283))) :); (@q0 _ (q7 (q11.run q284)) _ (q12 q284) (q13 q284) (q23 (q26.run (q37.run (q49.run q283)))) (q27 (q37.run (q49.run q283))) (q38 (q49.run q283)) (q41 (q49.run q283))
        (q50 q283) :) :); (Transfer.doneBase q49.stage _ (Transfer.finish _ _ q282 q286) :) :); (Transfer.discharge _ _ q52 _ _ q48 q288 :) :); (Transfer.dischargeFixed _ _ q43 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ _ _))) q289 :) :); (Transfer.discharge _ _ q40 _ _ q36 q291 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q14 q22) q292 :) :); (Transfer.discharge _ _ q25 _ _ q21 q294 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage (Type 1) Type) q295 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q10 q297 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage (Type 1) Type) q298 :) :); (Transfer.dischargeProof _ _ _ this _ q5 q300 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q301 :)
      exact Transfer.doneClose _ _ q303); rename_i qc3 qc2 qc1 qc0; clear k I J K route_comp qc3 qc2 qc1 A B v qc0 this i f g; intro K this J this I f i g k v)
  simp [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

set_option maxHeartbeats 4000000 in
lemma route_add [D.Small I] [D.Small J] (A B : D.MatZ I J) (v : Coef k (tgt J)) :
    (route (A+B)).mapCoef v = (route A).mapCoef v + (route B).mapCoef v := by
  have := D.small_hFinite J
  apply coef_ext; intro i
  rw [dot_add]
  suffices (dot ((route (A+B)).mapCoef v) i : ℝˢ) =
      dot ((route A).mapCoef v) i + (dot ((route B).mapCoef v) i : ℝˢ) by exact_mod_cast this
  have e (j) : (A+B).raw i j = A.raw i j + B.raw i j := by simp [MatZ.raw_apply]
  simp_rw [route,mv_real,e]
  generalize A.raw = f; generalize B.raw = g
  (suffices q0 : ∀ {x15 : Type}, ∀ (x16 : Finite x15), ∀ {x17 : Type}, ∀ (x18 : x17 → x15 → ℤ), ∀ (x19 : x17), ∀ (x20 : x17 → x15 → ℤ), ∀ {x21 : font.Tag}, ∀ (x22 : font.Coef x21 x15), @Eq ℝ (@FMeasure.eval x15 (@FMeasure.count x15
     (@Finset.univ x15 (@Fintype.ofFinite x15 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x15⟩, x16⟩)))) (fun j => Int.cast (x18 x19 j + x20 x19 j) * Int.cast (x22 j))) (@HAdd.hAdd ℝ ℝ ℝ _ (@FMeasure.eval x15 (@FMeasure.count x15 (@Finset.univ x15
     (@Fintype.ofFinite x15 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x15⟩, x16⟩)))) (fun j => Int.cast (x18 x19 j) * Int.cast (x22 j))) (@FMeasure.eval x15 (@FMeasure.count x15 (@Finset.univ x15 (@Fintype.ofFinite x15 (HFinset.univ._proof_1
     ⟨⟨PUnit.unit, x15⟩, x16⟩)))) (fun j => Int.cast (x20 x19 j) * Int.cast (x22 j)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q40 := @HMeasure.eval._proof_1 J (HMeasure.count (HFinset.univ J)) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ J)))) fun j => hintCast (ieval (ieval f i) j + ieval (ieval g i) j) * hintCast (dot v j))
      have q120 := @instAddHy._proof_1 ℝ Real.instAdd (hsum fun j => hintCast (ieval (ieval f i) j) * hintCast (dot v j)) (hsum fun j => hintCast (ieval (ieval g i) j) * hintCast (dot v j))
      have q121 := @HMeasure.eval._proof_1 J (HMeasure.count (HFinset.univ J)) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ J)))) fun j => hintCast (ieval (ieval f i) j) * hintCast (dot v j))
      have q184 := @HMeasure.eval._proof_1 J (HMeasure.count (HFinset.univ J)) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ J)))) fun j => hintCast (ieval (ieval g i) j) * hintCast (dot v j))
      have q266 := fun (q1 : ShelfModel.Stage) => have q264 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q4 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q263 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ J _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q10
        (@Transfer.tr_std q5.stage Type ℤ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q261 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q5.stage I q7) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q7 (@Transfer.Prog.models_empty q5.stage) q8 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NSA.Arr J
        (fixed ℤ)) _ (fun i => q2 (q5.run i) → ℤ) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q259 := (fun (q15 : Reidx q5.stage) (q16 : (i : ShelfModel.Sample) → q7 (q15.run i) → q2 (q5.run
        (q15.run i)) → ℤ) (q17 : Rep q15.stage f q16) => have q257 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → q7 (q15.run (q18.run i))) (q20 : Rep q18.stage i q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ I _ (fun i => q7 (q15.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q8 q15) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ J _ (fun i => q2 (q5.run (q15.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q22 (@Transfer.tr_std q18.stage Type ℤ) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (NSA.Arr J (fixed ℤ)) _ (fun i => q2 (q5.run (q15.run (q18.run i))) → ℤ) q21 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q255 := (fun (q27 : Reidx q18.stage)
        (q28 : (i : ShelfModel.Sample) → q7 (q15.run (q18.run (q27.run i))) → q2 (q5.run (q15.run (q18.run (q27.run i)))) → ℤ) (q29 : Rep q27.stage g q28) => have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q18) q27)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage Alphabet font) :); have q253 := (fun (q30 : ShelfModel.Sample → font.Tag) (q31 : Rep q27.stage k q30) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags letters) _ k _ q30 q33 q31 :); have q35 := (@Transfer.Prog.models_push q27.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target)
        (targets letters) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) (tags letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) (tgt J) (fun i =>
        ⟨⟨PUnit.unit, font⟩, q30 i⟩) (fun i => q2 (q5.run (q15.run (q18.run (q27.run i))))) q34 q32 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q35 :); have q251 := (fun (q37 : Reidx q27.stage)
        (q38 : (i : ShelfModel.Sample) → font.Coef (q30 (q37.run i)) (q2 (q5.run (q15.run (q18.run (q27.run (q37.run i))))))) (q39 : Rep q37.stage v q38) => have q42 := (fun (q41 : ShelfModel.Sample) => q6 (q15.run (q18.run (q27.run
        (q37.run q41)))) :); have q43 := (@Transfer.Prog.models_assumeProof q37.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) this
        (fun i => ⟨PUnit.unit, q2 (q5.run (q15.run (q18.run (q27.run (q37.run i)))))⟩) q42 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q15) q18) q27) q37)) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ this) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _
        (fun i => q2 (q5.run (q15.run (q18.run (q27.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q18) q27) q37) :);
        have q46 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (HFinset.univ J) (fun i =>
        ⟨PUnit.unit, q2 (q5.run (q15.run (q18.run (q27.run (q37.run i)))))⟩) (fun (x59 : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q15.run (q18.run (q27.run (q37.run x59)))))) (Fintype.ofFinite (q2 (q5.run (q15.run (q18.run (q27.run
        (q37.run x59)))))))) q45 q44 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 J (HFinset.univ J)) _ q46 :); have q48 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        FMeasure ρ.2) (HMeasure J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (HMeasure.count (HFinset.univ J)) (fun i => ⟨PUnit.unit, q2 (q5.run (q15.run (q18.run (q27.run
        (q37.run i)))))⟩) (fun (x62 : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run (q15.run (q18.run (q27.run (q37.run x62)))))) (@Finset.univ (q2 (q5.run (q15.run (q18.run (q27.run (q37.run x62)))))) (Fintype.ofFinite (q2 (q5.run
        (q15.run (q18.run (q27.run (q37.run x62))))))))) q45 q47 :); have q117 := (fun (q49 : NSA.Obj.El J) (q50 : Reidx q37.stage) (q51 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run (q18.run (q27.run (q37.run (q50.run i)))))))
        (q52 : Rep q50.stage q49 q51) => have q53 := (@instMulHy._proof_1 ℝ Real.instMul (hintCast (ieval (ieval f i) q49 + ieval (ieval g i) q49)) (hintCast (dot v q49)) :); have q54 := (@hintCast._proof_1 ℝ Real.instIntCast (ieval
        (ieval f i) q49 + ieval (ieval g i) q49) :); have q55 := (@instAddHy._proof_1 ℤ Int.instAdd (ieval (ieval f i) q49) (ieval (ieval g i) q49) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _
        (fun i => q2 (q5.run (q15.run (q18.run (q27.run (q37.run (q50.run i))))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q15) q18) q27) q37) q50) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q56 (@Transfer.tr_std q50.stage Type ℤ) :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q7 (q15.run (q18.run (q27.run (q37.run (q50.run i)))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ _ _ I _
        (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q8 q15) q18) q27) q37) q50) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NSA.Arr J (fixed ℤ)) _ (fun i => q2 (q5.run
        (q15.run (q18.run (q27.run (q37.run (q50.run i)))))) → ℤ) q58 (@Transfer.Prog.rep_readType _ _ _ _ _ q57) :); have q60 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q16 q17 q18) q27) q37) q50 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr I (NSA.Arr J (fixed ℤ))) _ f _ (fun i => q16 (q18.run (q27.run (q37.run (q50.run i))))) q59 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ i _ (fun i => q19 (q27.run (q37.run (q50.run i)))) q61 (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i q19 q20 q27) q37) q50) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
        (NSA.Arr J (fixed ℤ)) f i) _ q62 :); have q64 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr J (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (fixed ℤ)) (ieval f i) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q15.run (q18.run (q27.run (q37.run
        (q50.run i))))))⟩, ℤ⟩) (fun i => q16 (q18.run (q27.run (q37.run (q50.run i)))) (q19 (q27.run (q37.run (q50.run i))))) q57 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q49 _ q51 q64 q52 :);
        have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (fixed ℤ) (ieval f i) q49) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval (ieval f i) q49) _ (fun i => q16 (q18.run (q27.run
        (q37.run (q50.run i)))) (q19 (q27.run (q37.run (q50.run i)))) (q51 i)) (@Transfer.Prog.models_empty q50.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr I (NSA.Arr J (fixed ℤ))) _ g _ (fun i =>
        q28 (q37.run (q50.run i))) q59 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q28 q29 q37) q50) :); have q69 := (Rep.reidx (Rep.reidx (Rep.reidx q20 q27) q37) q50 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _
        (fun i => q19 (q27.run (q37.run (q50.run i)))) q68 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (NSA.Arr J (fixed ℤ)) g i) _ q70 :); have q72 := (@Transfer.Prog.models_push q50.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr J (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty J) (fixed ℤ)) (ieval g i) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q15.run (q18.run (q27.run (q37.run (q50.run i))))))⟩, ℤ⟩) (fun i => q28 (q37.run (q50.run i)) (q19 (q27.run (q37.run
        (q50.run i))))) q57 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q49 _ q51 q72 q52 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (fixed ℤ) (ieval g i) q49) _ q73 :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval (ieval g i) q49) _ (fun i => q28 (q37.run (q50.run i)) (q19 (q27.run (q37.run (q50.run i)))) (q51 i)) q67 q74 :); have q76 := (Transfer.Prog.models_push _
        (fun ρ => ℤ) (fixed ℤ) _ (ieval (ieval f i) q49 + ieval (ieval g i) q49) _ (fun i => q16 (q18.run (q27.run (q37.run (q50.run i)))) (q19 (q27.run (q37.run (q50.run i)))) (q51 i) + q28 (q37.run (q50.run i)) (q19 (q27.run (q37.run
        (q50.run i)))) (q51 i)) (@Transfer.Prog.models_empty q50.stage) (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q75) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (ieval (ieval f i) q49 + ieval
        (ieval g i) q49)) _ (fun i => Int.cast (q16 (q18.run (q27.run (q37.run (q50.run i)))) (q19 (q27.run (q37.run (q50.run i)))) (q51 i) + q28 (q37.run (q50.run i)) (q19 (q27.run (q37.run (q50.run i)))) (q51 i)))
        (@Transfer.Prog.models_empty q50.stage) (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q76) :); have q78 := (@hintCast._proof_1 ℝ Real.instIntCast (dot v q49) :); have q109 := (fun (q79 : ShelfModel.Stage) =>
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q79) (@Transfer.tr_std q79 Alphabet font) :); have q107 := (fun
        (q80 : ShelfModel.Sample → font.Tag) (q81 : Rep q79 k q80) => have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags letters) _ k _ q80 q84 q81 :); have q105 := (fun (q82 : ShelfModel.Sample → Type)
        (q83 : Rep q79 J q82) => have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q82 (@Transfer.Prog.models_empty q79) q83 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ q86 :);
        have q88 := (@Transfer.Prog.models_push q79 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) (targets letters) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) (tags letters)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) (tgt J) (fun i => ⟨⟨PUnit.unit, font⟩, q80 i⟩) (fun i => q82 i) q85 q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q88 :); have q103 := (fun (q90 : Reidx q79) (q91 : (i : ShelfModel.Sample) → font.Coef (q80 (q90.run i)) (q82 (q90.run i))) (q92 : Rep q90.stage v q91) => have q101 := (fun (q93 : Reidx q90.stage)
        (q94 : (i : ShelfModel.Sample) → q82 (q90.run (q93.run i))) (q95 : Rep q93.stage q49 q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) (tags letters) _ k _ (fun i => q80 (q90.run (q93.run i)))
        (@Transfer.Prog.models_empty q93.stage) (Rep.reidx (Rep.reidx q81 q90) q93) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q82 (q90.run (q93.run i))) q96 (Rep.reidx
        (Rep.reidx q83 q90) q93) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) (coefs k (tgt J)) _ v _ (fun i => q91 (q93.run i)) q97 (@Rep.reidx _ _ _ v q91 q92 q93) :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q49 _ q94 q98 q95 :); have q100 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q99 (@Transfer.tr_std q93.stage Type ℤ) :);
        (Transfer.doneBase q93.stage _ q100 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q83 q90) q101 :) :); (Transfer.discharge _ _ (coefs k (tgt J)) _ _ q89 q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79
        (Type 1) Type) q105 :) :); (Transfer.dischargeFixed _ _ (tags letters) _ _ (@Transfer.Prog.rep_readType q79 _ _ _ _ (@Transfer.Prog.models_push q79 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q79)
        (@Transfer.tr_std q79 _ _))) q107 :) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) (tags letters) _ k _ (fun i => q30 (q37.run (q50.run i))) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx
        (Rep.reidx q31 q37) q50) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q5.run (q15.run (q18.run (q27.run (q37.run (q50.run i))))))) q110 (@Rep.reidx _ _ _ J _
        (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q18) q27) q37) q50) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) (coefs k (tgt J)) _ v _ (fun i => q38
        (q50.run i)) q111 (@Rep.reidx _ _ _ v q38 q39 q50) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q49 _ q51 q112 q52 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q109) _ q113 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (dot v q49) _ (fun i => q38 (q50.run i) (q51 i)) (@Transfer.Prog.models_empty q50.stage) q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (hintCast (dot v q49)) _ (fun i => Int.cast (q38 (q50.run i) (q51 i))) q77 (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q115) :); (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q116 :) :); have q118 := (opackOn_rep _ _ (fun j => hintCast (ieval
        (ieval f i) j + ieval (ieval g i) j) * hintCast (dot v j)) _ _ (fun i j => Int.cast (q16 (q18.run (q27.run (q37.run i))) (q19 (q27.run (q37.run i))) j + q28 (q37.run i) (q19 (q27.run (q37.run i))) j) * Int.cast (q38 i j))
        (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q18) q27) q37) (@Transfer.tr_std q37.stage Type ℝ) q117 (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ J)))) :);
        have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (NSA.Arr J (fixed ℝ)) _ (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ J)))) fun j => hintCast (ieval (ieval f i) j + ieval
        (ieval g i) j) * hintCast (dot v j)) _ (fun i j => Int.cast (q16 (q18.run (q27.run (q37.run i))) (q19 (q27.run (q37.run i))) j + q28 (q37.run i) (q19 (q27.run (q37.run i))) j) * Int.cast (q38 i j)) q48 q118 :); have q180 := (fun
        (q122 : NSA.Obj.El J) (q123 : Reidx q37.stage) (q124 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run (q18.run (q27.run (q37.run (q123.run i))))))) (q125 : Rep q123.stage q122 q124) => have q126 := (@instMulHy._proof_1 ℝ Real.instMul
        (hintCast (ieval (ieval f i) q122)) (hintCast (dot v q122)) :); have q127 := (@hintCast._proof_1 ℝ Real.instIntCast (ieval (ieval f i) q122) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ J _ (fun i => q2 (q5.run (q15.run (q18.run (q27.run (q37.run (q123.run i))))))) (@Transfer.Prog.models_empty q123.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q15) q18) q27) q37) q123) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q128 (@Transfer.tr_std q123.stage Type ℤ) :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q7 (q15.run (q18.run (q27.run (q37.run (q123.run i)))))) (@Transfer.Prog.models_empty q123.stage) (@Rep.reidx _ _ _ I _
        (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q8 q15) q18) q27) q37) q123) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NSA.Arr J (fixed ℤ)) _ (fun i => q2 (q5.run
        (q15.run (q18.run (q27.run (q37.run (q123.run i)))))) → ℤ) q130 (@Transfer.Prog.rep_readType _ _ _ _ _ q129) :); have q132 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q16 q17 q18) q27) q37) q123 :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr I (NSA.Arr J (fixed ℤ))) _ f _ (fun i => q16 (q18.run (q27.run (q37.run (q123.run i))))) q131 q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ i _ (fun i => q19 (q27.run (q37.run (q123.run i)))) q133 (@Rep.reidx _ I _ i _ (Rep.reidx (Rep.reidx q20 q27) q37) q123) :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (NSA.Arr J
        (fixed ℤ)) f i) _ q134 :); have q136 := (@Transfer.Prog.models_push q123.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr J (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (fixed ℤ)) (ieval f i) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q15.run (q18.run (q27.run (q37.run
        (q123.run i))))))⟩, ℤ⟩) (fun i => q16 (q18.run (q27.run (q37.run (q123.run i)))) (q19 (q27.run (q37.run (q123.run i))))) q129 q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q122 _ q124 q136 q125 :);
        have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (fixed ℤ) (ieval f i) q122) _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval (ieval f i) q122) _ (fun i => q16 (q18.run (q27.run
        (q37.run (q123.run i)))) (q19 (q27.run (q37.run (q123.run i)))) (q124 i)) (@Transfer.Prog.models_empty q123.stage) q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (ieval (ieval f i) q122)) _
        (fun i => Int.cast (q16 (q18.run (q27.run (q37.run (q123.run i)))) (q19 (q27.run (q37.run (q123.run i)))) (q124 i))) (@Transfer.Prog.models_empty q123.stage) (Transfer.Prog.rep_read _ _ _ _ _ q127 _ q139) :);
        have q141 := (@hintCast._proof_1 ℝ Real.instIntCast (dot v q122) :); have q172 := (fun (q142 : ShelfModel.Stage) => have q147 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
        (@Transfer.Prog.models_empty q142) (@Transfer.tr_std q142 Alphabet font) :); have q170 := (fun (q143 : ShelfModel.Sample → font.Tag) (q144 : Rep q142 k q143) => have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag)
        (tags letters) _ k _ q143 q147 q144 :); have q168 := (fun (q145 : ShelfModel.Sample → Type) (q146 : Rep q142 J q145) => have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q145
        (@Transfer.Prog.models_empty q142) q146 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ q149 :); have q151 := (@Transfer.Prog.models_push q142 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ =>
        ρ.1.2.Target) (targets letters) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) (tags letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) (tgt J) (fun i =>
        ⟨⟨PUnit.unit, font⟩, q143 i⟩) (fun i => q145 i) q148 q150 :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q151 :); have q166 := (fun (q153 : Reidx q142)
        (q154 : (i : ShelfModel.Sample) → font.Coef (q143 (q153.run i)) (q145 (q153.run i))) (q155 : Rep q153.stage v q154) => have q164 := (fun (q156 : Reidx q153.stage) (q157 : (i : ShelfModel.Sample) → q145 (q153.run (q156.run i)))
        (q158 : Rep q156.stage q122 q157) => have q159 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) (tags letters) _ k _ (fun i => q143 (q153.run (q156.run i))) (@Transfer.Prog.models_empty q156.stage) (Rep.reidx
        (Rep.reidx q144 q153) q156) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q145 (q153.run (q156.run i))) q159 (Rep.reidx (Rep.reidx q146 q153) q156) :);
        have q161 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) (coefs k (tgt J)) _ v _ (fun i => q154 (q156.run i)) q160 (@Rep.reidx _ _ _ v q154 q155 q156) :); have q162 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) J _ q122 _ q157 q161 q158 :); have q163 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q162 (@Transfer.tr_std q156.stage Type ℤ) :); (Transfer.doneBase q156.stage _ q163 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q146 q153) q164 :) :); (Transfer.discharge _ _ (coefs k (tgt J)) _ _ q152 q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q142 (Type 1) Type) q168 :) :);
        (Transfer.dischargeFixed _ _ (tags letters) _ _ (@Transfer.Prog.rep_readType q142 _ _ _ _ (@Transfer.Prog.models_push q142 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q142) (@Transfer.tr_std q142 _ _))) q170 :) :);
        have q173 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) (tags letters) _ k _ (fun i => q30 (q37.run (q123.run i))) (@Transfer.Prog.models_empty q123.stage) (Rep.reidx (Rep.reidx q31 q37) q123) :);
        have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q5.run (q15.run (q18.run (q27.run (q37.run (q123.run i))))))) q173 (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _
        (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q18) q27) q37) q123) :); have q175 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) (coefs k (tgt J)) _ v _ (fun i => q38 (q123.run i)) q174
        (@Rep.reidx _ _ _ v q38 q39 q123) :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q122 _ q124 q175 q125 :); have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q172) _ q176 :);
        have q178 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (dot v q122) _ (fun i => q38 (q123.run i) (q124 i)) (@Transfer.Prog.models_empty q123.stage) q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (hintCast (dot v q122)) _ (fun i => Int.cast (q38 (q123.run i) (q124 i))) q140 (Transfer.Prog.rep_read _ _ _ _ _ q141 _ q178) :); (Transfer.Prog.rep_read _ _ _ _ _ q126 _ q179 :) :); have q181 := (opackOn_rep _ _
        (fun j => hintCast (ieval (ieval f i) j) * hintCast (dot v j)) _ _ (fun i j => Int.cast (q16 (q18.run (q27.run (q37.run i))) (q19 (q27.run (q37.run i))) j) * Int.cast (q38 i j)) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q15) q18) q27) q37) (@Transfer.tr_std q37.stage Type ℝ) q180 (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ J)))) :); have q182 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (NSA.Arr J
        (fixed ℝ)) _ (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ J)))) fun j => hintCast (ieval (ieval f i) j) * hintCast (dot v j)) _ (fun i j => Int.cast (q16 (q18.run (q27.run (q37.run i))) (q19 (q27.run
        (q37.run i))) j) * Int.cast (q38 i j)) q48 q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsum fun j => hintCast (ieval (ieval f i) j) * hintCast (dot v j)) _ (fun (x71 : ShelfModel.Sample) =>
        @FMeasure.eval (q2 (q5.run (q15.run (q18.run (q27.run (q37.run x71)))))) (@FMeasure.count (q2 (q5.run (q15.run (q18.run (q27.run (q37.run x71)))))) (@Finset.univ (q2 (q5.run (q15.run (q18.run (q27.run (q37.run x71))))))
        (Fintype.ofFinite (q2 (q5.run (q15.run (q18.run (q27.run (q37.run x71))))))))) (fun j => Int.cast (q16 (q18.run (q27.run (q37.run x71))) (q19 (q27.run (q37.run x71))) j) * Int.cast (q38 x71 j)))
        (@Transfer.Prog.models_empty q37.stage) (Transfer.Prog.rep_read _ _ _ _ _ q121 _ q182) :); have q242 := (fun (q185 : NSA.Obj.El J) (q186 : Reidx q37.stage) (q187 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run (q18.run (q27.run
        (q37.run (q186.run i))))))) (q188 : Rep q186.stage q185 q187) => have q189 := (@instMulHy._proof_1 ℝ Real.instMul (hintCast (ieval (ieval g i) q185)) (hintCast (dot v q185)) :); have q190 := (@hintCast._proof_1 ℝ Real.instIntCast
        (ieval (ieval g i) q185) :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q5.run (q15.run (q18.run (q27.run (q37.run (q186.run i)))))))
        (@Transfer.Prog.models_empty q186.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q18) q27) q37) q186) :); have q192 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q191 (@Transfer.tr_std q186.stage Type ℤ) :); have q193 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q7 (q15.run (q18.run
        (q27.run (q37.run (q186.run i)))))) (@Transfer.Prog.models_empty q186.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q8 q15) q18) q27) q37) q186) :);
        have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NSA.Arr J (fixed ℤ)) _ (fun i => q2 (q5.run (q15.run (q18.run (q27.run (q37.run (q186.run i)))))) → ℤ) q193
        (@Transfer.Prog.rep_readType _ _ _ _ _ q192) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr I (NSA.Arr J (fixed ℤ))) _ g _ (fun i => q28 (q37.run (q186.run i))) q194 (@Rep.reidx _ _ _ g _
        (@Rep.reidx _ _ _ g q28 q29 q37) q186) :); have q196 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q19 (q27.run (q37.run (q186.run i)))) q195 (@Rep.reidx _ I _ i _ (Rep.reidx (Rep.reidx q20 q27) q37) q186) :);
        have q197 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (NSA.Arr J (fixed ℤ)) g i) _ q196 :); have q198 := (@Transfer.Prog.models_push q186.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr J
        (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (fixed ℤ)) (ieval g i) (fun i =>
        ⟨⟨PUnit.unit, q2 (q5.run (q15.run (q18.run (q27.run (q37.run (q186.run i))))))⟩, ℤ⟩) (fun i => q28 (q37.run (q186.run i)) (q19 (q27.run (q37.run (q186.run i))))) q192 q197 :); have q199 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) J _ q185 _ q187 q198 q188 :); have q200 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (fixed ℤ) (ieval g i) q185) _ q199 :); have q201 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval
        (ieval g i) q185) _ (fun i => q28 (q37.run (q186.run i)) (q19 (q27.run (q37.run (q186.run i)))) (q187 i)) (@Transfer.Prog.models_empty q186.stage) q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast
        (ieval (ieval g i) q185)) _ (fun i => Int.cast (q28 (q37.run (q186.run i)) (q19 (q27.run (q37.run (q186.run i)))) (q187 i))) (@Transfer.Prog.models_empty q186.stage) (Transfer.Prog.rep_read _ _ _ _ _ q190 _ q201) :);
        have q203 := (@hintCast._proof_1 ℝ Real.instIntCast (dot v q185) :); have q234 := (fun (q204 : ShelfModel.Stage) => have q209 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
        (@Transfer.Prog.models_empty q204) (@Transfer.tr_std q204 Alphabet font) :); have q232 := (fun (q205 : ShelfModel.Sample → font.Tag) (q206 : Rep q204 k q205) => have q210 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag)
        (tags letters) _ k _ q205 q209 q206 :); have q230 := (fun (q207 : ShelfModel.Sample → Type) (q208 : Rep q204 J q207) => have q211 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q207
        (@Transfer.Prog.models_empty q204) q208 :); have q212 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ q211 :); have q213 := (@Transfer.Prog.models_push q204 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ =>
        ρ.1.2.Target) (targets letters) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) (tags letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) (tgt J) (fun i =>
        ⟨⟨PUnit.unit, font⟩, q205 i⟩) (fun i => q207 i) q210 q212 :); have q214 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q213 :); have q228 := (fun (q215 : Reidx q204)
        (q216 : (i : ShelfModel.Sample) → font.Coef (q205 (q215.run i)) (q207 (q215.run i))) (q217 : Rep q215.stage v q216) => have q226 := (fun (q218 : Reidx q215.stage) (q219 : (i : ShelfModel.Sample) → q207 (q215.run (q218.run i)))
        (q220 : Rep q218.stage q185 q219) => have q221 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) (tags letters) _ k _ (fun i => q205 (q215.run (q218.run i))) (@Transfer.Prog.models_empty q218.stage) (Rep.reidx
        (Rep.reidx q206 q215) q218) :); have q222 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q207 (q215.run (q218.run i))) q221 (Rep.reidx (Rep.reidx q208 q215) q218) :);
        have q223 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) (coefs k (tgt J)) _ v _ (fun i => q216 (q218.run i)) q222 (@Rep.reidx _ _ _ v q216 q217 q218) :); have q224 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) J _ q185 _ q219 q223 q220 :); have q225 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q224 (@Transfer.tr_std q218.stage Type ℤ) :); (Transfer.doneBase q218.stage _ q225 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q208 q215) q226 :) :); (Transfer.discharge _ _ (coefs k (tgt J)) _ _ q214 q228 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q204 (Type 1) Type) q230 :) :);
        (Transfer.dischargeFixed _ _ (tags letters) _ _ (@Transfer.Prog.rep_readType q204 _ _ _ _ (@Transfer.Prog.models_push q204 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q204) (@Transfer.tr_std q204 _ _))) q232 :) :);
        have q235 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) (tags letters) _ k _ (fun i => q30 (q37.run (q186.run i))) (@Transfer.Prog.models_empty q186.stage) (Rep.reidx (Rep.reidx q31 q37) q186) :);
        have q236 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q5.run (q15.run (q18.run (q27.run (q37.run (q186.run i))))))) q235 (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _
        (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q18) q27) q37) q186) :); have q237 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) (coefs k (tgt J)) _ v _ (fun i => q38 (q186.run i)) q236
        (@Rep.reidx _ _ _ v q38 q39 q186) :); have q238 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q185 _ q187 q237 q188 :); have q239 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q234) _ q238 :);
        have q240 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (dot v q185) _ (fun i => q38 (q186.run i) (q187 i)) (@Transfer.Prog.models_empty q186.stage) q239 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (hintCast (dot v q185)) _ (fun i => Int.cast (q38 (q186.run i) (q187 i))) q202 (Transfer.Prog.rep_read _ _ _ _ _ q203 _ q240) :); (Transfer.Prog.rep_read _ _ _ _ _ q189 _ q241 :) :); have q243 := (opackOn_rep _ _
        (fun j => hintCast (ieval (ieval g i) j) * hintCast (dot v j)) _ _ (fun i j => Int.cast (q28 (q37.run i) (q19 (q27.run (q37.run i))) j) * Int.cast (q38 i j)) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q15) q18) q27) q37) (@Transfer.tr_std q37.stage Type ℝ) q242 (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ J)))) :); have q244 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (NSA.Arr J
        (fixed ℝ)) _ (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ J)))) fun j => hintCast (ieval (ieval g i) j) * hintCast (dot v j)) _ (fun i j => Int.cast (q28 (q37.run i) (q19 (q27.run (q37.run i))) j) * Int.cast
        (q38 i j)) q48 q243 :); have q245 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsum fun j => hintCast (ieval (ieval g i) j) * hintCast (dot v j)) _ (fun (x76 : ShelfModel.Sample) => @FMeasure.eval (q2 (q5.run (q15.run
        (q18.run (q27.run (q37.run x76)))))) (@FMeasure.count (q2 (q5.run (q15.run (q18.run (q27.run (q37.run x76)))))) (@Finset.univ (q2 (q5.run (q15.run (q18.run (q27.run (q37.run x76)))))) (Fintype.ofFinite (q2 (q5.run (q15.run (q18.run
        (q27.run (q37.run x76))))))))) (fun j => Int.cast (q28 (q37.run x76) (q19 (q27.run (q37.run x76))) j) * Int.cast (q38 x76 j))) q183 (Transfer.Prog.rep_read _ _ _ _ _ q184 _ q244) :); have q246 := (Transfer.tr_eq _ _ (hsum fun j =>
        hintCast (ieval (ieval f i) j + ieval (ieval g i) j) * hintCast (dot v j)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q119) (Transfer.Prog.rep_read _ _ _ _ _ q120 _ q245) :); have q249 := (fun (q247 : ShelfModel.Sample) => @q0 _
        (q6 (q15.run (q18.run (q27.run (q37.run q247))))) (q7 (q15.run (q18.run (q27.run (q37.run q247))))) (q16 (q18.run (q27.run (q37.run q247)))) (q19 (q27.run (q37.run q247))) (q28 (q37.run q247)) (q30 (q37.run q247)) (q38 q247) :);
        (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q246 q249) :) :); (Transfer.discharge _ _ (coefs k (tgt J)) _ _ q36 q251 :) :); (Transfer.dischargeFixed _ _ (tags letters) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ _ _))) q253 :) :); (Transfer.discharge _ _ (NSA.Arr I (NSA.Arr J (fixed ℤ))) _ _ q26 q255 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q8 q15) q257 :) :); (Transfer.discharge _ _ (NSA.Arr I (NSA.Arr J (fixed ℤ))) _ _ q14 q259 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q261 :) :);
        (Transfer.dischargeProof _ _ _ this _ q4 q263 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q264 :)
      exact Transfer.doneClose _ _ q266); rename_i qc1 qc0; clear k I J route_add qc1 qc0 A B v this i e f g; intro J this I f i g k v)
  simp [add_mul,Finset.sum_add_distrib]

lemma route_pick [D.Small I] [D.Small J] (f : I → J) (hf : Legal f)
    (v : Coef k (tgt J)) (i) :
    dot ((route (MatZ.pick D f hf)).mapCoef v) i = dot v (f i) := by
  have := D.small_hFinite J
  suffices (dot ((route (MatZ.pick D f hf)).mapCoef v) i : ℝˢ) =
      (dot v (f i) : ℝˢ) by exact_mod_cast this
  simp_rw [route,mv_real,MatZ.raw_apply,MatZ.pick_entry,apply_ite]
  generalize f i = j
  (suffices q0 : ∀ {J : Type} (this : Finite J) (j : J) {k : font.Tag} (v : font.Coef k J), @Eq Real (@FMeasure.eval J (@FMeasure.count J (@Finset.univ J (@Fintype.ofFinite J (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit J) this))))) fun (j_1 : J) => @HMul.hMul Real Real Real
     (@instHMul Real Real.instMul) (@ite Real (@Eq J j j_1) (Classical.propDecidable (@Eq J j j_1)) (@Int.cast Real Real.instIntCast (@OfNat.ofNat Int (nat_lit 1) (@One.toOfNat1 Int (@AddMonoidWithOne.toOne Int
     (@AddGroupWithOne.toAddMonoidWithOne Int (@Ring.toAddGroupWithOne Int Int.instRing)))))) (@Int.cast Real Real.instIntCast (@OfNat.ofNat Int (nat_lit 0) (@Zero.toOfNat0 Int (@MulZeroClass.toZero Int
     (@instMulZeroClassOfSemiring Int Int.instSemiring)))))) (@Int.cast Real Real.instIntCast (v j_1))) (@Int.cast Real Real.instIntCast (v j)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q12 := tags letters
      let q22 := coefs k (tgt J)
      let q23 := HMeasure.count (HFinset.univ J)
      let q24 := fixed ℝ
      have q25 := @Subring.instSubringClass (NSA.Obj.El (fixed ℤ)) CommRing.toNonAssocCommRing.toNonAssocRing
      have q26 := @SubsemiringClass.addSubmonoidWithOneClass _ _ _ _ (@SubringClass.toSubsemiringClass _ _ _ _ q25)
      have q27 := @AddSubmonoidWithOneClass.toOneMemClass _ _ _ _ q26
      let q28 := @hintCast ℝ _ (@Subtype.val (NSA.Obj.El (fixed ℤ)) (fun x => x ∈ intRing D) 1)
      have q29 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ (@SubringClass.toSubsemiringClass _ _ _ _ q25)
      have q30 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q29
      let q31 := @hintCast ℝ _ (@Subtype.val (NSA.Obj.El (fixed ℤ)) (fun x => x ∈ intRing D) 0)
      let q32 := opackOn (HFinset.pred (HMeasure.supp q23)) fun j_1 => (if j = j_1 then q28 else q31) * hintCast (dot v j_1)
      have q52 := @hintCast._proof_1 ℝ Real.instIntCast (Subtype.val (p := fun (x : NSA.Obj.El (fixed ℤ)) => x ∈ intRing D) (OfNat.ofNat (nat_lit 1)))
      have q55 := @hintCast._proof_1 ℝ Real.instIntCast (Subtype.val (p := fun (x : NSA.Obj.El (fixed ℤ)) => x ∈ intRing D) (OfNat.ofNat (nat_lit 0)))
      have q132 := fun (q103 : ShelfModel.Stage) => have q108 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q103) (@Transfer.tr_std q103 Alphabet font) :);
        have q130 := (fun (q104 : ShelfModel.Sample → font.Tag) (q105 : Rep q103 k q104) => have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q12 _ k _ q104 q108 q105 :); have q128 := (fun (q106 : ShelfModel.Sample → Type)
        (q107 : Rep q103 J q106) => have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q106 (@Transfer.Prog.models_empty q103) q107 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _
        (tgt._proof_1 J) _ q110 :); have q112 := (@Transfer.Prog.models_push q103 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) (targets letters) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) (tgt J) (fun i => ⟨⟨PUnit.unit, font⟩, q104 i⟩) (fun i => q106 i) q109 q111 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q112 :); have q127 := (fun (q114 : Reidx q103) (q115 : (i : ShelfModel.Sample) → font.Coef (q104 (q114.run i)) (q106 (q114.run i))) (q116 : Rep q114.stage v q115) => have q125 := (fun
        (q117 : Reidx q114.stage) (q118 : (i : ShelfModel.Sample) → q106 (q114.run (q117.run i))) (q119 : Rep q117.stage j q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q12 _ k _ (fun i => q104 (q114.run
        (q117.run i))) (@Transfer.Prog.models_empty q117.stage) (Rep.reidx (Rep.reidx q105 q114) q117) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q106 (q114.run
        (q117.run i))) q120 (Rep.reidx (Rep.reidx q107 q114) q117) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q22 _ v _ (fun i => q115 (q117.run i)) q121 (@Rep.reidx _ q22 _ v q115 q116 q117) :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ q118 q122 q119 :); have q124 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q123 (@Transfer.tr_std q117.stage Type ℤ) :);
        (Transfer.doneBase q117.stage _ q124 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q107 q114) q125 :) :); (Transfer.discharge _ _ q22 _ _ q113 q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103
        (Type 1) Type) q128 :) :); (Transfer.dischargeFixed _ _ q12 _ _ (@Transfer.Prog.rep_readType q103 _ _ _ _ (@Transfer.Prog.models_push q103 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q103)
                                      (@Transfer.tr_std q103 _ _))) q130 :)
      have q153 := fun (q1 : ShelfModel.Stage) => have q151 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q4 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q150 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q148 := (fun (q7 : Reidx q5.stage)
        (q8 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run i))) (q9 : Rep q7.stage j q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q5.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage Alphabet font) :); have q146 := (fun (q10 : ShelfModel.Sample → font.Tag) (q11 : Rep q7.stage k q10) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q12 _ k _ q10 q15 q11 :); have q17 := (@Transfer.Prog.models_push q7.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) (targets letters)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) (tgt J) (fun i => ⟨⟨PUnit.unit, font⟩, q10 i⟩) (fun i => q2
        (q5.run (q7.run i))) q16 q14 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q17 :); have q145 := (fun (q19 : Reidx q7.stage) (q20 : (i : ShelfModel.Sample) → font.Coef (q10 (q19.run i)) (q2
        (q5.run (q7.run (q19.run i))))) (q21 : Rep q19.stage v q20) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q5.run (q7.run (q19.run i))))
        (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q19) :); have q35 := (fun (q34 : ShelfModel.Sample) => q6 (q7.run (q19.run q34)) :); have q36 := (@Transfer.Prog.models_assumeProof q19.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) this (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q19.run i)))⟩) q35 q33 :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ this) _ q36 :); have q38 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset J)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (HFinset.univ J) (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q19.run i)))⟩) (fun (x50 : ShelfModel.Sample) => @Finset.univ (q2 (q5.run
        (q7.run (q19.run x50)))) (Fintype.ofFinite (q2 (q5.run (q7.run (q19.run x50)))))) q33 q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 J (HFinset.univ J)) _ q38 :);
        have q40 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) q23 (fun i =>
        ⟨PUnit.unit, q2 (q5.run (q7.run (q19.run i)))⟩) (fun (x52 : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run (q7.run (q19.run x52)))) (@Finset.univ (q2 (q5.run (q7.run (q19.run x52)))) (Fintype.ofFinite (q2 (q5.run (q7.run
        (q19.run x52))))))) q33 q39 :); have q99 := (fun (q41 : NSA.Obj.El J) (q42 : Reidx q19.stage) (q43 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run (q19.run (q42.run i))))) (q44 : Rep q42.stage q41 q43) =>
        let q45 := (if j = q41 then q28 else q31 :); have q46 := (@instMulHy._proof_1 ℝ Real.instMul q45 (hintCast (dot v q41)) :); have q47 := (@ite_internal q24 (j = q41) (Classical.propDecidable (j = q41)) q28 q31 :);
        have q48 := (@icond._proof_1 q24 (truthData (j = q41)) q28 q31 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q24 _ (fun i => ℝ) (@Transfer.Prog.models_empty q42.stage)
        (@Transfer.tr_std q42.stage Type ℝ) :); have q50 := (Transfer.rep_truthData _ _ (@Transfer.tr_eq _ J _ j q41 _ q43 (@Rep.reidx _ J _ j _ (@Rep.reidx _ J _ j q8 q9 q19) q42) q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        Prop) (fixed Prop) _ (truthData (j = q41)) _ (fun i => q8 (q19.run (q42.run i)) = q43 i) q49 q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (Subtype.val (p := fun (x : NSA.Obj.El (fixed ℤ)) =>
        x ∈ intRing D) (OfNat.ofNat (nat_lit 1))) _ (fun i => 1) (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage ℤ 1) :); have q54 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun ρ =>
        ρ.1.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q24) (truthData (j = q41))) q28 (fun i =>
        ⟨⟨PUnit.unit, ℝ⟩, q8 (q19.run (q42.run i)) = q43 i⟩) (fun i => Int.cast 1) q51 (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q53) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (Subtype.val (p := fun (x : NSA.Obj.El
        (fixed ℤ)) => x ∈ intRing D) (OfNat.ofNat (nat_lit 0))) _ (fun i => 0) (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage ℤ 0) :); have q57 := (@Transfer.Prog.models_push q42.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) (fun ρ => ρ.1.1.2) q24 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun ρ => ρ.1.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Prop) (fixed Prop)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q24) (truthData (j = q41))) q28) q31 (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, q8 (q19.run (q42.run i)) = q43 i⟩, Int.cast 1⟩) (fun i => Int.cast 0) q54
        (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q56) :); have q58 := (Transfer.rep_rewrite _ _ _ q47 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q57) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q45 _ (fun i => if q8
        (q19.run (q42.run i)) = q43 i then Int.cast 1 else Int.cast 0) (@Transfer.Prog.models_empty q42.stage) q58 :); have q60 := (@hintCast._proof_1 ℝ Real.instIntCast (dot v q41) :); have q90 := (fun (q61 : ShelfModel.Stage) =>
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q61) (@Transfer.tr_std q61 Alphabet font) :); have q88 := (fun
        (q62 : ShelfModel.Sample → font.Tag) (q63 : Rep q61 k q62) => have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) q12 _ k _ q62 q66 q63 :); have q86 := (fun (q64 : ShelfModel.Sample → Type) (q65 : Rep q61 J q64) =>
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q64 (@Transfer.Prog.models_empty q61) q65 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 J) _ q68 :);
        have q70 := (@Transfer.Prog.models_push q61 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) (targets letters) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) k) (tgt J) (fun i => ⟨⟨PUnit.unit, font⟩, q62 i⟩) (fun i => q64 i) q67 q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q70 :); have q85 := (fun (q72 : Reidx q61) (q73 : (i : ShelfModel.Sample) → font.Coef (q62 (q72.run i)) (q64 (q72.run i))) (q74 : Rep q72.stage v q73) => have q83 := (fun (q75 : Reidx q72.stage)
        (q76 : (i : ShelfModel.Sample) → q64 (q72.run (q75.run i))) (q77 : Rep q75.stage q41 q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q12 _ k _ (fun i => q62 (q72.run (q75.run i)))
        (@Transfer.Prog.models_empty q75.stage) (Rep.reidx (Rep.reidx q63 q72) q75) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q64 (q72.run (q75.run i))) q78 (Rep.reidx
        (Rep.reidx q65 q72) q75) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => font.Coef ρ.1.2 ρ.2) q22 _ v _ (fun i => q73 (q75.run i)) q79 (@Rep.reidx _ q22 _ v q73 q74 q75) :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) J _ q41 _ q76 q80 q77 :); have q82 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.1.2 ρ.2) _ (fixed ℤ) _ q81 (@Transfer.tr_std q75.stage Type ℤ) :); (Transfer.doneBase q75.stage _ q82 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q65 q72) q83 :) :); (Transfer.discharge _ _ q22 _ _ q71 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type 1) Type) q86 :) :); (Transfer.dischargeFixed _ _ q12 _ _
        (@Transfer.Prog.rep_readType q61 _ _ _ _ (@Transfer.Prog.models_push q61 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q61) (@Transfer.tr_std q61 _ _))) q88 :) :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        font.Tag) q12 _ k _ (fun i => q10 (q19.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q11 q19) q42) :); have q92 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q19) q42 :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q5.run (q7.run (q19.run (q42.run i))))) q91 q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
        font.Coef ρ.1.2 ρ.2) q22 _ v _ (fun i => q20 (q42.run i)) q93 (@Rep.reidx _ q22 _ v q20 q21 q42) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q41 _ q43 q94 q44 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q90) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (dot v q41) _ (fun i => q20 (q42.run i) (q43 i)) (@Transfer.Prog.models_empty q42.stage) q96 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (hintCast (dot v q41)) _ (fun i => Int.cast (q20 (q42.run i) (q43 i))) q59 (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q97) :);
        (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q98 :) :); have q100 := (opackOn_rep _ _ (fun j_1 => (if j = j_1 then q28 else q31) * hintCast (dot v j_1)) _ _ (fun i j => (if q8 (q19.run i) = j then Int.cast 1 else Int.cast 0) * Int.cast
        (q20 i j)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q19) (@Transfer.tr_std q19.stage Type ℝ) q99 (HFinset.pred (HMeasure.supp q23)) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (NSA.Arr J q24) _ q32 _
        (fun i j => (if q8 (q19.run i) = j then Int.cast 1 else Int.cast 0) * Int.cast (q20 i j)) q40 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 J q23 q32) _ q101 :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) q12 _ k _ (fun i => q10 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q11 q19) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ J _ (fun i => q2 (q5.run (q7.run (q19.run i)))) q133 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q19) :); have q135 := (Transfer.Prog.models_push _ (fun ρ =>
        font.Coef ρ.1.2 ρ.2) q22 _ v _ q20 q134 q21 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q8 (q19.run i)) q135 (Rep.reidx q9 q19) :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q132) _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (dot v j) _ (fun i => q20 i (q8 (q19.run i))) (@Transfer.Prog.models_empty q19.stage) q137 :);
        have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (dot v j)) _ q138 :); have q140 := (Transfer.tr_eq _ _ (hsum fun j_1 => (if j = j_1 then q28 else q31) * hintCast (dot v j_1)) (hintCast
        (dot v j)) _ _ q102 q139 :); have q143 := (fun (q141 : ShelfModel.Sample) => @q0 _ (q6 (q7.run (q19.run q141))) (q8 (q19.run q141)) (q10 (q19.run q141)) (q20 q141) :); (Transfer.doneBase q19.stage _
        (Transfer.finish _ _ q140 q143) :) :); (Transfer.discharge _ _ q22 _ _ q18 q145 :) :); (Transfer.dischargeFixed _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ _ _))) q146 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q5) q148 :) :); (Transfer.dischargeProof _ _ _ this _ q4 q150 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q151 :)
      exact Transfer.doneClose _ _ q153); rename_i qc0; clear k J route_pick qc0 f hf v this j; intro J this j k v)
  simp

/-- Layout with that action. -/
def pipes : Layout (budget p) (Little.sig D) where
  port := port
  eye := eye
  sense_eye := valid_eye p
  route := route
  safe_route f _ v := route_safe f v
  legal_port := legal_port
  legal_eye := legal_eye
  legal_route := by
    change Legal (fun A B : Wire D => fun f : Arr A B => route f)
    exact fun I =>
            plot_fun fun J r x a =>
              plot_fun fun J_1 r x_1 a =>
                plot_fun fun J_2 r_1 x_2 a =>
                  Plot.app
                    (Plot.app
                      (Plot.app
                        (Plot.app
                          (Plot.app (legal_route J_2)
                            (Plot.app (Wire.legal_ix J_2)
                              (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                                (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                          (Plot.app (Wire.legal_ix J_2)
                            (Plot.app (Plot.asLegal ‹Plot x› J_2)
                              (Plot.app (legal_ieval_const r J_2)
                                (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))
                        (plot_proof fun i => (x_1 (ieval r_1 i)).small))
                      (plot_proof fun i => (x (ieval r (ieval r_1 i))).small))
                    ‹Plot x_2›
  route_id v := coef_ext fun i => route_pick (fun i => i) (by exact fun I => plot_fun fun J r x a => ‹Plot x›) v i
  route_comp A B _ v := route_comp A B v
  route_add A B _ v := route_add A B v
  route_faithful := by
    intro J _ W h k v e
    apply coef_ext; intro j
    rw [dot_zero]
    obtain ⟨i,i',rfl⟩ := slot_cases W h j
    have z : (route (Little.eval W i)).mapCoef v = 0 := e i
    rw [Little.eval_eq_pick h] at z
    have z1 := congrArg (fun x => dot x i') z
    simp only [route_pick,dot_zero] at z1
    exact z1

end OAI.NumberTheory.EllipticRank.PlateBuild
