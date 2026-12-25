-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Engine.Localize

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

variable {s : AlphabetH} {a b : Target s}
variable {I : NSA.Obj}

open Classical

def Key.mk (k : Tag s) (t : ℝˢ) (i : Store s) : Key s := Transfer.Prog.read ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × (delta% ρ.2).Tag) × ℝ) × Alphabet.Store (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Alphabet.Key
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => { tag := (delta% (delta% (delta% ρ.1).1).2), time := (delta% (delta% ρ.1).2), store := (delta% ρ.2) }) (Transfer.Prog.push
  ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × (delta% ρ.2).Tag) × ℝ) (fun ρ => Alphabet.Store (delta% (delta% (delta% ρ.1).1).2)) (stores s) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × (delta% ρ.2).Tag) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => (delta% ρ.2).Tag) (tags s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) k) t) i) (keys s) (by
                                                             (set_option backward.isDefEq.respectTransparency false in
                                                              have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q22 := (fun (q4 : Reidx q1)
                                                                (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Tag) (q6 : Rep q4.stage k q5) => have q20 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage t q7) => have q18 := (fun
                                                                (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q9.run i)))) (q11 : Rep q9.stage i q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q4) q9) :);
                                                                have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags s) _ k _ (fun i => q5 (q9.run i)) q12 (Rep.reidx q6 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                ℝ) (fixed ℝ) _ t _ (fun i => q7 (q9.run i)) q13 (Rep.reidx q8 q9) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.1.2)
                                                                (stores s) _ i _ q10 q14 q11 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q12 :); have q17 := (@Transfer.Prog.fits q9.stage
                                                                ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) × ℝ) × Alphabet.Store ρ.1.1.2) (fun ρ => Alphabet.Key ρ.1.1.1.2) (fun ρ =>
                                                                { tag := ρ.1.1.2, time := ρ.1.2, store := ρ.2 }) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) × ℝ) (fun ρ => Alphabet.Store ρ.1.1.2) (stores s)
                                                                (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) (tags s)
                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) k) t) i) (keys s) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q9.run i))⟩, q5
                                                                (q9.run i)⟩, q7 (q9.run i)⟩, q10 i⟩) q15 q16 :); (Transfer.doneBase q9.stage _ q17 :) :); (Transfer.discharge _ _ (stores s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                (@Transfer.tr_std q4.stage Type ℝ) q20 :) :); (Transfer.discharge _ _ (tags s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q24 :)
                                                              exact Transfer.doneClose _ _ q26))

namespace Expr

def support (x : Expr a) : HFinset (keys s) := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × (delta% ρ.2).Target) × Alphabet.Expr (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Finset (Alphabet.Key
  (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => DFinsupp.support (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × (delta% ρ.2).Target) (fun ρ => Alphabet.Expr (delta% (delta% ρ.1).2) (delta% ρ.2)) (exprs a)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => (delta% ρ.2).Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) x) (HFinset (keys s)) (by
                                                   (set_option backward.isDefEq.respectTransparency false in
                                                    have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                                      (q4.run i)).Target) (q6 : Rep q4.stage a q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i))
                                                      (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ q5 q7 q6 :);
                                                      have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q8 :); have q17 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q4.run
                                                      (q10.run i))) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q10.run i)))
                                                      (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q5
                                                      (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ x _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _
                                                      (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) _ (HFinset (keys s)) _ q15 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                      (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q13))) :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _
                                                      (exprs a) _ _ q9 q17 :) :); (Transfer.discharge _ _ (targets s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                                      (@Transfer.Prog.models_empty q1) q3)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q20 :)
                                                    exact Transfer.doneClose _ _ q22))

def sum (t : HFinset I) (x : I ⟶ᵢ exprs a) : Expr a :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × (delta% ρ.2).Target) × Finset (delta% (delta% (delta% ρ.1).1).2)) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → Alphabet.Expr
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (fun ρ => Alphabet.Expr (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ∑ i ∈ (delta% (delta% ρ.1).2), (delta% ρ.2) i)
    (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × (delta% ρ.2).Target) × Finset (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Alphabet.Expr
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (Arr I (exprs a)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × (delta% ρ.2).Target) (fun ρ => Finset (delta% (delta% (delta% ρ.1).1).2)) (HFinset I)
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Alphabet) (fun ρ => (delta% ρ.2).Target) (targets s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Alphabet) (fixed Alphabet) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) s) a) t) x) (exprs a) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q36 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage t q5) =>
         have q34 := (fun (q7 : ShelfModel.Sample → Alphabet) (q8 : Rep q4.stage s q7) => have q32 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → (q7 (q9.run i)).Target) (q11 : Rep q9.stage a q10) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q4.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q4) q9) :);
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q7 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q8 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.2.Target) (targets s) _ a _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _
         (exprs a) _ (fun i => Alphabet.Expr (q7 (q9.run i)) (q10 i)) q12 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q30 := (fun (q18 : Reidx q9.stage) (q19 : (i : ShelfModel.Sample) → q2
         (q4.run (q9.run (q18.run i))) → Alphabet.Expr (q7 (q9.run (q18.run i))) (q10 (q18.run i))) (q20 : Rep q18.stage x q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2
         (q4.run (q9.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q9) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q7 (q9.run
         (q18.run i))) q21 (Rep.reidx (Rep.reidx q8 q9) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q10 (q18.run i)) q22 (Rep.reidx q11 q18) :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ t _ (fun i => q5 (q9.run (q18.run i))) q23 (Rep.reidx (Rep.reidx q6 q9) q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) (Arr I (exprs a)) _ x _ q19 q24 q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q7 (q9.run (q18.run i)))
         (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q8 q9) q18) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q10 (q18.run i)) q26 (Rep.reidx q11 q18) :);
         have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q27 :); have q29 := (@Transfer.Prog.fits q18.stage
         ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) × (ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2)) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ∑ i ∈ ρ.1.2, ρ.2 i) (Transfer.Prog.push
         ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) (Arr I (exprs a)) (Transfer.Prog.push
         ((ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × ρ.2.Target) (fun ρ => Finset ρ.1.1.2) (HFinset I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type _) (fun ρ => Alphabet) (fixed Alphabet) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) s) a) t) x) (exprs a) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run
         (q9.run (q18.run i)))⟩, q7 (q9.run (q18.run i))⟩, q10 (q18.run i)⟩, q5 (q9.run (q18.run i))⟩, q19 i⟩) q25 q28 :); (Transfer.doneBase q18.stage _ q29 :) :); (Transfer.discharge _ _ (Arr I (exprs a)) _ _ q17 q30 :) :);
         (Transfer.discharge _ _ (targets s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ q7 (@Transfer.Prog.models_empty _) q8)) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q4.stage (Type 2) Alphabet) q34 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
         (@Transfer.Prog.models_empty q1) q3)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q38 :)
       exact Transfer.doneClose _ _ q40))

@[simp] theorem mem_support {j : Key s} {x : Expr a} :
    j ∈ x.support ↔ x.row j.tag j.time j.store ≠ 0 := by
  (suffices q0 : ∀ {x5 : Alphabet}, ∀ {x6 : x5.Target}, ∀ {x7 : Alphabet.Expr x5 x6}, ∀ {x8 : Alphabet.Key x5}, @Iff (x8 ∈ DFinsupp.support x7) (@Not (@Eq (x5.Coef x8.tag x6) (@DFunLike.coe (Alphabet.Expr x5 x6) (Alphabet.Key x5) (fun k =>
     x5.Coef k.tag x6) _ x7 (@Alphabet.Key.mk x5 x8.tag x8.time x8.store)) 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q40 := fun (q19 : ShelfModel.Stage) => have q38 := (fun (q20 : ShelfModel.Sample → Alphabet) (q21 : Rep q19 s q20) => have q36 := (fun (q22 : Reidx q19) (q23 : (i : ShelfModel.Sample) → (q20 (q22.run i)).Target)
        (q24 : Rep q22.stage a q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q20 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q21 q22) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ q23 q25 q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q26 :); have q35 := (fun (q28 : Reidx q22.stage)
        (q29 : (i : ShelfModel.Sample) → Alphabet.Expr (q20 (q22.run (q28.run i))) (q23 (q28.run i))) (q30 : Rep q28.stage x q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q20 (q22.run
        (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q21 q22) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q23 (q28.run i)) q31 (Rep.reidx q24 q28) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ x _ q29 q32 q30 :); have q34 := (Transfer.Prog.fits _ (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) _ (HFinset
        (keys s)) _ q33 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q31))) :);
        (Transfer.doneBase q28.stage _ q34 :) :); (Transfer.discharge _ _ (exprs a) _ _ q27 q35 :) :); (Transfer.discharge _ _ (targets s) _ _ (@Transfer.Prog.rep_readType q19 _ _ _ _ (@Transfer.Prog.models_push q19
        (PUnit.{1}) _ _ _ s _ q20 (@Transfer.Prog.models_empty q19) q21)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 2) Alphabet) q38 :)
      have q47 := @row._proof_1 s a x (Key.tag j) (Key.time j) (Key.store j)
      have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q65 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Target) (q6 : Rep q4.stage a q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target)
        (targets s) _ a _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q8 :); have q64 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q4.run (q10.run i)))
        (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q62 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → Alphabet.Key (q2 (q4.run (q10.run (q13.run i))))) (q15 : Rep q13.stage j q14) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys s) _ (fun i => Alphabet.Key (q2 (q4.run (q10.run
        (q13.run i))))) (@Transfer.Prog.models_empty q13.stage) q17 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q5 (q10.run (q13.run i))) q16 (Rep.reidx (Rep.reidx q6 q10) q13) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ x _ (fun i => q11 (q13.run i)) q41 (Rep.reidx q12 q13) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q42 :);
        have q44 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset (keys s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys s))
        (support x) (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q10.run (q13.run i))))⟩) (fun i => DFinsupp.support (q11 (q13.run i))) q18 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (keys s) _ j _ q14 q44 q15 :);
        have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.2) (keys s) _ j _ q14 q16 q15 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Key.tag._proof_1 s j) _ q48 :); have q50 := (@Transfer.Prog.models_push q13.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2.Tag) (tags s) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) a) x) (Key.tag j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q13.run i)))⟩, q5 (q10.run (q13.run i))⟩, q11 (q13.run i)⟩) (fun i => (q14 i).tag) q42 q49 :);
        have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.time._proof_1 s j) _ q48 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Key.time j) _ (fun i => (q14 i).time) q50 q51 :);
        have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.store._proof_1 s j) _ q48 :); have q54 := (@Transfer.Prog.models_push q13.stage
        ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) × ρ.1.1.2.Tag) × ℝ) (fun ρ => Alphabet.Store ρ.1.1.1.1.2) (stores s) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) × ρ.1.1.2.Tag) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ =>
        ρ.1.1.2.Tag) (tags s) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets s)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) x) (Key.tag j)) (Key.time j)) (Key.store j) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q13.run i)))⟩, q5 (q10.run (q13.run i))⟩, q11
        (q13.run i)⟩, (q14 i).tag⟩, (q14 i).time⟩) (fun i => (q14 i).store) q52 q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@instZeroCoef._proof_1 s (Key.tag j) a) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q16 q49) (Rep.reidx (Rep.reidx q6 q10) q13)) :); have q56 := (Transfer.tr_eq _ _ (row x (Key.tag j) (Key.time j) (Key.store j)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q54) q55 :);
        have q57 := (Transfer.tr_iff _ _ _ _ q46 (Transfer.tr_not _ _ q56) :); have q60 := (fun (q58 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q13.run q58)))) (q5 (q10.run (q13.run q58))) (q11 (q13.run q58)) (q14 q58) :);
        (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q57 q60) :) :); (Transfer.discharge _ _ (keys s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ s _ (Rep.reidx q3 q4) q10))) q62 :) :); (Transfer.discharge _ _ (exprs a) _ _ q9 q64 :) :); (Transfer.discharge _ _ (targets s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q67 :)
      exact Transfer.doneClose _ _ q69); clear s a mem_support j x; intro s a x j); exact DFinsupp.mem_support_toFun x j

theorem mk_mem_support {k : Tag s} {t : ℝˢ} {i} {x : Expr a} :
    Key.mk k t i ∈ x.support ↔ x.row k t i ≠ 0 := by
  (suffices q0 : ∀ {s : Alphabet} {a : s.Target} {x : Alphabet.Expr s a} {k : s.Tag} {t : ℝ} {i : Alphabet.Store s}, { tag := k, time := t, store := i } ∈ DFinsupp.support x ↔ ¬DFunLike.coe x { tag := k, time := t, store := i } = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q45 := fun (q24 : ShelfModel.Stage) => have q43 := (fun (q25 : ShelfModel.Sample → Alphabet) (q26 : Rep q24 s q25) => have q41 := (fun (q27 : Reidx q24) (q28 : (i : ShelfModel.Sample) → (q25 (q27.run i)).Target)
        (q29 : Rep q27.stage a q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q25 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q26 q27) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q31 :); have q40 := (fun (q33 : Reidx q27.stage)
        (q34 : (i : ShelfModel.Sample) → Alphabet.Expr (q25 (q27.run (q33.run i))) (q28 (q33.run i))) (q35 : Rep q33.stage x q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q25 (q27.run
        (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q26 q27) q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q28 (q33.run i)) q36 (Rep.reidx q29 q33) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ x _ q34 q37 q35 :); have q39 := (Transfer.Prog.fits _ (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) _ (HFinset
        (keys s)) _ q38 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q36))) :);
        (Transfer.doneBase q33.stage _ q39 :) :); (Transfer.discharge _ _ (exprs a) _ _ q32 q40 :) :); (Transfer.discharge _ _ (targets s) _ _ (@Transfer.Prog.rep_readType q24 _ _ _ _ (@Transfer.Prog.models_push q24
        (PUnit.{1}) _ _ _ s _ q25 (@Transfer.Prog.models_empty q24) q26)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 2) Alphabet) q43 :)
      have q77 := fun (q52 : ShelfModel.Stage) => have q75 := (fun (q53 : ShelfModel.Sample → Alphabet) (q54 : Rep q52 s q53) => have q73 := (fun (q55 : Reidx q52) (q56 : (i : ShelfModel.Sample) → (q53 (q55.run i)).Tag)
        (q57 : Rep q55.stage k q56) => have q71 := (fun (q58 : ShelfModel.Sample → ℝ) (q59 : Rep q55.stage t q58) => have q69 := (fun (q60 : Reidx q55.stage) (q61 : (i : ShelfModel.Sample) → Alphabet.Store (q53 (q55.run (q60.run i))))
        (q62 : Rep q60.stage i q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q53 (q55.run (q60.run i))) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx (Rep.reidx q54 q55) q60) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags s) _ k _ (fun i => q56 (q60.run i)) q63 (Rep.reidx q57 q60) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ (fun i => q58 (q60.run i)) q64
        (Rep.reidx q59 q60) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.1.2) (stores s) _ i _ q61 q65 q62 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q63 :);
        have q68 := (@Transfer.Prog.fits q60.stage ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) × ℝ) × Alphabet.Store ρ.1.1.2) (fun ρ => Alphabet.Key ρ.1.1.1.2) (fun ρ => { tag := ρ.1.1.2, time := ρ.1.2, store := ρ.2 })
        (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) × ℝ) (fun ρ => Alphabet.Store ρ.1.1.2) (stores s) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Tag) (tags s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) k) t) i) (keys s) (fun i => ⟨⟨⟨⟨PUnit.unit, q53 (q55.run (q60.run i))⟩, q56
        (q60.run i)⟩, q58 (q60.run i)⟩, q61 i⟩) q66 q67 :); (Transfer.doneBase q60.stage _ q68 :) :); (Transfer.discharge _ _ (stores s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q52 _ _ s q53 q54 q55))) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage Type ℝ) q71 :) :); (Transfer.discharge _ _ (tags s) _ _
        (@Transfer.Prog.rep_readType q52 _ _ _ _ (@Transfer.Prog.models_push q52 (PUnit.{1}) _ _ _ s _ q53 (@Transfer.Prog.models_empty q52) q54)) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 2) Alphabet) q75 :)
      have q104 := fun (q1 : ShelfModel.Stage) => have q102 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q100 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Target)
        (q6 : Rep q4.stage a q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q8 :); have q99 := (fun (q10 : Reidx q4.stage)
        (q11 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q4.run (q10.run i))) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q97 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → (q2 (q4.run (q10.run
        (q13.run i)))).Tag) (q15 : Rep q13.stage k q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q10) q13) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q18 :); have q95 := (fun (q16 : ShelfModel.Sample → ℝ) (q17 : Rep q13.stage t q16) => have q94 := (fun
        (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q10.run (q13.run (q20.run i)))))) (q22 : Rep q20.stage i q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) _ (keys s) _ (fun i => Alphabet.Key (q2 (q4.run (q10.run (q13.run (q20.run i)))))) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
        (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) q20))) :); have q46 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) q20 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q10.run (q13.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q46 :); have q48 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q5 (q10.run (q13.run (q20.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q13) q20) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2)
        (exprs a) _ x _ (fun i => q11 (q13.run (q20.run i))) q48 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q11 q12 q13) q20) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q49 :);
        have q51 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset (keys s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys s))
        (support x) (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q10.run (q13.run (q20.run i)))))⟩) (fun i => DFinsupp.support (q11 (q13.run (q20.run i)))) q23 q50 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag)
        (tags s) _ k _ (fun i => q14 (q20.run i)) q47 (@Rep.reidx _ _ _ k q14 q15 q20) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ (fun i => q16 (q20.run i)) q78 (Rep.reidx q17 q20) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.1.2) (stores s) _ i _ q21 q79 q22 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ q80 :);
        have q82 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => ρ.1.2) (keys s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset (keys s))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys s)) (support x)) (Key.mk k t i) (fun i => ⟨⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q10.run (q13.run
        (q20.run i)))))⟩, DFinsupp.support (q11 (q13.run (q20.run i)))⟩) (fun i => { tag := q14 (q20.run i), time := q16 (q20.run i), store := q21 i }) q51 q81 :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q82 :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Tag) (tags s) _ k _ (fun i => q14 (q20.run i)) q49 (@Rep.reidx _ _ _ k q14 q15 q20) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ (fun i => q16
        (q20.run i)) q84 (Rep.reidx q17 q20) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.1.1.1.2) (stores s) _ i _ q21 q85 q22 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _
        (@row._proof_1 s a x k t i) _ q86 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@instZeroCoef._proof_1 s k a) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ _ q78 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q13) q20)) :);
        have q89 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ (row x k t i) _ _ _ q87 q88) :); have q92 := (fun (q90 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q13.run (q20.run q90))))) (q5 (q10.run (q13.run (q20.run q90)))) (q11
        (q13.run (q20.run q90))) (q14 (q20.run q90)) (q16 (q20.run q90)) (q21 q90) :); have q93 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q83 q89) q92 :); (Transfer.doneBase q20.stage _ q93 :) :); (Transfer.discharge _ _
        (stores s) _ _ q19 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℝ) q95 :) :); (Transfer.discharge _ _ (tags s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s _ (Rep.reidx q3 q4) q10))) q97 :) :); (Transfer.discharge _ _ (exprs a) _ _ q9 q99 :) :); (Transfer.discharge _ _ (targets s) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q102 :)
      exact Transfer.doneClose _ _ q104); clear s a mk_mem_support k t i x; intro s a x k t i); simp

@[simp] theorem support_zero : (0 : Expr a).support = ⊥ := by (suffices q0 : ∀ {s : Alphabet} {a : s.Target}, DFinsupp.support (β := fun (k : Alphabet.Key s) => s.Coef k.tag a) (OfNat.ofNat (nat_lit 0)) = ∅ from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have q28 := fun (q7 : ShelfModel.Stage) => have q26 := (fun (q8 : ShelfModel.Sample → Alphabet) (q9 : Rep q7 s q8) => have q24 := (fun (q10 : Reidx q7)
                                                                    (q11 : (i : ShelfModel.Sample) → (q8 (q10.run i)).Target) (q12 : Rep q10.stage a q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
                                                                    (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target)
                                                                    (targets s) _ a _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q14 :); have q23 := (fun (q16 : Reidx q10.stage)
                                                                    (q17 : (i : ShelfModel.Sample) → Alphabet.Expr (q8 (q10.run (q16.run i))) (q11 (q16.run i))) (q18 : @Rep q16.stage (exprs a) (fun i => Alphabet.Expr (q8 (q10.run
                                                                    (q16.run i))) (q11 (q16.run i))) 0 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q8 (q10.run (q16.run i)))
                                                                    (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q9 q10) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i =>
                                                                    q11 (q16.run i)) q19 (Rep.reidx q12 q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ 0 _ q17 q20 q18 :);
                                                                    have q22 := (Transfer.Prog.fits _ (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) _ (HFinset (keys s)) _ q21 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q19))) :);
                                                                    (Transfer.doneBase q16.stage _ q22 :) :); (Transfer.discharge _ _ (exprs a) _ _ q15 q23 :) :); (Transfer.discharge _ _ (targets s) _ _
                                                                    (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ s _ q8 (@Transfer.Prog.models_empty q7) q9)) q24 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Alphabet) q26 :)
                                                                  have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q40 := (fun (q4 : Reidx q1)
                                                                    (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Target) (q6 : Rep q4.stage a q5) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
                                                                    (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target)
                                                                    (targets s) _ a _ q5 q29 q6 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instZeroExpr._proof_1 s a) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ 0 _ (fun i => 0) q30 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q32 :);
                                                                    have q34 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys s) _ (fun i => Alphabet.Key (q2 (q4.run i)))
                                                                    (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q29) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                    (@HFinset.instEmptyCollectionEl._proof_1 (keys s)) _ q34 :); have q36 := (Transfer.tr_eq _ _ (@support s a 0) _ _ _ q33 q35 :); have q38 := (fun
                                                                    (q37 : ShelfModel.Sample) => @q0 (q2 (q4.run q37)) (q5 q37) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q36 q38) :) :); (Transfer.discharge _ _ (targets s) _ _
                                                                    (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q40 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q42 :)
                                                                  exact Transfer.doneClose _ _ q44); clear s a support_zero; intro s a); simp

variable (x y : Expr a)

theorem support_neg : (-x).support = x.support := by (suffices q0 : ∀ {s : Alphabet} {a : s.Target} (x : Alphabet.Expr s a), DFinsupp.support (-x) = DFinsupp.support x from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         let q7 := targets s
                                                         have q35 := fun (q14 : ShelfModel.Stage) => have q33 := (fun (q15 : ShelfModel.Sample → Alphabet) (q16 : Rep q14 s q15) => have q31 := (fun (q17 : Reidx q14)
                                                           (q18 : (i : ShelfModel.Sample) → (q15 (q17.run i)).Target) (q19 : Rep q17.stage a q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
                                                           (fun i => q15 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q16 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q18 q20 q19 :);
                                                           have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q21 :); have q30 := (fun (q23 : Reidx q17.stage) (q24 : (i : ShelfModel.Sample) → Alphabet.Expr (q15
                                                           (q17.run (q23.run i))) (q18 (q23.run i))) (q25 : Rep q23.stage (-x) q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q15
                                                           (q17.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q16 q17) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _
                                                           (fun i => q18 (q23.run i)) q26 (Rep.reidx q19 q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ (-x) _ q24 q27 q25 :);
                                                           have q29 := (Transfer.Prog.fits _ (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) _ (HFinset (keys s)) _ q28 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q26))) :);
                                                           (Transfer.doneBase q23.stage _ q29 :) :); (Transfer.discharge _ _ (exprs a) _ _ q22 q30 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q14 _ _ _ _
                                                           (@Transfer.Prog.models_push q14 (PUnit.{1}) _ _ _ s _ q15 (@Transfer.Prog.models_empty q14) q16)) q31 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Alphabet) q33 :)
                                                         have q63 := fun (q42 : ShelfModel.Stage) => have q61 := (fun (q43 : ShelfModel.Sample → Alphabet) (q44 : Rep q42 s q43) => have q59 := (fun (q45 : Reidx q42)
                                                           (q46 : (i : ShelfModel.Sample) → (q43 (q45.run i)).Target) (q47 : Rep q45.stage a q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
                                                           (fun i => q43 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q44 q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q46 q48 q47 :);
                                                           have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q49 :); have q58 := (fun (q51 : Reidx q45.stage) (q52 : (i : ShelfModel.Sample) → Alphabet.Expr (q43
                                                           (q45.run (q51.run i))) (q46 (q51.run i))) (q53 : Rep q51.stage x q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q43 (q45.run
                                                           (q51.run i))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx q44 q45) q51) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q46
                                                           (q51.run i)) q54 (Rep.reidx q47 q51) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ x _ q52 q55 q53 :);
                                                           have q57 := (Transfer.Prog.fits _ (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) _ (HFinset (keys s)) _ q56 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q51.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q54))) :);
                                                           (Transfer.doneBase q51.stage _ q57 :) :); (Transfer.discharge _ _ (exprs a) _ _ q50 q58 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q42 _ _ _ _
                                                           (@Transfer.Prog.models_push q42 (PUnit.{1}) _ _ _ s _ q43 (@Transfer.Prog.models_empty q42) q44)) q59 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 2) Alphabet) q61 :)
                                                         have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q71 := (fun (q4 : Reidx q1)
                                                           (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Target) (q6 : Rep q4.stage a q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2
                                                           (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q5 q8 q6 :);
                                                           have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q9 :); have q70 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Alphabet.Expr (q2
                                                           (q4.run (q11.run i))) (q5 (q11.run i))) (q13 : Rep q11.stage x q12) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run
                                                           (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5
                                                           (q11.run i)) q36 (Rep.reidx q6 q11) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ x _ q12 q37 q13 :);
                                                           have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegExpr._proof_1 s a x) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ (-x) _
                                                           (fun i => -q12 i) q37 q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q40 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (Transfer.doneClose _ _ q63) _ q38 :); have q65 := (Transfer.tr_eq _ _ (support (-x)) (support x) _ _ q41 q64 :); have q68 := (fun (q66 : ShelfModel.Sample) => @q0 (q2 (q4.run
                                                           (q11.run q66))) (q5 (q11.run q66)) (q12 q66) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q65 q68) :) :); (Transfer.discharge _ _ (exprs a) _ _ q10 q70 :) :);
                                                           (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q71 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q73 :)
                                                         exact Transfer.doneClose _ _ q75); clear s a x support_neg; intro s a x); simp

theorem support_add : (x+y).support ≤ x.support ⊔ y.support := by
  (suffices q0 : ∀ {s : Alphabet} {a : s.Target} (x y : Alphabet.Expr s a) ⦃i : Alphabet.Key s⦄, i ∈ DFinsupp.support (x + y) → i ∈ DFinsupp.support x ∪ DFinsupp.support y from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := targets s
      let q14 := exprs a
      let q44 := HFinset (keys s)
      have q51 := fun (q29 : ShelfModel.Stage) => have q49 := (fun (q30 : ShelfModel.Sample → Alphabet) (q31 : Rep q29 s q30) => have q47 := (fun (q32 : Reidx q29) (q33 : (i : ShelfModel.Sample) → (q30 (q32.run i)).Target)
        (q34 : Rep q32.stage a q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q30 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q31 q32) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q33 q35 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q36 :); have q46 := (fun (q38 : Reidx q32.stage)
        (q39 : (i : ShelfModel.Sample) → Alphabet.Expr (q30 (q32.run (q38.run i))) (q33 (q38.run i))) (q40 : Rep q38.stage (x + y) q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q30
        (q32.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q31 q32) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q33 (q38.run i)) q41 (Rep.reidx q34 q38) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q14 _ (x + y) _ q39 q42 q40 :); have q45 := (Transfer.Prog.fits _ (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) _ q44 _ q43
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q41))) :); (Transfer.doneBase q38.stage _ q45 :) :);
        (Transfer.discharge _ _ q14 _ _ q37 q46 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q29 _ _ _ _ (@Transfer.Prog.models_push q29 (PUnit.{1}) _ _ _ s _ q30 (@Transfer.Prog.models_empty q29) q31)) q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Alphabet) q49 :)
      have q61 := @HFinset.instUnionEl._proof_1 (keys s) (support x) (support y)
      have q83 := fun (q62 : ShelfModel.Stage) => have q81 := (fun (q63 : ShelfModel.Sample → Alphabet) (q64 : Rep q62 s q63) => have q79 := (fun (q65 : Reidx q62) (q66 : (i : ShelfModel.Sample) → (q63 (q65.run i)).Target)
        (q67 : Rep q65.stage a q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q63 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q64 q65) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q66 q68 q67 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q69 :); have q78 := (fun (q71 : Reidx q65.stage)
        (q72 : (i : ShelfModel.Sample) → Alphabet.Expr (q63 (q65.run (q71.run i))) (q66 (q71.run i))) (q73 : Rep q71.stage x q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q63 (q65.run
        (q71.run i))) (@Transfer.Prog.models_empty q71.stage) (Rep.reidx (Rep.reidx q64 q65) q71) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q66 (q71.run i)) q74 (Rep.reidx q67 q71) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q14 _ x _ q72 q75 q73 :); have q77 := (Transfer.Prog.fits _ (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) _ q44 _ q76
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q71.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q74))) :); (Transfer.doneBase q71.stage _ q77 :) :);
        (Transfer.discharge _ _ q14 _ _ q70 q78 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q62 _ _ _ _ (@Transfer.Prog.models_push q62 (PUnit.{1}) _ _ _ s _ q63 (@Transfer.Prog.models_empty q62) q64)) q79 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type 2) Alphabet) q81 :)
      have q107 := fun (q86 : ShelfModel.Stage) => have q105 := (fun (q87 : ShelfModel.Sample → Alphabet) (q88 : Rep q86 s q87) => have q103 := (fun (q89 : Reidx q86) (q90 : (i : ShelfModel.Sample) → (q87 (q89.run i)).Target)
        (q91 : Rep q89.stage a q90) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q87 (q89.run i)) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q88 q89) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q90 q92 q91 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q93 :); have q102 := (fun (q95 : Reidx q89.stage)
        (q96 : (i : ShelfModel.Sample) → Alphabet.Expr (q87 (q89.run (q95.run i))) (q90 (q95.run i))) (q97 : Rep q95.stage y q96) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q87 (q89.run
        (q95.run i))) (@Transfer.Prog.models_empty q95.stage) (Rep.reidx (Rep.reidx q88 q89) q95) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q90 (q95.run i)) q98 (Rep.reidx q91 q95) :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q14 _ y _ q96 q99 q97 :); have q101 := (Transfer.Prog.fits _ (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) _ q44 _ q100
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q95.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q98))) :); (Transfer.doneBase q95.stage _ q101 :) :);
        (Transfer.discharge _ _ q14 _ _ q94 q102 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q86 _ _ _ _ (@Transfer.Prog.models_push q86 (PUnit.{1}) _ _ _ s _ q87 (@Transfer.Prog.models_empty q86) q88)) q103 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q86 (Type 2) Alphabet) q105 :)
      have q125 := fun (q1 : ShelfModel.Stage) => have q123 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q121 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Target)
        (q6 : Rep q4.stage a q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q9 :); have q120 := (fun (q11 : Reidx q4.stage)
        (q12 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q4.run (q11.run i))) (q5 (q11.run i))) (q13 : Rep q11.stage x q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run
        (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5 (q11.run i)) q15 (Rep.reidx q6 q11) :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q16 :); have q119 := (fun (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q4.run (q11.run (q18.run i)))) (q5 (q11.run
        (q18.run i)))) (q20 : Rep q18.stage y q19) => have q113 := (fun (q21 : Obj.El (keys s)) (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → Alphabet.Key (q2 (q4.run (q11.run (q18.run (q22.run i))))))
        (q24 : Rep q22.stage q21 q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q11.run
        (q18.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
        (GermKit.U.standard (Type 1)) _ (keys s) _ (fun i => Alphabet.Key (q2 (q4.run (q11.run (q18.run (q22.run i)))))) (@Transfer.Prog.models_empty q22.stage) q27 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _
        (fun i => q5 (q11.run (q18.run (q22.run i)))) q26 (@Rep.reidx _ q7 _ a _ (@Rep.reidx _ q7 _ a _ (Rep.reidx q6 q11) q18) q22) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q14 _ x _ (fun i => q12
        (q18.run (q22.run i))) q52 (Rep.reidx (@Rep.reidx _ q14 _ x q12 q13 q18) q22) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) q14 _ y _ (fun i => q19 (q22.run i)) q53
        (@Rep.reidx _ q14 _ y q19 q20 q22) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddExpr._proof_1 s a x y) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q14 _ (x + y) _ (fun i => q12
        (q18.run (q22.run i)) + q19 (q22.run i)) q52 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q56 :); have q58 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Type 1) (fun ρ =>
        Finset ρ.2) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys s)) (support (x + y)) (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q11.run (q18.run (q22.run i)))))⟩)
        (fun i => DFinsupp.support (q12 (q18.run (q22.run i)) + q19 (q22.run i))) q28 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (keys s) _ q21 _ q23 q58 q24 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q59 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q83) _ q53 :); have q85 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q44
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys s)) (support x) (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q11.run (q18.run (q22.run i)))))⟩) (fun i => DFinsupp.support
        (q12 (q18.run (q22.run i)))) q28 q84 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q107) _ (@Transfer.Prog.models_push _ _ _ q14 _ y _ _ q52 (@Rep.reidx _ q14 _ y q19 q20 q22)) :);
        have q109 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q44 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q44
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys s)) (support x)) (support y) (fun i => ⟨⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q11.run (q18.run
        (q22.run i)))))⟩, DFinsupp.support (q12 (q18.run (q22.run i)))⟩) (fun i => DFinsupp.support (q19 (q22.run i))) q85 q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q44 _ (support x ⊔ support y) _ (fun i =>
        DFinsupp.support (q12 (q18.run (q22.run i))) ∪ DFinsupp.support (q19 (q22.run i))) q28 (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q109) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (keys s) _ q21 _ q23 q110 q24 :);
        have q112 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q111 :); (Transfer.tr_arrow _ _ _ _ q60 q112 :) :); have q114 := (@Transfer.tr_all q18.stage (keys s) (fun i => Alphabet.Key (q2 (q4.run (q11.run (q18.run i)))))
        (fun ⦃i⦄ => i ∈ support (x + y) → i ∈ support x ⊔ support y) (fun i ⦃i_1⦄ => i_1 ∈ DFinsupp.support (q12 (q18.run i) + q19 i) → i_1 ∈ DFinsupp.support (q12 (q18.run i)) ∪ DFinsupp.support (q19 i))
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q4) q11) q18))) q113 :); have q117 := (fun
        (q115 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run (q18.run q115)))) (q5 (q11.run (q18.run q115))) (q12 (q18.run q115)) (q19 q115) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q114 q117) :) :);
        (Transfer.discharge _ _ q14 _ _ q17 q119 :) :); (Transfer.discharge _ _ q14 _ _ q10 q120 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
        (@Transfer.Prog.models_empty q1) q3)) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q123 :)
      exact Transfer.doneClose _ _ q125); clear s a x y support_add; intro s a x y); exact DFinsupp.support_add

theorem support_map (w : WireMap a b) : (w.map x).support ≤ x.support := by
  intro j h; apply mem_support.mpr
  rw [mem_support,row_map] at h
  intro e; rw [e,WireMap.mapCoef_zero] at h; exact h rfl

theorem support_cut (U : Region s) :
    (cut U ⋆ₑ x).support ≤ x.support := by
  intro j h
  rw [mem_support,row_cut] at h
  split at h
  · exact mem_support.mpr h
  · exact (h rfl).elim

variable (f : Socket s) (d : ℝˢ)

theorem mem_post {i : Key s} :
    i ∈ (post f d ⋆ₑ x).support ↔ ∃ j : Key s, j ∈ x.support ∧ j.rename f d = i := by
  (suffices q0 : ∀ {s : Alphabet} {a : s.Target} (f : Alphabet.Socket s) (d : ℝ) (x : Alphabet.Expr s a) {i : Alphabet.Key s}, i ∈ DFinsupp.support (DFunLike.coe
     (Alphabet.post f d a) x) ↔ ∃ j ∈ DFinsupp.support x, Alphabet.Key.rename f d j = i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := targets s
      let q19 := exprs a
      let q23 := keys s
      let q40 := Op.act (post f d) x
      let q44 := HFinset q23
      have q53 := fun (q28 : ShelfModel.Stage) => have q51 := (fun (q29 : ShelfModel.Sample → Alphabet) (q30 : Rep q28 s q29) => have q49 := (fun (q31 : Reidx q28) (q32 : (i : ShelfModel.Sample) → (q29 (q31.run i)).Target)
        (q33 : Rep q31.stage a q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q29 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q30 q31) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q32 q34 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q35 :); have q48 := (fun (q37 : Reidx q31.stage)
        (q38 : (i : ShelfModel.Sample) → Alphabet.Expr (q29 (q31.run (q37.run i))) (q32 (q37.run i))) (q39 : Rep q37.stage q40 q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q29
        (q31.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q30 q31) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q32 (q37.run i)) q41 (Rep.reidx q33 q37) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q19 _ q40 _ q38 q42 q39 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q23 _ (fun i => Alphabet.Key (q29
        (q31.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q41) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q45 :); have q47 := (@Transfer.Prog.fits q37.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) q40) q44 (fun i =>
        ⟨⟨⟨PUnit.unit, q29 (q31.run (q37.run i))⟩, q32 (q37.run i)⟩, q38 i⟩) q43 q46 :); (Transfer.doneBase q37.stage _ q47 :) :); (Transfer.discharge _ _ q19 _ _ q36 q48 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q28 _ _ _ _ (@Transfer.Prog.models_push q28 (PUnit.{1}) _ _ _ s _ q29 (@Transfer.Prog.models_empty q28) q30)) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 2) Alphabet) q51 :)
      have q94 := fun (q71 : ShelfModel.Stage) => have q92 := (fun (q72 : ShelfModel.Sample → Alphabet) (q73 : Rep q71 s q72) => have q90 := (fun (q74 : Reidx q71) (q75 : (i : ShelfModel.Sample) → (q72 (q74.run i)).Target)
        (q76 : Rep q74.stage a q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q72 (q74.run i)) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx q73 q74) :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q75 q77 q76 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q78 :); have q89 := (fun (q80 : Reidx q74.stage)
        (q81 : (i : ShelfModel.Sample) → Alphabet.Expr (q72 (q74.run (q80.run i))) (q75 (q80.run i))) (q82 : Rep q80.stage x q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q72 (q74.run
        (q80.run i))) (@Transfer.Prog.models_empty q80.stage) (Rep.reidx (Rep.reidx q73 q74) q80) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q75 (q80.run i)) q83 (Rep.reidx q76 q80) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q19 _ x _ q81 q84 q82 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q23 _ (fun i => Alphabet.Key (q72
        (q74.run (q80.run i)))) (@Transfer.Prog.models_empty q80.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q83) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q86 :); have q88 := (@Transfer.Prog.fits q80.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) x) q44 (fun i => ⟨⟨⟨PUnit.unit, q72
        (q74.run (q80.run i))⟩, q75 (q80.run i)⟩, q81 i⟩) q85 q87 :); (Transfer.doneBase q80.stage _ q88 :) :); (Transfer.discharge _ _ q19 _ _ q79 q89 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q71 _ _ _ _
        (@Transfer.Prog.models_push q71 (PUnit.{1}) _ _ _ s _ q72 (@Transfer.Prog.models_empty q71) q73)) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 (Type 2) Alphabet) q92 :)
      have q127 := fun (q1 : ShelfModel.Stage) => have q125 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q123 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Target)
        (q6 : Rep q4.stage a q5) => have q121 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage f q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5
        (q8.run i)) q13 (Rep.reidx q6 q8) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q14 :); have q119 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q8.stage d q11) => have q118 := (fun
        (q16 : Reidx q8.stage) (q17 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q4.run (q8.run (q16.run i)))) (q5 (q8.run (q16.run i)))) (q18 : Rep q16.stage x q17) => have q116 := (fun (q20 : Reidx q16.stage)
        (q21 : (i : ShelfModel.Sample) → Alphabet.Key (q2 (q4.run (q8.run (q16.run (q20.run i)))))) (q22 : Rep q20.stage i q21) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q16) q20 :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q16.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q24 :); have q26 := (Transfer.Prog.rep_readType _
        (fun ρ => Alphabet.Key ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q23 _ (fun i => Alphabet.Key (q2 (q4.run (q8.run (q16.run (q20.run i))))))
        (@Transfer.Prog.models_empty q20.stage) q26 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ (fun i => q9 (q16.run (q20.run i))) q25 (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q9 q10 q16) q20) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q11 (q16.run (q20.run i))) q54 (Rep.reidx (Rep.reidx q12 q16) q20) :);
        have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@post._proof_1 s f d) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5 (q8.run (q16.run (q20.run i)))) q25 (@Rep.reidx _ q7 _ a _
        (@Rep.reidx _ q7 _ a _ (Rep.reidx q6 q8) q16) q20) :); have q58 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Op ρ.1.2) (ops s) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) (post f d) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q20.run i))))⟩, q5
        (q8.run (q16.run (q20.run i)))⟩) (fun i => Alphabet.post (q9 (q16.run (q20.run i))) (q11 (q16.run (q20.run i)))) q57 q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) q19 _ x _ (fun i => q17
        (q20.run i)) q58 (@Rep.reidx _ q19 _ x q17 q18 q20) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.act._proof_1 s a (post f d) x) _ q59 :); have q61 := (@Transfer.Prog.models_push q20.stage
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) a) q40 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q20.run i))))⟩, q5 (q8.run (q16.run (q20.run i)))⟩) (fun i => DFunLike.coe (Alphabet.post (q9 (q16.run (q20.run i))) (q11 (q16.run
        (q20.run i))) (q5 (q8.run (q16.run (q20.run i))))) (q17 (q20.run i))) q57 q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q61 :); have q63 := (@Transfer.Prog.models_push q20.stage
        ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q23) (support q40) (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run
        (q16.run (q20.run i)))))⟩) (fun i => DFinsupp.support (DFunLike.coe (Alphabet.post (q9 (q16.run (q20.run i))) (q11 (q16.run (q20.run i))) (q5 (q8.run (q16.run (q20.run i))))) (q17 (q20.run i)))) q27 q62 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q23 _ i _ q21 q63 q22 :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q64 :); have q109 := (fun (q66 : Key s) (q67 : Reidx q20.stage)
        (q68 : (i : ShelfModel.Sample) → Alphabet.Key (q2 (q4.run (q8.run (q16.run (q20.run (q67.run i))))))) (q69 : Rep q67.stage q66 q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q23 _
        (fun i => Alphabet.Key (q2 (q4.run (q8.run (q16.run (q20.run (q67.run i))))))) (@Transfer.Prog.models_empty q67.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
        (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ _ _ s _ q24 q67))) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q16.run (q20.run (q67.run i))))))
        (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ _ _ s _ q24 q67) :); have q96 := (Rep.reidx (@Rep.reidx _ q7 _ a _ (@Rep.reidx _ q7 _ a _ (Rep.reidx q6 q8) q16) q20) q67 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Target) q7 _ a _ (fun i => q5 (q8.run (q16.run (q20.run (q67.run i))))) q95 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q19 _ x _ (fun i => q17 (q20.run (q67.run i))) q97
        (@Rep.reidx _ q19 _ x _ (@Rep.reidx _ q19 _ x q17 q18 q20) q67) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q94) _ q98 :); have q100 := (@Transfer.Prog.models_push q67.stage ((_ : PUnit.{1}) × Type 1)
        (fun ρ => Finset ρ.2) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q23) (support x) (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run (q16.run (q20.run
        (q67.run i))))))⟩) (fun i => DFinsupp.support (q17 (q20.run (q67.run i)))) q70 q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q23 _ q66 _ q68 q100 q69 :); have q102 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ (fun i => q9 (q16.run (q20.run (q67.run i)))) q95 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q9 q10 q16) q20) q67) :); have q104 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q16) q20) q67 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q11 (q16.run (q20.run
        (q67.run i)))) q103 q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.1.1.2) q23 _ q66 _ q68 q105 q69 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.rename._proof_1 s f d q66) _ q106 :);
        have q108 := (Transfer.tr_eq _ _ (Key.rename f d q66) _ _ _ q107 (@Rep.reidx _ q23 _ i q21 q22 q67) :); (Transfer.tr_and _ _ _ _ q102 q108 :) :); have q110 := (@Transfer.tr_ex q20.stage q23 (fun i => Alphabet.Key (q2 (q4.run (q8.run
        (q16.run (q20.run i)))))) (fun j => j ∈ support x ∧ Key.rename f d j = i) (fun i j => j ∈ DFinsupp.support (q17 (q20.run i)) ∧ Alphabet.Key.rename (q9 (q16.run (q20.run i))) (q11 (q16.run (q20.run i))) j = q21 i) q26 q109 :);
        have q114 : (∀ (q111 : ShelfModel.Sample), q21 q111 ∈ DFinsupp.support (DFunLike.coe (Alphabet.post (q9 (q16.run (q20.run q111))) (q11 (q16.run (q20.run q111))) (q5 (q8.run (q16.run (q20.run q111))))) (q17
          (q20.run q111))) ↔ ∃ j ∈ DFinsupp.support (q17 (q20.run q111)), Alphabet.Key.rename (q9 (q16.run (q20.run q111))) (q11 (q16.run (q20.run q111))) j = q21 q111) := (fun (q111 : ShelfModel.Sample) => let q112 := (q16.run
        (q20.run q111) :); (@q0 (q2 (q4.run (q8.run q112))) (q5 (q8.run q112)) (q9 q112) (q11 q112) (q17 (q20.run q111)) (q21 q111) :) :); have q115 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q65 q110) q114 :);
        (Transfer.doneBase q20.stage _ q115 :) :); (Transfer.discharge _ _ q23 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s _ (Rep.reidx
        (Rep.reidx q3 q4) q8) q16))) q116 :) :); (Transfer.discharge _ _ q19 _ _ q15 q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q119 :) :); (Transfer.discharge _ _ (sockets s) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q121 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q125 :)
      exact Transfer.doneClose _ _ q127); clear s a x f d mem_post i; intro s a f d x i)
  simp only [Alphabet.post, DFinsupp.mem_support_toFun]
  constructor
  · intro h
    have : i.store ∈ Set.range f := by
      by_contra p
      exact h (Alphabet.Expr.post_off f d x i p)
    obtain ⟨j,rfl⟩ := Alphabet.Key.mem_range f d i this
    rw [Alphabet.Expr.post_apply] at h
    exact ⟨_,h,rfl⟩
  · rintro ⟨j,h,rfl⟩; rw [Alphabet.Expr.post_apply]; exact h

theorem mem_peek {i : Key s} :
    i ∈ (peek f ⋆ₑ x).support ↔ i.rename f 0 ∈ x.support := by
  (suffices q0 : ∀ {s : Alphabet} {a : s.Target} (f : Alphabet.Socket s) (x : Alphabet.Expr s a) {i : Alphabet.Key s}, i ∈ DFinsupp.support (DFunLike.coe (Alphabet.peek f a) x) ↔ Alphabet.Key.rename f 0 i ∈ DFinsupp.support x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := targets s
      let q17 := exprs a
      let q37 := Op.act (peek f) x
      let q41 := HFinset (keys s)
      have q48 := fun (q25 : ShelfModel.Stage) => have q46 := (fun (q26 : ShelfModel.Sample → Alphabet) (q27 : Rep q25 s q26) => have q44 := (fun (q28 : Reidx q25) (q29 : (i : ShelfModel.Sample) → (q26 (q28.run i)).Target)
        (q30 : Rep q28.stage a q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q26 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q27 q28) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q29 q31 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q32 :); have q43 := (fun (q34 : Reidx q28.stage)
        (q35 : (i : ShelfModel.Sample) → Alphabet.Expr (q26 (q28.run (q34.run i))) (q29 (q34.run i))) (q36 : Rep q34.stage q37 q35) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q26
        (q28.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q27 q28) q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q29 (q34.run i)) q38 (Rep.reidx q30 q34) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q17 _ q37 _ q35 q39 q36 :); have q42 := (Transfer.Prog.fits _ (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) _ q41 _ q40
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q34.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q38))) :); (Transfer.doneBase q34.stage _ q42 :) :);
        (Transfer.discharge _ _ q17 _ _ q33 q43 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q25 _ _ _ _ (@Transfer.Prog.models_push q25 (PUnit.{1}) _ _ _ s _ q26 (@Transfer.Prog.models_empty q25) q27)) q44 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Alphabet) q46 :)
      have q80 := fun (q59 : ShelfModel.Stage) => have q78 := (fun (q60 : ShelfModel.Sample → Alphabet) (q61 : Rep q59 s q60) => have q76 := (fun (q62 : Reidx q59) (q63 : (i : ShelfModel.Sample) → (q60 (q62.run i)).Target)
        (q64 : Rep q62.stage a q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q60 (q62.run i)) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx q61 q62) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q63 q65 q64 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q66 :); have q75 := (fun (q68 : Reidx q62.stage)
        (q69 : (i : ShelfModel.Sample) → Alphabet.Expr (q60 (q62.run (q68.run i))) (q63 (q68.run i))) (q70 : Rep q68.stage x q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q60 (q62.run
        (q68.run i))) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx (Rep.reidx q61 q62) q68) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q63 (q68.run i)) q71 (Rep.reidx q64 q68) :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q17 _ x _ q69 q72 q70 :); have q74 := (Transfer.Prog.fits _ (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) _ q41 _ q73
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q68.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q71))) :); (Transfer.doneBase q68.stage _ q74 :) :);
        (Transfer.discharge _ _ q17 _ _ q67 q75 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q59 _ _ _ _ (@Transfer.Prog.models_push q59 (PUnit.{1}) _ _ _ s _ q60 (@Transfer.Prog.models_empty q59) q61)) q76 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 2) Alphabet) q78 :)
      have q102 := fun (q1 : ShelfModel.Stage) => have q100 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q98 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Target)
        (q6 : Rep q4.stage a q5) => have q96 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage f q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5
        (q8.run i)) q11 (Rep.reidx q6 q8) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q12 :); have q95 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q4.run
        (q8.run (q14.run i)))) (q5 (q8.run (q14.run i)))) (q16 : Rep q14.stage x q15) => have q93 := (fun (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → Alphabet.Key (q2 (q4.run (q8.run (q14.run (q18.run i))))))
        (q20 : Rep q18.stage i q19) => have q21 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q14.run
        (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) _ (keys s) _ (fun i => Alphabet.Key (q2 (q4.run (q8.run (q14.run (q18.run i)))))) (@Transfer.Prog.models_empty q18.stage) q23 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@peek._proof_1 s f) _
        (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q22 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q9 q10 q14) q18)) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5 (q8.run (q14.run (q18.run i)))) q22
        (@Rep.reidx _ q7 _ a _ (@Rep.reidx _ q7 _ a _ (Rep.reidx q6 q8) q14) q18) :); have q51 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Op ρ.1.2) (ops s) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) (peek f) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q18.run i))))⟩, q5
        (q8.run (q14.run (q18.run i)))⟩) (fun i => Alphabet.peek (q9 (q14.run (q18.run i)))) q50 q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) q17 _ x _ (fun i => q15 (q18.run i)) q51
        (@Rep.reidx _ q17 _ x q15 q16 q18) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.act._proof_1 s a (peek f) x) _ q52 :); have q54 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target)
        (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) q37 (fun i =>
        ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q18.run i))))⟩, q5 (q8.run (q14.run (q18.run i)))⟩) (fun i => DFunLike.coe (Alphabet.peek (q9 (q14.run (q18.run i))) (q5 (q8.run (q14.run (q18.run i))))) (q15 (q18.run i))) q50 q53 :);
        have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q54 :); have q56 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q41 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys s)) (support q37) (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run (q14.run (q18.run i)))))⟩) (fun i => DFinsupp.support (DFunLike.coe (Alphabet.peek (q9
        (q14.run (q18.run i))) (q5 (q8.run (q14.run (q18.run i))))) (q15 (q18.run i)))) q24 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (keys s) _ i _ q19 q56 q20 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q57 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q80) _ (@Transfer.Prog.models_push _ _ _ q17 _ x _ _ q50 (@Rep.reidx _ q17 _ x q15 q16 q18)) :);
        have q82 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q41 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys s)) (support x) (fun i =>
        ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run (q14.run (q18.run i)))))⟩) (fun i => DFinsupp.support (q15 (q18.run i))) q24 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ (fun i =>
        q9 (q14.run (q18.run i))) q22 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q9 q10 q14) q18) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q83 (@Transfer.tr_std q18.stage ℝ 0) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.1.1.2) (keys s) _ i _ q19 q84 q20 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.rename._proof_1 s f 0 i) _ q85 :);
        have q87 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => ρ.1.2) (keys s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q41
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys s)) (support x)) (Key.rename f 0 i) (fun i => ⟨⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run (q14.run
        (q18.run i)))))⟩, DFinsupp.support (q15 (q18.run i))⟩) (fun i => Alphabet.Key.rename (q9 (q14.run (q18.run i))) 0 (q19 i)) q82 q86 :); have q88 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q87 :); have q91 := (fun
        (q89 : ShelfModel.Sample) => @q0 (q2 (q4.run (q8.run (q14.run (q18.run q89))))) (q5 (q8.run (q14.run (q18.run q89)))) (q9 (q14.run (q18.run q89))) (q15 (q18.run q89)) (q19 q89) :); have q92 := (Transfer.finish _ _
        (Transfer.tr_iff _ _ _ _ q58 q88) q91 :); (Transfer.doneBase q18.stage _ q92 :) :); (Transfer.discharge _ _ (keys s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q4) q8) q14))) q93 :) :); (Transfer.discharge _ _ q17 _ _ q13 q95 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q96 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q100 :)
      exact Transfer.doneClose _ _ q102); clear s a x f mem_peek i; intro s a f x i)
  simp only [DFinsupp.mem_support_toFun,Alphabet.peek,Alphabet.Expr.peek_apply]

theorem card_post :
    HFinset.card (post f d ⋆ₑ x).support ≤ HFinset.card x.support := by
  have e : ∀ i, _ := fun i => mem_post x f d (i := i)
  (suffices q0 : ∀ {s : Alphabet} {a : s.Target} (f : Alphabet.Socket s) (d : ℝ) (x : Alphabet.Expr s a), (∀ (i : Alphabet.Key s), i ∈ DFinsupp.support (DFunLike.coe
     (Alphabet.post f d a) x) ↔ ∃ j ∈ DFinsupp.support x, Alphabet.Key.rename f d j = i) → Finset.card (DFinsupp.support (DFunLike.coe (Alphabet.post f d a) x)) ≤ Finset.card (DFinsupp.support x) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := targets s
      let q19 := exprs a
      let q24 := keys s
      let q41 := Op.act (post f d) x
      let q45 := HFinset q24
      have q54 := fun (q29 : ShelfModel.Stage) => have q52 := (fun (q30 : ShelfModel.Sample → Alphabet) (q31 : Rep q29 s q30) => have q50 := (fun (q32 : Reidx q29) (q33 : (i : ShelfModel.Sample) → (q30 (q32.run i)).Target)
        (q34 : Rep q32.stage a q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q30 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q31 q32) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q33 q35 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q36 :); have q49 := (fun (q38 : Reidx q32.stage)
        (q39 : (i : ShelfModel.Sample) → Alphabet.Expr (q30 (q32.run (q38.run i))) (q33 (q38.run i))) (q40 : Rep q38.stage q41 q39) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q30
        (q32.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q31 q32) q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q33 (q38.run i)) q42 (Rep.reidx q34 q38) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q19 _ q41 _ q39 q43 q40 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q24 _ (fun i => Alphabet.Key (q30
        (q32.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q42) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q46 :); have q48 := (@Transfer.Prog.fits q38.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) q41) q45 (fun i =>
        ⟨⟨⟨PUnit.unit, q30 (q32.run (q38.run i))⟩, q33 (q38.run i)⟩, q39 i⟩) q44 q47 :); (Transfer.doneBase q38.stage _ q48 :) :); (Transfer.discharge _ _ q19 _ _ q37 q49 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q29 _ _ _ _ (@Transfer.Prog.models_push q29 (PUnit.{1}) _ _ _ s _ q30 (@Transfer.Prog.models_empty q29) q31)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Alphabet) q52 :)
      let q64 := support q41
      have q96 := fun (q73 : ShelfModel.Stage) => have q94 := (fun (q74 : ShelfModel.Sample → Alphabet) (q75 : Rep q73 s q74) => have q92 := (fun (q76 : Reidx q73) (q77 : (i : ShelfModel.Sample) → (q74 (q76.run i)).Target)
        (q78 : Rep q76.stage a q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q74 (q76.run i)) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx q75 q76) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q77 q79 q78 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q80 :); have q91 := (fun (q82 : Reidx q76.stage)
        (q83 : (i : ShelfModel.Sample) → Alphabet.Expr (q74 (q76.run (q82.run i))) (q77 (q82.run i))) (q84 : Rep q82.stage x q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q74 (q76.run
        (q82.run i))) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx (Rep.reidx q75 q76) q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q77 (q82.run i)) q85 (Rep.reidx q78 q82) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q19 _ x _ q83 q86 q84 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q24 _ (fun i => Alphabet.Key (q74
        (q76.run (q82.run i)))) (@Transfer.Prog.models_empty q82.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q85) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q88 :); have q90 := (@Transfer.Prog.fits q82.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) x) q45 (fun i => ⟨⟨⟨PUnit.unit, q74
        (q76.run (q82.run i))⟩, q77 (q82.run i)⟩, q83 i⟩) q87 q89 :); (Transfer.doneBase q82.stage _ q90 :) :); (Transfer.discharge _ _ q19 _ _ q81 q91 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q73 _ _ _ _
        (@Transfer.Prog.models_push q73 (PUnit.{1}) _ _ _ s _ q74 (@Transfer.Prog.models_empty q73) q75)) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 (Type 2) Alphabet) q94 :)
      have q150 := fun (q1 : ShelfModel.Stage) => have q148 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q146 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Target)
        (q6 : Rep q4.stage a q5) => have q144 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage f q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5
        (q8.run i)) q13 (Rep.reidx q6 q8) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q14 :); have q142 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q8.stage d q11) => have q141 := (fun
        (q16 : Reidx q8.stage) (q17 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q4.run (q8.run (q16.run i)))) (q5 (q8.run (q16.run i)))) (q18 : Rep q16.stage x q17) => have q113 := (fun (q20 : Key s) (q21 : Reidx q16.stage)
        (q22 : (i : ShelfModel.Sample) → Alphabet.Key (q2 (q4.run (q8.run (q16.run (q21.run i)))))) (q23 : Rep q21.stage q20 q22) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q16) q21 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q16.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q25 :); have q27 := (Transfer.Prog.rep_readType _
        (fun ρ => Alphabet.Key ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q24 _ (fun i => Alphabet.Key (q2 (q4.run (q8.run (q16.run (q21.run i))))))
        (@Transfer.Prog.models_empty q21.stage) q27 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ (fun i => q9 (q16.run (q21.run i))) q26 (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q9 q10 q16) q21) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q11 (q16.run (q21.run i))) q55 (Rep.reidx (Rep.reidx q12 q16) q21) :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@post._proof_1 s f d) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5 (q8.run (q16.run (q21.run i)))) q26 (@Rep.reidx _ q7 _ a _
        (@Rep.reidx _ q7 _ a _ (Rep.reidx q6 q8) q16) q21) :); have q59 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Op ρ.1.2) (ops s) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) (post f d) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q21.run i))))⟩, q5
        (q8.run (q16.run (q21.run i)))⟩) (fun i => Alphabet.post (q9 (q16.run (q21.run i))) (q11 (q16.run (q21.run i)))) q58 q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) q19 _ x _ (fun i => q17
        (q21.run i)) q59 (@Rep.reidx _ q19 _ x q17 q18 q21) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.act._proof_1 s a (post f d) x) _ q60 :); have q62 := (@Transfer.Prog.models_push q21.stage
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) a) q41 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q21.run i))))⟩, q5 (q8.run (q16.run (q21.run i)))⟩) (fun i => DFunLike.coe (Alphabet.post (q9 (q16.run (q21.run i))) (q11 (q16.run
        (q21.run i))) (q5 (q8.run (q16.run (q21.run i))))) (q17 (q21.run i))) q58 q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q62 :); have q65 := (@Transfer.Prog.models_push q21.stage
        ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q45 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q24) q64 (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run (q16.run
        (q21.run i)))))⟩) (fun i => DFinsupp.support (DFunLike.coe (Alphabet.post (q9 (q16.run (q21.run i))) (q11 (q16.run (q21.run i))) (q5 (q8.run (q16.run (q21.run i))))) (q17 (q21.run i)))) q28 q63 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q24 _ q20 _ q22 q65 q23 :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q66 :); have q111 := (fun (q68 : Key s) (q69 : Reidx q21.stage)
        (q70 : (i : ShelfModel.Sample) → Alphabet.Key (q2 (q4.run (q8.run (q16.run (q21.run (q69.run i))))))) (q71 : Rep q69.stage q68 q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q24 _
        (fun i => Alphabet.Key (q2 (q4.run (q8.run (q16.run (q21.run (q69.run i))))))) (@Transfer.Prog.models_empty q69.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
        (@Transfer.Prog.models_empty q69.stage) (@Rep.reidx _ _ _ s _ q25 q69))) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q16.run (q21.run (q69.run i))))))
        (@Transfer.Prog.models_empty q69.stage) (@Rep.reidx _ _ _ s _ q25 q69) :); have q98 := (Rep.reidx (@Rep.reidx _ q7 _ a _ (@Rep.reidx _ q7 _ a _ (Rep.reidx q6 q8) q16) q21) q69 :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Target) q7 _ a _ (fun i => q5 (q8.run (q16.run (q21.run (q69.run i))))) q97 q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q19 _ x _ (fun i => q17 (q21.run (q69.run i))) q99
        (@Rep.reidx _ q19 _ x _ (@Rep.reidx _ q19 _ x q17 q18 q21) q69) :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ q100 :); have q102 := (@Transfer.Prog.models_push q69.stage ((_ : PUnit.{1}) × Type 1)
        (fun ρ => Finset ρ.2) q45 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q24) (support x) (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run (q16.run (q21.run
        (q69.run i))))))⟩) (fun i => DFinsupp.support (q17 (q21.run (q69.run i)))) q72 q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q24 _ q68 _ q70 q102 q71 :); have q104 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ (fun i => q9 (q16.run (q21.run (q69.run i)))) q97 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q9 q10 q16) q21) q69) :); have q106 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q16) q21) q69 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q11 (q16.run (q21.run
        (q69.run i)))) q105 q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.1.1.2) q24 _ q68 _ q70 q107 q71 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.rename._proof_1 s f d q68) _ q108 :);
        have q110 := (Transfer.tr_eq _ _ (Key.rename f d q68) _ _ _ q109 (@Rep.reidx _ q24 _ q20 q22 q23 q69) :); (Transfer.tr_and _ _ _ _ q104 q110 :) :); have q112 := (@Transfer.tr_ex q21.stage q24 (fun i => Alphabet.Key (q2 (q4.run
        (q8.run (q16.run (q21.run i)))))) (fun j => j ∈ support x ∧ Key.rename f d j = q20) (fun i j => j ∈ DFinsupp.support (q17 (q21.run i)) ∧ Alphabet.Key.rename (q9 (q16.run (q21.run i))) (q11 (q16.run
        (q21.run i))) j = q22 i) q27 q111 :); (Transfer.tr_iff _ _ _ _ q67 q112 :) :); have q114 := (@Transfer.tr_all q16.stage q24 (fun i => Alphabet.Key (q2 (q4.run (q8.run (q16.run i))))) (fun i =>
        i ∈ q64 ↔ ∃ j ∈ support x, Key.rename f d j = i) (fun i i_1 => i_1 ∈ DFinsupp.support (DFunLike.coe (Alphabet.post (q9 (q16.run i)) (q11 (q16.run i)) (q5 (q8.run (q16.run i)))) (q17 i)) ↔ ∃ j ∈ DFinsupp.support
        (q17 i), Alphabet.Key.rename (q9 (q16.run i)) (q11 (q16.run i)) j = i_1) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s _ (Rep.reidx
        (Rep.reidx q3 q4) q8) q16))) q113 :); have q140 := (fun (q115 : Reidx q16.stage) (q116 : ∀ (i : ShelfModel.Sample) (i_1 : Alphabet.Key (q2 (q4.run (q8.run (q16.run (q115.run i)))))), i_1 ∈ DFinsupp.support (DFunLike.coe
        (Alphabet.post (q9 (q16.run (q115.run i))) (q11 (q16.run (q115.run i))) (q5 (q8.run (q16.run (q115.run i))))) (q17 (q115.run i))) ↔ ∃ j ∈ DFinsupp.support (q17 (q115.run i)), Alphabet.Key.rename (q9 (q16.run (q115.run i))) (q11
        (q16.run (q115.run i))) j = i_1) => have q117 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q24 _ (fun i => Alphabet.Key (q2 (q4.run (q8.run (q16.run (q115.run i))))))
        (@Transfer.Prog.models_empty q115.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q115.stage) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q8) q16) q115))) :); have q118 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q16) q115 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run
        (q8.run (q16.run (q115.run i))))) (@Transfer.Prog.models_empty q115.stage) q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ (fun i => q9 (q16.run (q115.run i))) q119 (Rep.reidx
        (Rep.reidx q10 q16) q115) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q11 (q16.run (q115.run i))) q120 (Rep.reidx (Rep.reidx q12 q16) q115) :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _
        (@post._proof_1 s f d) _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5 (q8.run (q16.run (q115.run i)))) q119 (@Rep.reidx _ q7 _ a _ (@Rep.reidx _ q7 _ a _
        (Rep.reidx q6 q8) q16) q115) :); have q124 := (@Transfer.Prog.models_push q115.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Op ρ.1.2) (ops s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
        ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) (post f d) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q115.run i))))⟩, q5 (q8.run (q16.run (q115.run i)))⟩)
        (fun i => Alphabet.post (q9 (q16.run (q115.run i))) (q11 (q16.run (q115.run i)))) q123 q122 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) q19 _ x _ (fun i => q17 (q115.run i)) q124
        (@Rep.reidx _ q19 _ x q17 q18 q115) :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.act._proof_1 s a (post f d) x) _ q125 :); have q127 := (@Transfer.Prog.models_push q115.stage
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) a) q41 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q115.run i))))⟩, q5 (q8.run (q16.run (q115.run i)))⟩) (fun i => DFunLike.coe (Alphabet.post (q9 (q16.run (q115.run i))) (q11
        (q16.run (q115.run i))) (q5 (q8.run (q16.run (q115.run i))))) (q17 (q115.run i))) q123 q126 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q127 :);
        have q129 := (@Transfer.Prog.models_push q115.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q45 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q24) q64 (fun i =>
        ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run (q16.run (q115.run i)))))⟩) (fun i => DFinsupp.support (DFunLike.coe (Alphabet.post (q9 (q16.run (q115.run i))) (q11 (q16.run (q115.run i))) (q5 (q8.run (q16.run (q115.run i))))) (q17
        (q115.run i)))) q117 q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q24 q64) _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q64) _ (fun i => Finset.card
        (DFinsupp.support (DFunLike.coe (Alphabet.post (q9 (q16.run (q115.run i))) (q11 (q16.run (q115.run i))) (q5 (q8.run (q16.run (q115.run i))))) (q17 (q115.run i))))) (@Transfer.Prog.models_empty q115.stage) q130 :);
        have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ (@Transfer.Prog.models_push _ _ _ q19 _ x _ _ q123 (@Rep.reidx _ q19 _ x q17 q18 q115)) :); have q133 := (@Transfer.Prog.models_push q115.stage
        ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q45 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q24) (support x) (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run (q16.run
        (q115.run i)))))⟩) (fun i => DFinsupp.support (q17 (q115.run i))) q117 q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q24 (support x)) _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ (HFinset.card (support x)) _ (fun i => Finset.card (DFinsupp.support (q17 (q115.run i)))) q131 q134 :); have q136 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q135 :); have q138 := (fun
        (q137 : ShelfModel.Sample) => q0 _ _ _ (q116 q137) :); (Transfer.doneBase q115.stage _ (Transfer.finish _ _ q136 q138) :) :); (Transfer.dischargeProof _ _ _ e _ q114 q140 :) :); (Transfer.discharge _ _ q19 _ _ q15 q141 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q142 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q144 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
        (@Transfer.Prog.models_empty q1) q3)) q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q148 :)
      exact Transfer.doneClose _ _ q150); clear s a x f d card_post e; intro s a f d x e)
  apply le_trans _ (Finset.card_image_le (f := Alphabet.Key.rename f d))
  exact Finset.card_le_card fun i m => Finset.mem_image.mpr ((e i).mp m)

theorem card_peek :
    HFinset.card (peek f ⋆ₑ x).support ≤ HFinset.card x.support := by
  have e : ∀ i, _ := fun i => mem_peek x f (i := i)
  (suffices q0 : ∀ {s : Alphabet} {a : s.Target} (f : Alphabet.Socket s) (x : Alphabet.Expr s a), (∀ (i : Alphabet.Key s), i ∈ DFinsupp.support (DFunLike.coe
     (Alphabet.peek f a) x) ↔ Alphabet.Key.rename f 0 i ∈ DFinsupp.support x) → Finset.card (DFinsupp.support (DFunLike.coe (Alphabet.peek f a) x)) ≤ Finset.card (DFinsupp.support x) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := targets s
      let q17 := exprs a
      let q22 := keys s
      let q39 := Op.act (peek f) x
      let q43 := HFinset q22
      have q52 := fun (q27 : ShelfModel.Stage) => have q50 := (fun (q28 : ShelfModel.Sample → Alphabet) (q29 : Rep q27 s q28) => have q48 := (fun (q30 : Reidx q27) (q31 : (i : ShelfModel.Sample) → (q28 (q30.run i)).Target)
        (q32 : Rep q30.stage a q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q28 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q29 q30) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q34 :); have q47 := (fun (q36 : Reidx q30.stage)
        (q37 : (i : ShelfModel.Sample) → Alphabet.Expr (q28 (q30.run (q36.run i))) (q31 (q36.run i))) (q38 : Rep q36.stage q39 q37) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q28
        (q30.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q29 q30) q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q31 (q36.run i)) q40 (Rep.reidx q32 q36) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q17 _ q39 _ q37 q41 q38 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q22 _ (fun i => Alphabet.Key (q28
        (q30.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q40) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q44 :); have q46 := (@Transfer.Prog.fits q36.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) q39) q43 (fun i =>
        ⟨⟨⟨PUnit.unit, q28 (q30.run (q36.run i))⟩, q31 (q36.run i)⟩, q37 i⟩) q42 q45 :); (Transfer.doneBase q36.stage _ q46 :) :); (Transfer.discharge _ _ q17 _ _ q35 q47 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q27 _ _ _ _ (@Transfer.Prog.models_push q27 (PUnit.{1}) _ _ _ s _ q28 (@Transfer.Prog.models_empty q27) q29)) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 2) Alphabet) q50 :)
      let q60 := support q39
      have q87 := fun (q64 : ShelfModel.Stage) => have q85 := (fun (q65 : ShelfModel.Sample → Alphabet) (q66 : Rep q64 s q65) => have q83 := (fun (q67 : Reidx q64) (q68 : (i : ShelfModel.Sample) → (q65 (q67.run i)).Target)
        (q69 : Rep q67.stage a q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q65 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q66 q67) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q68 q70 q69 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q71 :); have q82 := (fun (q73 : Reidx q67.stage)
        (q74 : (i : ShelfModel.Sample) → Alphabet.Expr (q65 (q67.run (q73.run i))) (q68 (q73.run i))) (q75 : Rep q73.stage x q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q65 (q67.run
        (q73.run i))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx (Rep.reidx q66 q67) q73) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q68 (q73.run i)) q76 (Rep.reidx q69 q73) :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q17 _ x _ q74 q77 q75 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q22 _ (fun i => Alphabet.Key (q65
        (q67.run (q73.run i)))) (@Transfer.Prog.models_empty q73.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q76) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q79 :); have q81 := (@Transfer.Prog.fits q73.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) x) q43 (fun i => ⟨⟨⟨PUnit.unit, q65
        (q67.run (q73.run i))⟩, q68 (q73.run i)⟩, q74 i⟩) q78 q80 :); (Transfer.doneBase q73.stage _ q81 :) :); (Transfer.discharge _ _ q17 _ _ q72 q82 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q64 _ _ _ _
        (@Transfer.Prog.models_push q64 (PUnit.{1}) _ _ _ s _ q65 (@Transfer.Prog.models_empty q64) q66)) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 (Type 2) Alphabet) q85 :)
      have q129 := fun (q1 : ShelfModel.Stage) => have q127 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q125 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Target)
        (q6 : Rep q4.stage a q5) => have q123 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage f q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5
        (q8.run i)) q11 (Rep.reidx q6 q8) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q12 :); have q122 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q4.run
        (q8.run (q14.run i)))) (q5 (q8.run (q14.run i)))) (q16 : Rep q14.stage x q15) => have q96 := (fun (q18 : Key s) (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → Alphabet.Key (q2 (q4.run (q8.run (q14.run (q19.run i))))))
        (q21 : Rep q19.stage q18 q20) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) q19 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run
        (q14.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
        (GermKit.U.standard (Type 1)) _ q22 _ (fun i => Alphabet.Key (q2 (q4.run (q8.run (q14.run (q19.run i)))))) (@Transfer.Prog.models_empty q19.stage) q25 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@peek._proof_1 s f) _
        (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q24 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q9 q10 q14) q19)) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5 (q8.run (q14.run (q19.run i)))) q24
        (@Rep.reidx _ q7 _ a _ (@Rep.reidx _ q7 _ a _ (Rep.reidx q6 q8) q14) q19) :); have q55 := (@Transfer.Prog.models_push q19.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Op ρ.1.2) (ops s) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) (peek f) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q19.run i))))⟩, q5
        (q8.run (q14.run (q19.run i)))⟩) (fun i => Alphabet.peek (q9 (q14.run (q19.run i)))) q54 q53 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) q17 _ x _ (fun i => q15 (q19.run i)) q55
        (@Rep.reidx _ q17 _ x q15 q16 q19) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.act._proof_1 s a (peek f) x) _ q56 :); have q58 := (@Transfer.Prog.models_push q19.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target)
        (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) q39 (fun i =>
        ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q19.run i))))⟩, q5 (q8.run (q14.run (q19.run i)))⟩) (fun i => DFunLike.coe (Alphabet.peek (q9 (q14.run (q19.run i))) (q5 (q8.run (q14.run (q19.run i))))) (q15 (q19.run i))) q54 q57 :);
        have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q52) _ q58 :); have q61 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q43 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q22) q60 (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run (q14.run (q19.run i)))))⟩) (fun i => DFinsupp.support (DFunLike.coe (Alphabet.peek (q9 (q14.run (q19.run i)))
        (q5 (q8.run (q14.run (q19.run i))))) (q15 (q19.run i)))) q26 q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q22 _ q18 _ q20 q61 q21 :); have q63 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q62 :);
        have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q87) _ (@Transfer.Prog.models_push _ _ _ q17 _ x _ _ q54 (@Rep.reidx _ q17 _ x q15 q16 q19)) :); have q89 := (@Transfer.Prog.models_push q19.stage
        ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q43 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q22) (support x) (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run (q14.run
        (q19.run i)))))⟩) (fun i => DFinsupp.support (q15 (q19.run i))) q26 q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ (fun i => q9 (q14.run (q19.run i))) q24 (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q9 q10 q14) q19) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q90 (@Transfer.tr_std q19.stage ℝ 0) :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Key ρ.1.1.2) q22 _ q18 _ q20 q91 q21 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.rename._proof_1 s f 0 q18) _ q92 :); have q94 := (@Transfer.Prog.models_push q19.stage
        ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => ρ.1.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q43 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) Transfer.Prog.empty q22) (support x)) (Key.rename f 0 q18) (fun i => ⟨⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run (q14.run (q19.run i)))))⟩, DFinsupp.support (q15 (q19.run i))⟩) (fun i => Alphabet.Key.rename (q9 (q14.run
        (q19.run i))) 0 (q20 i)) q89 q93 :); have q95 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q94 :); (Transfer.tr_iff _ _ _ _ q63 q95 :) :); have q97 := (@Transfer.tr_all q14.stage q22 (fun i => Alphabet.Key (q2 (q4.run
        (q8.run (q14.run i))))) (fun i => i ∈ q60 ↔ Key.rename f 0 i ∈ support x) (fun i i_1 => i_1 ∈ DFinsupp.support (DFunLike.coe (Alphabet.peek (q9 (q14.run i)) (q5 (q8.run (q14.run i)))) (q15 i)) ↔ Alphabet.Key.rename (q9
        (q14.run i)) 0 i_1 ∈ DFinsupp.support (q15 i)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s _ (Rep.reidx
        (Rep.reidx q3 q4) q8) q14))) q96 :); have q121 := (fun (q98 : Reidx q14.stage) (q99 : ∀ (i : ShelfModel.Sample) (i_1 : Alphabet.Key (q2 (q4.run (q8.run (q14.run (q98.run i)))))), i_1 ∈ DFinsupp.support (DFunLike.coe (Alphabet.peek
        (q9 (q14.run (q98.run i))) (q5 (q8.run (q14.run (q98.run i))))) (q15 (q98.run i))) ↔ Alphabet.Key.rename (q9 (q14.run (q98.run i))) 0 i_1 ∈ DFinsupp.support (q15 (q98.run i))) => have q100 := (Transfer.Prog.models_push _ (fun ρ =>
        Type 1) (GermKit.U.standard (Type 1)) _ q22 _ (fun i => Alphabet.Key (q2 (q4.run (q8.run (q14.run (q98.run i)))))) (@Transfer.Prog.models_empty q98.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q98.stage) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) q98))) :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@peek._proof_1 s f) _
        (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q98.stage) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) q98))
        (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q9 q10 q14) q98)) :); have q102 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) q98 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
        (fun i => q2 (q4.run (q8.run (q14.run (q98.run i))))) (@Transfer.Prog.models_empty q98.stage) q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5 (q8.run (q14.run (q98.run i)))) q103
        (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q14) q98) :); have q105 := (@Transfer.Prog.models_push q98.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Op ρ.1.2) (ops s) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) (peek f) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q98.run i))))⟩, q5
        (q8.run (q14.run (q98.run i)))⟩) (fun i => Alphabet.peek (q9 (q14.run (q98.run i)))) q104 q101 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) q17 _ x _ (fun i => q15 (q98.run i)) q105
        (@Rep.reidx _ q17 _ x q15 q16 q98) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.act._proof_1 s a (peek f) x) _ q106 :); have q108 := (@Transfer.Prog.models_push q98.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target)
        (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) q39 (fun i =>
        ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q98.run i))))⟩, q5 (q8.run (q14.run (q98.run i)))⟩) (fun i => DFunLike.coe (Alphabet.peek (q9 (q14.run (q98.run i))) (q5 (q8.run (q14.run (q98.run i))))) (q15 (q98.run i))) q104 q107 :);
        have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q52) _ q108 :); have q110 := (@Transfer.Prog.models_push q98.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q43 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q22) q60 (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run (q14.run (q98.run i)))))⟩) (fun i => DFinsupp.support (DFunLike.coe (Alphabet.peek (q9 (q14.run (q98.run i)))
        (q5 (q8.run (q14.run (q98.run i))))) (q15 (q98.run i)))) q100 q109 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q22 q60) _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (HFinset.card q60) _ (fun i => Finset.card (DFinsupp.support (DFunLike.coe (Alphabet.peek (q9 (q14.run (q98.run i))) (q5 (q8.run (q14.run (q98.run i))))) (q15 (q98.run i))))) (@Transfer.Prog.models_empty q98.stage) q111 :);
        have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q87) _ (@Transfer.Prog.models_push _ _ _ q17 _ x _ _ q104 (@Rep.reidx _ q17 _ x q15 q16 q98)) :); have q114 := (@Transfer.Prog.models_push q98.stage
        ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q43 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q22) (support x) (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q4.run (q8.run (q14.run
        (q98.run i)))))⟩) (fun i => DFinsupp.support (q15 (q98.run i))) q100 q113 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q22 (support x)) _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (HFinset.card (support x)) _ (fun i => Finset.card (DFinsupp.support (q15 (q98.run i)))) q112 q115 :); have q117 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q116 :); have q119 := (fun
        (q118 : ShelfModel.Sample) => q0 _ _ (q99 q118) :); (Transfer.doneBase q98.stage _ (Transfer.finish _ _ q117 q119) :) :); (Transfer.dischargeProof _ _ _ e _ q97 q121 :) :); (Transfer.discharge _ _ q17 _ _ q13 q122 :) :);
        (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q123 :) :);
        (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q125 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q127 :)
      exact Transfer.doneClose _ _ q129); clear s a x f card_peek e; intro s a f x e)
  exact Finset.card_le_card_of_injOn (Alphabet.Key.rename f 0)
    (fun {i} => (e i).mp) (Alphabet.Key.rename_inj _ _).injOn

section
variable (S : HFinset I) (z : I ⟶ᵢ exprs a)

theorem support_sum :
    (sum S z).support ≤ splice S (opack fun i => support (z i)) := by
  (suffices q0 : ∀ {s : Alphabet} {a : s.Target} {I : Type u_1} (S : Finset I) (z : I → Alphabet.Expr s a) ⦃i : Alphabet.Key s⦄, i ∈ DFinsupp.support (∑ i ∈ S, z i) → i ∈ Finset.biUnion S fun i => DFinsupp.support (z i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q8 := targets s
      let q19 := exprs a
      let q25 := Arr I q19
      let q49 := HFinset (keys s)
      have q56 := fun (q34 : ShelfModel.Stage) => have q54 := (fun (q35 : ShelfModel.Sample → Alphabet) (q36 : Rep q34 s q35) => have q52 := (fun (q37 : Reidx q34) (q38 : (i : ShelfModel.Sample) → (q35 (q37.run i)).Target)
        (q39 : Rep q37.stage a q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q35 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q36 q37) :); have q41 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2.Target) q8 _ a _ q38 q40 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q41 :); have q51 := (fun (q43 : Reidx q37.stage) (q44 : (i : ShelfModel.Sample) → Alphabet.Expr (q35
        (q37.run (q43.run i))) (q38 (q43.run i))) (q45 : Rep q43.stage (sum S z) q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q35 (q37.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage)
        (Rep.reidx (Rep.reidx q36 q37) q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q38 (q43.run i)) q46 (Rep.reidx q39 q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) q19 _ (sum S z) _ q44 q47 q45 :); have q50 := (Transfer.Prog.fits _ (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) _ q49 _ q48 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q46))) :); (Transfer.doneBase q43.stage _ q50 :) :); (Transfer.discharge _ _ q19 _ _ q42 q51 :) :);
        (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q34 _ _ _ _ (@Transfer.Prog.models_push q34 (PUnit.{1}) _ q4 _ s _ q35 (@Transfer.Prog.models_empty q34) q36)) q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 2) Alphabet) q54 :)
      have q96 := fun (q57 : ShelfModel.Stage) => have q94 := (fun (q58 : ShelfModel.Sample → Type u_1) (q59 : Rep q57 I q58) => have q92 := (fun (q60 : Reidx q57) (q61 : (i : ShelfModel.Sample) → Finset (q58 (q60.run i)))
        (q62 : Rep q60.stage S q61) => have q90 := (fun (q63 : ShelfModel.Sample → Alphabet) (q64 : Rep q60.stage s q63) => have q88 := (fun (q65 : Reidx q60.stage) (q66 : (i : ShelfModel.Sample) → (q63 (q65.run i)).Target)
        (q67 : Rep q65.stage a q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q58 (q60.run (q65.run i))) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx
        (Rep.reidx q59 q60) q65) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q63 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q64 q65) :); have q70 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2.Target) q8 _ a _ q66 q69 q67 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q19 _
        (fun i => Alphabet.Expr (q63 (q65.run i)) (q66 i)) q68 q71 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q87 := (fun (q74 : Reidx q65.stage) (q75 : (i : ShelfModel.Sample) → q58 (q60.run
        (q65.run (q74.run i))) → Alphabet.Expr (q63 (q65.run (q74.run i))) (q66 (q74.run i))) (q76 : Rep q74.stage z q75) => have q77 := (Rep.reidx (Rep.reidx (Rep.reidx q59 q60) q65) q74 :); have q78 := (Transfer.Prog.models_push _
        (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q58 (q60.run (q65.run (q74.run i)))) (@Transfer.Prog.models_empty q74.stage) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i =>
        q63 (q65.run (q74.run i))) q78 (Rep.reidx (Rep.reidx q64 q65) q74) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q66 (q74.run i)) q79 (Rep.reidx q67 q74) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ S _ (fun i => q61 (q65.run (q74.run i))) q80 (Rep.reidx (Rep.reidx q62 q65) q74) :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q25 _ z _ q75 q81 q76 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q63 (q65.run (q74.run i))) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx
        (Rep.reidx q64 q65) q74) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q66 (q74.run i)) q83 (Rep.reidx q67 q74) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) _ _ q84 :); have q86 := (@Transfer.Prog.fits q74.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) × (ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2)) (fun ρ =>
        Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ∑ i ∈ ρ.1.2, ρ.2 i) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q25
        (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) (fun ρ => Finset ρ.1.1.2) (HFinset I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) (fun ρ => ρ.2.Target) q8
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Alphabet) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) s) a) S) z) q19 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q58 (q60.run
        (q65.run (q74.run i)))⟩, q63 (q65.run (q74.run i))⟩, q66 (q74.run i)⟩, q61 (q65.run (q74.run i))⟩, q75 i⟩) q82 q85 :); (Transfer.doneBase q74.stage _ q86 :) :); (Transfer.discharge _ _ q25 _ _ q73 q87 :) :);
        (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ q63 (@Transfer.Prog.models_empty _) q64)) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q60.stage (Type 2) Alphabet) q90 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q57 _ _ _ _ (@Transfer.Prog.models_push q57 (PUnit.{1}) _ _ _ I _ q58
        (@Transfer.Prog.models_empty q57) q59)) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57 (Type (u_1 + 1)) (Type u_1)) q94 :)
      let q110 := opack fun i => support (ieval z i)
      have q172 := fun (q1 : ShelfModel.Stage) => have q170 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q168 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → (q2 (q5.run i)).Target)
        (q7 : Rep q5.stage a q6) => have q9 := (@Transfer.tr_std q5.stage (Type (u_1 + 1)) (Type u_1) :); have q167 := (fun (q10 : ShelfModel.Sample → Type u_1) (q11 : Rep q5.stage I q10) => have q165 := (fun (q12 : Reidx q5.stage)
        (q13 : (i : ShelfModel.Sample) → Finset (q10 (q12.run i))) (q14 : Rep q12.stage S q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q10 (q12.run i))
        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
        (Rep.reidx q3 q5) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q6 (q12.run i)) q16 (Rep.reidx q7 q12) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) _ _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q19 _ (fun i => Alphabet.Expr (q2 (q5.run (q12.run i))) (q6 (q12.run i))) q15 q18 :);
        have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q164 := (fun (q22 : Reidx q12.stage) (q23 : (i : ShelfModel.Sample) → q10 (q12.run (q22.run i)) → Alphabet.Expr (q2 (q5.run (q12.run (q22.run i))))
        (q6 (q12.run (q22.run i)))) (q24 : Rep q22.stage z q23) => have q158 := (fun (q26 : Obj.El (keys s)) (q27 : Reidx q22.stage) (q28 : (i : ShelfModel.Sample) → Alphabet.Key (q2 (q5.run (q12.run (q22.run (q27.run i))))))
        (q29 : Rep q27.stage q26 q28) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q22) q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q12.run (q22.run
        (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) _ (keys s) _ (fun i => Alphabet.Key (q2 (q5.run (q12.run (q22.run (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) q32 :); have q97 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q12) q22) q27 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q10 (q12.run (q22.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) q97 :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q12.run (q22.run (q27.run i))))) q98 q30 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q6 (q12.run
        (q22.run (q27.run i)))) q99 (@Rep.reidx _ q8 _ a _ (@Rep.reidx _ q8 _ a _ (Rep.reidx q7 q12) q22) q27) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ S _ (fun i => q13 (q22.run
        (q27.run i))) q100 (Rep.reidx (Rep.reidx q14 q22) q27) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q25 _ z _ (fun i => q23 (q27.run i)) q101 (@Rep.reidx _ q25 _ z q23 q24 q27) :);
        have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q6 (q12.run (q22.run (q27.run i)))) q31 (@Rep.reidx _ q8 _ a _
        (@Rep.reidx _ q8 _ a _ (Rep.reidx q7 q12) q22) q27) :); have q105 := (@Transfer.Prog.models_push q27.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q19 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) a) (sum S z) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q22.run (q27.run i))))⟩, q6 (q12.run
        (q22.run (q27.run i)))⟩) (fun i => ∑ i_1 ∈ q13 (q22.run (q27.run i)), q23 (q27.run i) i_1) q104 q103 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q105 :);
        have q107 := (@Transfer.Prog.models_push q27.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q49 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys s)) (support (sum S z))
        (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q5.run (q12.run (q22.run (q27.run i)))))⟩) (fun i => DFinsupp.support (∑ i_1 ∈ q13 (q22.run (q27.run i)), q23 (q27.run i) i_1)) q33 q106 :); have q108 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) (keys s) _ q26 _ q28 q107 q29 :); have q109 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q108 :); have q149 := (fun (q111 : Obj.El I) (q112 : Reidx q27.stage) (q113 : (i : ShelfModel.Sample) → q10
        (q12.run (q22.run (q27.run (q112.run i))))) (q114 : Rep q112.stage q111 q113) => have q136 := (fun (q115 : ShelfModel.Stage) => have q134 := (fun (q116 : ShelfModel.Sample → Alphabet) (q117 : Rep q115 s q116) => have q132 := (fun
        (q118 : Reidx q115) (q119 : (i : ShelfModel.Sample) → (q116 (q118.run i)).Target) (q120 : Rep q118.stage a q119) => have q121 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q116 (q118.run i))
        (@Transfer.Prog.models_empty q118.stage) (Rep.reidx q117 q118) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ q119 q121 q120 :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) _ _ q122 :); have q131 := (fun (q124 : Reidx q118.stage) (q125 : (i : ShelfModel.Sample) → Alphabet.Expr (q116 (q118.run (q124.run i))) (q119 (q124.run i))) (q126 : Rep q124.stage (ieval z q111) q125) =>
        have q127 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q116 (q118.run (q124.run i))) (@Transfer.Prog.models_empty q124.stage) (Rep.reidx (Rep.reidx q117 q118) q124) :);
        have q128 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q119 (q124.run i)) q127 (Rep.reidx q120 q124) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q19 _
        (ieval z q111) _ q125 q128 q126 :); have q130 := (Transfer.Prog.fits _ (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) _ q49 _ q129 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q124.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q127))) :); (Transfer.doneBase q124.stage _ q130 :) :); (Transfer.discharge _ _ q19 _ _ q123 q131 :) :);
        (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q115 _ _ _ _ (@Transfer.Prog.models_push q115 (PUnit.{1}) _ q4 _ s _ q116 (@Transfer.Prog.models_empty q115) q117)) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q115 (Type 2) Alphabet) q134 :) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q12.run (q22.run (q27.run (q112.run i)))))) (@Transfer.Prog.models_empty q112.stage)
        (@Rep.reidx _ q4 _ s _ q30 q112) :); have q138 := (Rep.reidx (@Rep.reidx _ q8 _ a _ (@Rep.reidx _ q8 _ a _ (Rep.reidx q7 q12) q22) q27) q112 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q6
        (q12.run (q22.run (q27.run (q112.run i))))) q137 q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q10 (q12.run (q22.run (q27.run (q112.run i)))))
        (@Transfer.Prog.models_empty q112.stage) (Rep.reidx q97 q112) :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q139 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
        (GermKit.U.standard (Type 1)) _ q19 _ (fun i => Alphabet.Expr (q2 (q5.run (q12.run (q22.run (q27.run (q112.run i)))))) (q6 (q12.run (q22.run (q27.run (q112.run i)))))) q140 q141 :); have q143 := (Rep.reidx
        (@Rep.reidx _ q25 _ z q23 q24 q27) q112 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q25 _ z _ (fun i => q23 (q27.run (q112.run i))) q142 q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q111 _ q113 q144 q114 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q19 z q111) _ q145 :); have q147 := (@Transfer.Prog.models_push q112.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target)
        (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) a) (ieval z q111) (fun i =>
        ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q22.run (q27.run (q112.run i)))))⟩, q6 (q12.run (q22.run (q27.run (q112.run i))))⟩) (fun i => q23 (q27.run (q112.run i)) (q113 i)) q139 q146 :); (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q136) _ q147 :) :); have q150 := (opack_rep _ q49 (fun i => support (ieval z i)) _ _ (fun i i_1 => DFinsupp.support (q23 (q27.run i) i_1)) q97 (@Transfer.Prog.rep_readType _ _ _ _ _ q33) q149 :);
        have q151 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys s) _ (fun i => Alphabet.Key (q2 (q5.run (q12.run (q22.run (q27.run i)))))) q98 q32 :); have q152 := (Transfer.Prog.models_push _
        (fun ρ => Finset ρ.1.2) (HFinset I) _ S _ (fun i => q13 (q22.run (q27.run i))) q151 (Rep.reidx (Rep.reidx q14 q22) q27) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Finset ρ.1.2) (Arr I q49) _ q110 _
        (fun i i_1 => DFinsupp.support (q23 (q27.run i) i_1)) q152 q150 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (@splice._proof_1 I (keys s) S q110) _ q153 :); have q155 := (@Transfer.Prog.models_push q27.stage
        ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q49 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys s)) (splice S q110) (fun i => ⟨PUnit.unit, Alphabet.Key (q2 (q5.run
        (q12.run (q22.run (q27.run i)))))⟩) (fun i => Finset.biUnion (q13 (q22.run (q27.run i))) fun i_1 => DFinsupp.support (q23 (q27.run i) i_1)) q33 q154 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2)
        (keys s) _ q26 _ q28 q155 q29 :); have q157 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q156 :); (Transfer.tr_arrow _ _ _ _ q109 q157 :) :); have q159 := (Transfer.tr_all (keys s) _ (fun ⦃i⦄ => i ∈ support
        (sum S z) → i ∈ splice S q110) (fun i ⦃i_1⦄ => i_1 ∈ DFinsupp.support (∑ i_2 ∈ q13 (q22.run i), q23 i i_2) → i_1 ∈ Finset.biUnion (q13 (q22.run i)) fun i_2 => DFinsupp.support (q23 i i_2)) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx q3 q5) q12) q22))) q158 :); have q162 := (fun (q160 : ShelfModel.Sample) => @q0 (q2 (q5.run (q12.run
        (q22.run q160)))) (q6 (q12.run (q22.run q160))) (q10 (q12.run (q22.run q160))) (q13 (q22.run q160)) (q23 q160) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q159 q162) :) :); (Transfer.discharge _ _ q25 _ _ q21 q164 :) :);
        (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ q10 (@Transfer.Prog.models_empty _) q11)) q165 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ q9 q167 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q168 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q170 :)
      exact Transfer.doneClose _ _ q172); clear s a I S z support_sum; intro s a I S z); intro k
  contrapose!
  simp only [DFinsupp.mem_support_toFun, Finset.mem_biUnion, DFinsupp.finsetSum_apply,
    not_exists, not_and, Decidable.not_not]
  intro h
  exact Finset.sum_eq_zero h
end

end Expr

def Coef.sum {k : Tag s} (S : HFinset I) (z : I ⟶ᵢ coefs k a) : Coef k a :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × (delta% ρ.2).Tag) × (delta% (delta% ρ.1).2).Target) × Finset
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2).Coef (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).Coef (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ∑ i ∈ (delta% (delta% ρ.1).2), (delta% ρ.2) i) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × (delta% ρ.2).Tag) × (delta% (delta% ρ.1).2).Target) × Finset (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2).Coef (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (Arr I (coefs k a)) (Transfer.Prog.push
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × (delta% ρ.2).Tag) × (delta% (delta% ρ.1).2).Target) (fun ρ => Finset (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (HFinset I) (Transfer.Prog.push
    ((ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × (delta% ρ.2).Tag) (fun ρ => (delta% (delta% ρ.1).2).Target) (targets s) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Alphabet) (fun ρ => (delta% ρ.2).Tag) (tags s)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Alphabet) (fixed Alphabet) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) s) k) a) S) z) (coefs k a) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q45 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage S q5) =>
         have q43 := (fun (q7 : ShelfModel.Sample → Alphabet) (q8 : Rep q4.stage s q7) => have q41 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → (q7 (q9.run i)).Tag) (q11 : Rep q9.stage k q10) => have q39 := (fun
         (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → (q7 (q9.run (q12.run i))).Target) (q14 : Rep q12.stage a q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2
         (q4.run (q9.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q7 (q9.run
         (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q8 q9) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags s) _ k _ (fun i => q10 (q12.run i)) q16 (Rep.reidx q11 q12) :);
         have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Target) (targets s) _ a _ q13 q17 q14 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ (coefs k a) _ (fun i => (q7 (q9.run (q12.run i))).Coef (q10 (q12.run i)) (q13 i)) q15 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q37 := (fun
         (q22 : Reidx q12.stage) (q23 : (i : ShelfModel.Sample) → q2 (q4.run (q9.run (q12.run (q22.run i)))) → (q7 (q9.run (q12.run (q22.run i)))).Coef (q10 (q12.run (q22.run i))) (q13 (q22.run i))) (q24 : Rep q22.stage z q23) =>
         have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q9) q12) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q4.run (q9.run (q12.run (q22.run i)))))
         (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q7 (q9.run (q12.run (q22.run i)))) q26 (Rep.reidx (Rep.reidx
         (Rep.reidx q8 q9) q12) q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags s) _ k _ (fun i => q10 (q12.run (q22.run i))) q27 (Rep.reidx (Rep.reidx q11 q12) q22) :); have q29 := (Transfer.Prog.models_push _
         (fun ρ => ρ.1.2.Target) (targets s) _ a _ (fun i => q13 (q22.run i)) q28 (Rep.reidx q14 q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.1.2) (HFinset I) _ S _ (fun i => q5 (q9.run (q12.run
         (q22.run i)))) q29 (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S q5 q6 q9) q12) q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2) (Arr I
         (coefs k a)) _ z _ q23 q30 q24 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q7 (q9.run (q12.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx
         (Rep.reidx q8 q9) q12) q22) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags s) _ k _ (fun i => q10 (q12.run (q22.run i))) q32 (Rep.reidx (Rep.reidx q11 q12) q22) :); have q34 := (Transfer.Prog.models_push _
         (fun ρ => ρ.1.2.Target) (targets s) _ a _ (fun i => q13 (q22.run i)) q33 (Rep.reidx q14 q22) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q34 :); have q36 := (@Transfer.Prog.fits q22.stage
         ((ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × ρ.2.Tag) × ρ.1.2.Target) × Finset ρ.1.1.1.2) × (ρ.1.1.1.1.2 → ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2)) (fun ρ => ρ.1.1.1.1.2.Coef ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
         ∑ i ∈ ρ.1.2, ρ.2 i) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × ρ.2.Tag) × ρ.1.2.Target) × Finset ρ.1.1.1.2) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2) (Arr I (coefs k a))
         (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × ρ.2.Tag) × ρ.1.2.Target) (fun ρ => Finset ρ.1.1.1.2) (HFinset I) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type _) × Alphabet) × ρ.2.Tag) (fun ρ =>
         ρ.1.2.Target) (targets s) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Alphabet) (fun ρ => ρ.2.Tag) (tags s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Alphabet) (fixed Alphabet)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) s) k) a) S) z) (coefs k a) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q9.run (q12.run (q22.run i))))⟩, q7 (q9.run (q12.run
         (q22.run i)))⟩, q10 (q12.run (q22.run i))⟩, q13 (q22.run i)⟩, q5 (q9.run (q12.run (q22.run i)))⟩, q23 i⟩) q31 q35 :); (Transfer.doneBase q22.stage _ q36 :) :); (Transfer.discharge _ _ (Arr I (coefs k a)) _ _ q21 q37 :) :);
         (Transfer.discharge _ _ (targets s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s q7 q8 q9))) q39 :) :); (Transfer.discharge _ _
         (tags s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ q7 (@Transfer.Prog.models_empty _) q8)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage
         (Type 2) Alphabet) q43 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q45 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q47 :)
       exact Transfer.doneClose _ _ q49))

namespace Expr
variable (S : HFinset I) (z : I ⟶ᵢ exprs a)

theorem row_sum (k : Tag s) (t : ℝˢ) (i : Store s) :
    (sum S z).row k t i = Coef.sum S (opack fun j => row (z j) k t i) := by
  (suffices q0 : ∀ {s : Alphabet} (k : s.Tag) {a : s.Target} {I : Type u_1} (S : Finset I) (z : I → Alphabet.Expr s a) (t : ℝ) (i : Alphabet.Store s), DFunLike.coe (∑ i ∈ S, z i) { tag := k, time := t, store := i } = ∑ i_1 ∈ S, (fun j =>
     DFunLike.coe (z j) { tag := k, time := t, store := i }) i_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q11 := targets s
      let q22 := exprs a
      let q28 := Arr I q22
      have q76 := fun (q37 : ShelfModel.Stage) => have q74 := (fun (q38 : ShelfModel.Sample → Type u_1) (q39 : Rep q37 I q38) => have q72 := (fun (q40 : Reidx q37) (q41 : (i : ShelfModel.Sample) → Finset (q38 (q40.run i)))
        (q42 : Rep q40.stage S q41) => have q70 := (fun (q43 : ShelfModel.Sample → Alphabet) (q44 : Rep q40.stage s q43) => have q68 := (fun (q45 : Reidx q40.stage) (q46 : (i : ShelfModel.Sample) → (q43 (q45.run i)).Target)
        (q47 : Rep q45.stage a q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q38 (q40.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx
        (Rep.reidx q39 q40) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q43 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q44 q45) :); have q50 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2.Target) q11 _ a _ q46 q49 q47 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) _ q22 _ (fun i => Alphabet.Expr (q43 (q45.run i)) (q46 i)) q48 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q67 := (fun (q54 : Reidx q45.stage)
        (q55 : (i : ShelfModel.Sample) → q38 (q40.run (q45.run (q54.run i))) → Alphabet.Expr (q43 (q45.run (q54.run i))) (q46 (q54.run i))) (q56 : Rep q54.stage z q55) => have q57 := (Rep.reidx (Rep.reidx (Rep.reidx q39 q40) q45) q54 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q38 (q40.run (q45.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q43 (q45.run (q54.run i))) q58 (Rep.reidx (Rep.reidx q44 q45) q54) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _
        (fun i => q46 (q54.run i)) q59 (Rep.reidx q47 q54) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ S _ (fun i => q41 (q45.run (q54.run i))) q60 (Rep.reidx (Rep.reidx q42 q45) q54) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q28 _ z _ q55 q61 q56 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q43 (q45.run (q54.run i)))
        (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx q44 q45) q54) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ (fun i => q46 (q54.run i)) q63 (Rep.reidx q47 q54) :);
        have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q64 :); have q66 := (@Transfer.Prog.fits q54.stage
        ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) × (ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2)) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ∑ i ∈ ρ.1.2, ρ.2 i) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q28 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target)
        (fun ρ => Finset ρ.1.1.2) (HFinset I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) (fun ρ => ρ.2.Target) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Alphabet) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) s) a) S) z) q22 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q38 (q40.run (q45.run (q54.run i)))⟩, q43 (q45.run (q54.run i))⟩, q46
        (q54.run i)⟩, q41 (q45.run (q54.run i))⟩, q55 i⟩) q62 q65 :); (Transfer.doneBase q54.stage _ q66 :) :); (Transfer.discharge _ _ q28 _ _ q53 q67 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ q43 (@Transfer.Prog.models_empty _) q44)) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40.stage (Type 2) Alphabet) q70 :) :); (Transfer.discharge _ _
        (HFinset I) _ _ (@Transfer.Prog.rep_readType q37 _ _ _ _ (@Transfer.Prog.models_push q37 (PUnit.{1}) _ _ _ I _ q38 (@Transfer.Prog.models_empty q37) q39)) q72 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type (u_1 + 1)) (Type u_1)) q74 :)
      let q110 := coefs k a
      let q116 := opack fun j => row (ieval z j) k t i
      have q141 := fun (q90 : ShelfModel.Stage) => have q139 := (fun (q91 : ShelfModel.Sample → Type u_1) (q92 : Rep q90 I q91) => have q137 := (fun (q93 : Reidx q90) (q94 : (i : ShelfModel.Sample) → Finset (q91 (q93.run i)))
        (q95 : Rep q93.stage S q94) => have q135 := (fun (q96 : ShelfModel.Sample → Alphabet) (q97 : Rep q93.stage s q96) => have q133 := (fun (q98 : Reidx q93.stage) (q99 : (i : ShelfModel.Sample) → (q96 (q98.run i)).Tag)
        (q100 : Rep q98.stage k q99) => have q131 := (fun (q101 : Reidx q98.stage) (q102 : (i : ShelfModel.Sample) → (q96 (q98.run (q101.run i))).Target) (q103 : Rep q101.stage a q102) => have q104 := (Rep.reidx (Rep.reidx
        (Rep.reidx q92 q93) q98) q101 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q91 (q93.run (q98.run (q101.run i)))) (@Transfer.Prog.models_empty q101.stage) q104 :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q96 (q98.run (q101.run i))) (@Transfer.Prog.models_empty q101.stage) (Rep.reidx (Rep.reidx q97 q98) q101) :); have q107 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2.Tag) (tags s) _ k _ (fun i => q99 (q101.run i)) q106 (Rep.reidx q100 q101) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Target) q11 _ a _ q102 q107 q103 :); have q109 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q108 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q110 _ (fun i => (q96 (q98.run (q101.run i))).Coef (q99 (q101.run i)) (q102 i)) q105 q109 :);
        have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :); have q129 := (fun (q113 : Reidx q101.stage) (q114 : (i : ShelfModel.Sample) → q91 (q93.run (q98.run (q101.run (q113.run i)))) → (q96 (q98.run (q101.run
        (q113.run i)))).Coef (q99 (q101.run (q113.run i))) (q102 (q113.run i))) (q115 : Rep q113.stage q116 q114) => have q117 := (Rep.reidx (Rep.reidx (Rep.reidx q97 q98) q101) q113 :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q91 (q93.run (q98.run (q101.run (q113.run i))))) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx q104 q113) :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q96 (q98.run (q101.run (q113.run i)))) q118 q117 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags s) _ k _ (fun i => q99 (q101.run (q113.run i))) q119 (Rep.reidx
        (Rep.reidx q100 q101) q113) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Target) q11 _ a _ (fun i => q102 (q113.run i)) q120 (Rep.reidx q103 q113) :); have q122 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.1.1.1.2) (HFinset I) _ S _ (fun i => q94 (q98.run (q101.run (q113.run i)))) q121 (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S q94 q95 q98) q101) q113) :); have q123 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2) (Arr I q110) _ q116 _ q114 q122 q115 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q96 (q98.run (q101.run (q113.run i))))
        (@Transfer.Prog.models_empty q113.stage) q117 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags s) _ k _ (fun i => q99 (q101.run (q113.run i))) q124 (Rep.reidx (Rep.reidx q100 q101) q113) :);
        have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Target) q11 _ a _ (fun i => q102 (q113.run i)) q125 (Rep.reidx q103 q113) :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q126 :);
        have q128 := (@Transfer.Prog.fits q113.stage ((ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Tag) × ρ.1.2.Target) × Finset ρ.1.1.1.2) × (ρ.1.1.1.1.2 → ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2)) (fun ρ =>
        ρ.1.1.1.1.2.Coef ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ∑ i ∈ ρ.1.2, ρ.2 i) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Tag) × ρ.1.2.Target) × Finset ρ.1.1.1.2) (fun ρ =>
        ρ.1.1.1.1.2 → ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2) (Arr I q110) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Tag) × ρ.1.2.Target) (fun ρ => Finset ρ.1.1.1.2) (HFinset I) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) (fun ρ => ρ.2.Tag) (tags s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1)
        (fun ρ => Alphabet) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) s) k) a) S) q116) q110 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q91 (q93.run (q98.run (q101.run (q113.run i))))⟩, q96
        (q98.run (q101.run (q113.run i)))⟩, q99 (q101.run (q113.run i))⟩, q102 (q113.run i)⟩, q94 (q98.run (q101.run (q113.run i)))⟩, q114 i⟩) q123 q127 :); (Transfer.doneBase q113.stage _ q128 :) :); (Transfer.discharge _ _
        (Arr I q110) _ _ q112 q129 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ s q96 q97 q98))) q131 :) :); (Transfer.discharge _ _ (tags s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ q96 (@Transfer.Prog.models_empty _) q97)) q133 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q93.stage (Type 2) Alphabet) q135 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q90 _ _ _ _ (@Transfer.Prog.models_push q90 (PUnit.{1}) _ _ _ I _ q91
        (@Transfer.Prog.models_empty q90) q92)) q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q90 (Type (u_1 + 1)) (Type u_1)) q139 :)
      have q190 := fun (q1 : ShelfModel.Stage) => have q188 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q186 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → (q2 (q5.run i)).Tag) (q7 : Rep q5.stage k q6) =>
        have q184 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → (q2 (q5.run (q8.run i))).Target) (q10 : Rep q8.stage a q9) => have q12 := (@Transfer.tr_std q8.stage (Type (u_1 + 1)) (Type u_1) :); have q183 := (fun
        (q13 : ShelfModel.Sample → Type u_1) (q14 : Rep q8.stage I q13) => have q181 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Finset (q13 (q15.run i))) (q17 : Rep q15.stage S q16) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q13 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q14 q15) :); have q19 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Target) q11 _ a _ (fun i => q9 (q15.run i)) q19 (Rep.reidx q10 q15) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
        (GermKit.U.standard (Type 1)) _ q22 _ (fun i => Alphabet.Expr (q2 (q5.run (q8.run (q15.run i)))) (q9 (q15.run i))) q18 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q180 := (fun
        (q25 : Reidx q15.stage) (q26 : (i : ShelfModel.Sample) → q13 (q15.run (q25.run i)) → Alphabet.Expr (q2 (q5.run (q8.run (q15.run (q25.run i))))) (q9 (q15.run (q25.run i)))) (q27 : Rep q25.stage z q26) => have q178 := (fun
        (q29 : ShelfModel.Sample → ℝ) (q30 : Rep q25.stage t q29) => have q176 := (fun (q31 : Reidx q25.stage) (q32 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q5.run (q8.run (q15.run (q25.run (q31.run i)))))))
        (q33 : Rep q31.stage i q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run (q15.run (q25.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ s _
        (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q25) q31) :); have q35 := (Rep.reidx (@Rep.reidx _ q11 _ a _ (Rep.reidx q10 q15) q25) q31 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Target) q11 _ a _ (fun i => q9 (q15.run (q25.run (q31.run i)))) q34 q35 :); have q77 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q15) q25) q31 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q13 (q15.run (q25.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run (q15.run (q25.run
        (q31.run i)))))) q78 (@Rep.reidx _ q4 _ s _ (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q25) q31) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ (fun i => q9 (q15.run
        (q25.run (q31.run i)))) q79 q35 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ S _ (fun i => q16 (q25.run (q31.run i))) q80 (Rep.reidx (Rep.reidx q17 q25) q31) :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q28 _ z _ (fun i => q26 (q31.run i)) q81 (@Rep.reidx _ q28 _ z q26 q27 q31) :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q76) _ q82 :); have q84 := (@Transfer.Prog.models_push q31.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet)
        (fun ρ => ρ.2.Target) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) a) (sum S z) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q25.run (q31.run i)))))⟩, q9 (q15.run (q25.run (q31.run i)))⟩)
        (fun i => ∑ i_1 ∈ q16 (q25.run (q31.run i)), q26 (q31.run i) i_1) q36 q83 :); have q85 := (Rep.reidx (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k q6 q7 q8) q15) q25) q31 :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Tag) (tags s) _ k _ (fun i => q6 (q8.run (q15.run (q25.run (q31.run i))))) q84 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ (fun i => q29
        (q31.run i)) q86 (Rep.reidx q30 q31) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.1.1.1.2) (stores s) _ i _ q32 q87 q33 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@row._proof_1 s a
        (sum S z) k t i) _ q88 :); have q160 := (fun (q142 : Obj.El I) (q143 : Reidx q31.stage) (q144 : (i : ShelfModel.Sample) → q13 (q15.run (q25.run (q31.run (q143.run i))))) (q145 : Rep q143.stage q142 q144) =>
        have q146 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run (q15.run (q25.run (q31.run (q143.run i))))))) (@Transfer.Prog.models_empty q143.stage) (@Rep.reidx _ q4 _ s _ (@Rep.reidx _ q4 _ s _
        (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q25) q31) q143) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ (fun i => q9 (q15.run (q25.run (q31.run (q143.run i))))) q146
        (@Rep.reidx _ q11 _ a _ q35 q143) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q13 (q15.run (q25.run (q31.run (q143.run i)))))
        (@Transfer.Prog.models_empty q143.stage) (Rep.reidx q77 q143) :); have q149 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q147 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
        (GermKit.U.standard (Type 1)) _ q22 _ (fun i => Alphabet.Expr (q2 (q5.run (q8.run (q15.run (q25.run (q31.run (q143.run i))))))) (q9 (q15.run (q25.run (q31.run (q143.run i)))))) q148 q149 :); have q151 := (Rep.reidx
        (@Rep.reidx _ q28 _ z q26 q27 q31) q143 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ z _ (fun i => q26 (q31.run (q143.run i))) q150 q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q142 _ q144 q152 q145 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q22 z q142) _ q153 :); have q155 := (@Transfer.Prog.models_push q143.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target)
        (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) a) (ieval z q142) (fun i =>
        ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q25.run (q31.run (q143.run i))))))⟩, q9 (q15.run (q25.run (q31.run (q143.run i))))⟩) (fun i => q26 (q31.run (q143.run i)) (q144 i)) q147 q154 :); have q156 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2.Tag) (tags s) _ k _ (fun i => q6 (q8.run (q15.run (q25.run (q31.run (q143.run i)))))) q155 (@Rep.reidx _ _ _ k _ q85 q143) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ (fun i => q29
        (q31.run (q143.run i))) q156 (Rep.reidx (Rep.reidx q30 q31) q143) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.1.1.1.2) (stores s) _ i _ (fun i => q32 (q143.run i)) q157
        (@Rep.reidx _ _ _ i q32 q33 q143) :); (Transfer.Prog.rep_read _ _ _ _ _ (@row._proof_1 s a (ieval z q142) k t i) _ q158 :) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags s) _ k _ (fun i => q6 (q8.run (q15.run
        (q25.run (q31.run i))))) q34 q85 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Target) q11 _ a _ (fun i => q9 (q15.run (q25.run (q31.run i)))) q161 q35 :); have q163 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.1.2.Coef ρ.1.2 ρ.2) _ _ q162 :); have q164 := (@opack_rep ((q31.stage : ShelfModel.Stage) :) ((I : Obj) :) ((q110 : Obj) :) (((fun j => row (ieval z j) k t i) : (Obj.El I → Coef k a)) :) (((fun i => q13 (q15.run (q25.run
        (q31.run i)))) : (ShelfModel.Sample → Type u_1)) :) (((fun i => (q2 (q5.run (q8.run (q15.run (q25.run (q31.run i)))))).Coef (q6 (q8.run (q15.run (q25.run (q31.run i))))) (q9 (q15.run (q25.run
        (q31.run i))))) : (ShelfModel.Sample → Type)) :) (((fun i j => DFunLike.coe (q26 (q31.run i) j) { tag := q6 (q8.run (q15.run (q25.run (q31.run i)))), time := q29 (q31.run i), store := q32 i }) : ((i : ShelfModel.Sample) → q13
        (q15.run (q25.run (q31.run i))) → (q2 (q5.run (q8.run (q15.run (q25.run (q31.run i)))))).Coef { tag := q6 (q8.run (q15.run (q25.run (q31.run i)))), time := q29 (q31.run i), store := q32 i : Alphabet.Key (q2 (q5.run (q8.run (q15.run
        (q25.run (q31.run i)))))) }.tag (q9 (q15.run (q25.run (q31.run i)))))) :) q77 q163 q160 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags s) _ k _ (fun i => q6 (q8.run (q15.run (q25.run
        (q31.run i))))) q79 q85 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Target) q11 _ a _ (fun i => q9 (q15.run (q25.run (q31.run i)))) q165 q35 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.1.2)
        (HFinset I) _ S _ (fun i => q16 (q25.run (q31.run i))) q166 (Rep.reidx (Rep.reidx q17 q25) q31) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2) (Arr I q110) _ q116 _ (fun i j =>
        DFunLike.coe (q26 (q31.run i) j) { tag := q6 (q8.run (q15.run (q25.run (q31.run i)))), time := q29 (q31.run i), store := q32 i }) q167 q164 :); have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q141) _ q168 :);
        have q170 := (Transfer.tr_eq _ _ (row (sum S z) k t i) (Coef.sum S q116) _ _ q89 q169 :);
        have q174 : (∀ (q171 : ShelfModel.Sample), DFunLike.coe (∑ i ∈ q16 (q25.run (q31.run q171)), q26 (q31.run q171) i) { tag := q6 (q8.run (q15.run (q25.run (q31.run q171)))), time := q29 (q31.run q171), store := q32 q171 } = ∑ i ∈ q16
          (q25.run (q31.run q171)), (fun j => DFunLike.coe (q26 (q31.run q171) j) { tag := q6 (q8.run (q15.run (q25.run (q31.run q171)))), time := q29 (q31.run q171), store := q32 q171 }) i) := (fun (q171 : ShelfModel.Sample) =>
        let q172 := (q15.run (q25.run (q31.run q171)) :); (@q0 (q2 (q5.run (q8.run q172))) (q6 (q8.run q172)) (q9 q172) (q13 q172) (q16 (q25.run (q31.run q171))) (q26 (q31.run q171)) (q29 (q31.run q171)) (q32 q171) :) :);
        (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q170 q174) :) :); (Transfer.discharge _ _ (stores s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q25))) q176 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℝ) q178 :) :);
        (Transfer.discharge _ _ q28 _ _ q24 q180 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ q13 (@Transfer.Prog.models_empty _) q14)) q181 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ q12 q183 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ s q2 q3 q5))) q184 :) :); (Transfer.discharge _ _ (tags s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q186 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q188 :)
      exact Transfer.doneClose _ _ q190); clear s a I S z row_sum k t i; intro s k a I S z t i); exact DFinsupp.finsetSum_apply ..

theorem map_sum (w : WireMap a b) :
    w.map (sum S z) = sum S (opack fun i => w.map (z i)) := by
  (suffices q0 : ∀ {s : Alphabet} {b a : s.Target} (w : Alphabet.WireMap s a b) {I : Type u_1} (S : Finset I) (z : I → Alphabet.Expr s a), DFunLike.coe (Alphabet.Expr.map w) (∑ i ∈ S, z i) = ∑ i ∈ S, (fun i => DFunLike.coe
     (Alphabet.Expr.map w) (z i)) i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q8 := targets s
      let q30 := exprs a
      let q36 := Arr I q30
      have q82 := fun (q43 : ShelfModel.Stage) => have q80 := (fun (q44 : ShelfModel.Sample → Type u_1) (q45 : Rep q43 I q44) => have q78 := (fun (q46 : Reidx q43) (q47 : (i : ShelfModel.Sample) → Finset (q44 (q46.run i)))
        (q48 : Rep q46.stage S q47) => have q76 := (fun (q49 : ShelfModel.Sample → Alphabet) (q50 : Rep q46.stage s q49) => have q74 := (fun (q51 : Reidx q46.stage) (q52 : (i : ShelfModel.Sample) → (q49 (q51.run i)).Target)
        (q53 : Rep q51.stage a q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q44 (q46.run (q51.run i))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx
        (Rep.reidx q45 q46) q51) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q49 (q51.run i)) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx q50 q51) :); have q56 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2.Target) q8 _ a _ q52 q55 q53 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q30 _
        (fun i => Alphabet.Expr (q49 (q51.run i)) (q52 i)) q54 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q58 :); have q73 := (fun (q60 : Reidx q51.stage) (q61 : (i : ShelfModel.Sample) → q44 (q46.run
        (q51.run (q60.run i))) → Alphabet.Expr (q49 (q51.run (q60.run i))) (q52 (q60.run i))) (q62 : Rep q60.stage z q61) => have q63 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q46) q51) q60 :); have q64 := (Transfer.Prog.models_push _
        (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q44 (q46.run (q51.run (q60.run i)))) (@Transfer.Prog.models_empty q60.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i =>
        q49 (q51.run (q60.run i))) q64 (Rep.reidx (Rep.reidx q50 q51) q60) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q52 (q60.run i)) q65 (Rep.reidx q53 q60) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ S _ (fun i => q47 (q51.run (q60.run i))) q66 (Rep.reidx (Rep.reidx q48 q51) q60) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q36 _ z _ q61 q67 q62 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q49 (q51.run (q60.run i))) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx
        (Rep.reidx q50 q51) q60) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q52 (q60.run i)) q69 (Rep.reidx q53 q60) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) _ _ q70 :); have q72 := (@Transfer.Prog.fits q60.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) × (ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2)) (fun ρ =>
        Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ∑ i ∈ ρ.1.2, ρ.2 i) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q36
        (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) (fun ρ => Finset ρ.1.1.2) (HFinset I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) (fun ρ => ρ.2.Target) q8
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Alphabet) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) s) a) S) z) q30 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q44 (q46.run
        (q51.run (q60.run i)))⟩, q49 (q51.run (q60.run i))⟩, q52 (q60.run i)⟩, q47 (q51.run (q60.run i))⟩, q61 i⟩) q68 q71 :); (Transfer.doneBase q60.stage _ q72 :) :); (Transfer.discharge _ _ q36 _ _ q59 q73 :) :);
        (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ q49 (@Transfer.Prog.models_empty _) q50)) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q46.stage (Type 2) Alphabet) q76 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q43 _ _ _ _ (@Transfer.Prog.models_push q43 (PUnit.{1}) _ _ _ I _ q44
        (@Transfer.Prog.models_empty q43) q45)) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type (u_1 + 1)) (Type u_1)) q80 :)
      let q111 := opack fun i => WireMap.map w (ieval z i)
      have q132 := fun (q91 : ShelfModel.Stage) => have q130 := (fun (q92 : ShelfModel.Sample → Type u_1) (q93 : Rep q91 I q92) => have q128 := (fun (q94 : Reidx q91) (q95 : (i : ShelfModel.Sample) → Finset (q92 (q94.run i)))
        (q96 : Rep q94.stage S q95) => have q126 := (fun (q97 : ShelfModel.Sample → Alphabet) (q98 : Rep q94.stage s q97) => have q124 := (fun (q99 : Reidx q94.stage) (q100 : (i : ShelfModel.Sample) → (q97 (q99.run i)).Target)
        (q101 : Rep q99.stage b q100) => have q102 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q92 (q94.run (q99.run i))) (@Transfer.Prog.models_empty q99.stage) (Rep.reidx
        (Rep.reidx q93 q94) q99) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q97 (q99.run i)) (@Transfer.Prog.models_empty q99.stage) (Rep.reidx q98 q99) :); have q104 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2.Target) q8 _ b _ q100 q103 q101 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _
        (exprs b) _ (fun i => Alphabet.Expr (q97 (q99.run i)) (q100 i)) q102 q105 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q106 :); have q122 := (fun (q108 : Reidx q99.stage)
        (q109 : (i : ShelfModel.Sample) → q92 (q94.run (q99.run (q108.run i))) → Alphabet.Expr (q97 (q99.run (q108.run i))) (q100 (q108.run i))) (q110 : Rep q108.stage q111 q109) => have q112 := (Rep.reidx (Rep.reidx
        (Rep.reidx q93 q94) q99) q108 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q92 (q94.run (q99.run (q108.run i)))) (@Transfer.Prog.models_empty q108.stage) q112 :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q97 (q99.run (q108.run i))) q113 (Rep.reidx (Rep.reidx q98 q99) q108) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ b _
        (fun i => q100 (q108.run i)) q114 (Rep.reidx q101 q108) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ S _ (fun i => q95 (q99.run (q108.run i))) q115 (Rep.reidx (Rep.reidx q96 q99) q108) :);
        have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) (Arr I (exprs b)) _ q111 _ q109 q116 q110 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q97 (q99.run
        (q108.run i))) (@Transfer.Prog.models_empty q108.stage) (Rep.reidx (Rep.reidx q98 q99) q108) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ b _ (fun i => q100 (q108.run i)) q118 (Rep.reidx q101 q108) :);
        have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q119 :); have q121 := (@Transfer.Prog.fits q108.stage
        ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) × (ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2)) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ∑ i ∈ ρ.1.2, ρ.2 i) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) (Arr I (exprs b)) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) (fun ρ => Finset ρ.1.1.2) (HFinset I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) (fun ρ => ρ.2.Target) q8 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type u_1) (fun ρ => Alphabet) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) s) b) S) q111) (exprs b) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q92 (q94.run (q99.run
        (q108.run i)))⟩, q97 (q99.run (q108.run i))⟩, q100 (q108.run i)⟩, q95 (q99.run (q108.run i))⟩, q109 i⟩) q117 q120 :); (Transfer.doneBase q108.stage _ q121 :) :); (Transfer.discharge _ _ (Arr I (exprs b)) _ _ q107 q122 :) :);
        (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ q97 (@Transfer.Prog.models_empty _) q98)) q124 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q94.stage (Type 2) Alphabet) q126 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q91 _ _ _ _ (@Transfer.Prog.models_push q91 (PUnit.{1}) _ _ _ I _ q92
        (@Transfer.Prog.models_empty q91) q93)) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91 (Type (u_1 + 1)) (Type u_1)) q130 :)
      have q172 := fun (q1 : ShelfModel.Stage) => have q170 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q168 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → (q2 (q5.run i)).Target)
        (q7 : Rep q5.stage b q6) => have q166 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → (q2 (q5.run (q9.run i))).Target) (q11 : Rep q9.stage a q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ q10 q12 q11 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Target) q8 _ b _ (fun i => q6 (q9.run i)) q13 (Rep.reidx q7 q9) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) _ _ q14 :);
        have q165 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → Alphabet.WireMap (q2 (q5.run (q9.run (q16.run i)))) (q10 (q16.run i)) (q6 (q9.run (q16.run i)))) (q18 : Rep q16.stage w q17) =>
        have q19 := (@Transfer.tr_std q16.stage (Type (u_1 + 1)) (Type u_1) :); have q164 := (fun (q20 : ShelfModel.Sample → Type u_1) (q21 : Rep q16.stage I q20) => have q162 := (fun (q22 : Reidx q16.stage)
        (q23 : (i : ShelfModel.Sample) → Finset (q20 (q22.run i))) (q24 : Rep q22.stage S q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q20 (q22.run i))
        (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q21 q22) :); have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q16) q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2
        (q5.run (q9.run (q16.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q10 (q16.run (q22.run i))) q27 (Rep.reidx
        (Rep.reidx q11 q16) q22) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q30 _ (fun i =>
        Alphabet.Expr (q2 (q5.run (q9.run (q16.run (q22.run i))))) (q10 (q16.run (q22.run i)))) q25 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q161 := (fun (q33 : Reidx q22.stage)
        (q34 : (i : ShelfModel.Sample) → q20 (q22.run (q33.run i)) → Alphabet.Expr (q2 (q5.run (q9.run (q16.run (q22.run (q33.run i)))))) (q10 (q16.run (q22.run (q33.run i))))) (q35 : Rep q33.stage z q34) =>
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q9.run (q16.run (q22.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ q4 _ s _ q26 q33) :); have q38 := (Rep.reidx
        (Rep.reidx (Rep.reidx q11 q16) q22) q33 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q10 (q16.run (q22.run (q33.run i)))) q37 q38 :); have q40 := (Rep.reidx (@Rep.reidx _ q8 _ b _
        (@Rep.reidx _ q8 _ b _ (Rep.reidx q7 q9) q16) q22) q33 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Target) q8 _ b _ (fun i => q6 (q9.run (q16.run (q22.run (q33.run i))))) q39 q40 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) (maps a b) _ w _ (fun i => q17 (q22.run (q33.run i))) q41 (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w q17 q18 q22) q33) :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q20 (q22.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q21 q22) q33) :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q9.run (q16.run (q22.run (q33.run i)))))) q83 (@Rep.reidx _ q4 _ s _ q26 q33) :); have q85 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Target) q8 _ a _ (fun i => q10 (q16.run (q22.run (q33.run i)))) q84 q38 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ S _ (fun i => q23 (q33.run i)) q85 (Rep.reidx q24 q33) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q36 _ z _ q34 q86 q35 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q82) _ q87 :);
        have q89 := (@Transfer.Prog.models_push q33.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Target) × Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q30 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Target) (fun ρ => Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) (maps a b) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Target) q8
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) a) b) w) (sum S z) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q16.run (q22.run
        (q33.run i)))))⟩, q10 (q16.run (q22.run (q33.run i)))⟩, q6 (q9.run (q16.run (q22.run (q33.run i))))⟩, q17 (q22.run (q33.run i))⟩) (fun i => ∑ i_1 ∈ q23 (q33.run i), q34 i i_1) q42 q88 :);
        have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@WireMap.map._proof_1 s a b w (sum S z)) _ q89 :); have q149 := (fun (q133 : Obj.El I) (q134 : Reidx q33.stage) (q135 : (i : ShelfModel.Sample) → q20 (q22.run (q33.run (q134.run i))))
        (q136 : Rep q134.stage q133 q135) => have q137 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q9.run (q16.run (q22.run (q33.run (q134.run i))))))) (@Transfer.Prog.models_empty q134.stage)
        (@Rep.reidx _ q4 _ s _ (@Rep.reidx _ q4 _ s _ q26 q33) q134) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q10 (q16.run (q22.run (q33.run (q134.run i))))) q137 (Rep.reidx q38 q134) :);
        have q139 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Target) q8 _ b _ (fun i => q6 (q9.run (q16.run (q22.run (q33.run (q134.run i)))))) q138 (@Rep.reidx _ q8 _ b _ q40 q134) :); have q140 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) (maps a b) _ w _ (fun i => q17 (q22.run (q33.run (q134.run i)))) q139 (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w q17 q18 q22) q33) q134) :); have q141 := (Rep.reidx
        (Rep.reidx (Rep.reidx q21 q22) q33) q134 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q20 (q22.run (q33.run (q134.run i))))
        (@Transfer.Prog.models_empty q134.stage) q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q30 _ (fun i => Alphabet.Expr (q2 (q5.run (q9.run (q16.run (q22.run (q33.run
        (q134.run i))))))) (q10 (q16.run (q22.run (q33.run (q134.run i)))))) q142 (@Transfer.Prog.rep_readType _ _ _ _ _ q138) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q36 _ z _ (fun i => q34 (q134.run i)) q143
        (Rep.reidx q35 q134) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q133 _ q135 q144 q136 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q30 z q133) _ q145 :);
        have q147 := (@Transfer.Prog.models_push q134.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Target) × Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q30 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Target) (fun ρ => Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) (maps a b) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Target) q8
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) a) b) w) (ieval z q133) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q16.run
        (q22.run (q33.run (q134.run i))))))⟩, q10 (q16.run (q22.run (q33.run (q134.run i))))⟩, q6 (q9.run (q16.run (q22.run (q33.run (q134.run i)))))⟩, q17 (q22.run (q33.run (q134.run i)))⟩) (fun i => q34 (q134.run i)
        (q135 i)) q140 q146 :); (Transfer.Prog.rep_read _ _ _ _ _ (@WireMap.map._proof_1 s a b w (ieval z q133)) _ q147 :) :); have q150 := (opack_rep _ (exprs b) (fun i => WireMap.map w (ieval z i)) _ _ (fun i i_1 => DFunLike.coe
        (Alphabet.Expr.map (q17 (q22.run (q33.run i)))) (q34 i i_1)) (Rep.reidx (Rep.reidx q21 q22) q33) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ b _ _ q37 q40)) q149 :);
        have q151 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ b _ (fun i => q6 (q9.run (q16.run (q22.run (q33.run i))))) q84 q40 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ S _
        (fun i => q23 (q33.run i)) q151 (Rep.reidx q24 q33) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) (Arr I (exprs b)) _ q111 _ (fun i i_1 => DFunLike.coe (Alphabet.Expr.map (q17
        (q22.run (q33.run i)))) (q34 i i_1)) q152 q150 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q132) _ q153 :); have q155 := (Transfer.tr_eq _ _ (WireMap.map w (sum S z)) (sum S q111) _ _ q90 q154 :);
        have q159 : (∀ (q156 : ShelfModel.Sample), DFunLike.coe (Alphabet.Expr.map (q17 (q22.run (q33.run q156)))) (∑ i ∈ q23 (q33.run q156), q34 q156 i) = ∑ i ∈ q23 (q33.run q156), (fun i => DFunLike.coe (Alphabet.Expr.map (q17 (q22.run
          (q33.run q156)))) (q34 q156 i)) i) := (fun (q156 : ShelfModel.Sample) => let q157 := (q16.run (q22.run (q33.run q156)) :); (@q0 (q2 (q5.run (q9.run q157))) (q6 (q9.run q157)) (q10 q157) (q17 (q22.run (q33.run q156))) (q20 (q22.run
        (q33.run q156))) (q23 (q33.run q156)) (q34 q156) :) :); (Transfer.doneBase q33.stage _ (Transfer.finish _ _ q155 q159) :) :); (Transfer.discharge _ _ q36 _ _ q32 q161 :) :); (Transfer.discharge _ _ (HFinset I) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ q20 (@Transfer.Prog.models_empty _) q21)) q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ q19 q164 :) :); (Transfer.discharge _ _
        (maps a b) _ _ q15 q165 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ s q2 q3 q5))) q166 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q168 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q170 :)
      exact Transfer.doneClose _ _ q172); clear s a b I S z map_sum w; intro s b a w I S z); exact _root_.map_sum ..

theorem act_sum (u : Op s) :
    u ⋆ₑ sum S z = sum S (opack fun i => u ⋆ₑ z i) := by
  (suffices q0 : ∀ {s : Alphabet} {a : s.Target} (u : Alphabet.Op s) {I : Type u_1} (S : Finset I) (z : I → Alphabet.Expr s a), DFunLike.coe (u a) (∑ i ∈ S, z i) = ∑ i ∈ S, (fun i => DFunLike.coe (u a) (z i)) i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := targets s
      let q21 := exprs a
      let q27 := Arr I q21
      have q71 := fun (q32 : ShelfModel.Stage) => have q69 := (fun (q33 : ShelfModel.Sample → Type u_1) (q34 : Rep q32 I q33) => have q67 := (fun (q35 : Reidx q32) (q36 : (i : ShelfModel.Sample) → Finset (q33 (q35.run i)))
        (q37 : Rep q35.stage S q36) => have q65 := (fun (q38 : ShelfModel.Sample → Alphabet) (q39 : Rep q35.stage s q38) => have q63 := (fun (q40 : Reidx q35.stage) (q41 : (i : ShelfModel.Sample) → (q38 (q40.run i)).Target)
        (q42 : Rep q40.stage a q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q33 (q35.run (q40.run i))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx
        (Rep.reidx q34 q35) q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q38 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q39 q40) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q41 q44 q42 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        Type 1) (GermKit.U.standard (Type 1)) _ q21 _ (fun i => Alphabet.Expr (q38 (q40.run i)) (q41 i)) q43 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q62 := (fun (q49 : Reidx q40.stage)
        (q50 : (i : ShelfModel.Sample) → q33 (q35.run (q40.run (q49.run i))) → Alphabet.Expr (q38 (q40.run (q49.run i))) (q41 (q49.run i))) (q51 : Rep q49.stage z q50) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx q34 q35) q40) q49 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q33 (q35.run (q40.run (q49.run i)))) (@Transfer.Prog.models_empty q49.stage) q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q38 (q40.run (q49.run i))) q53 (Rep.reidx (Rep.reidx q39 q40) q49) :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Target) q7 _ a _ (fun i => q41 (q49.run i)) q54 (Rep.reidx q42 q49) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ S _ (fun i => q36 (q40.run (q49.run i))) q55 (Rep.reidx
        (Rep.reidx q37 q40) q49) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q27 _ z _ q50 q56 q51 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
        (fun i => q38 (q40.run (q49.run i))) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx (Rep.reidx q39 q40) q49) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q41 (q49.run i)) q58
        (Rep.reidx q42 q49) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q59 :); have q61 := (@Transfer.Prog.fits q49.stage
        ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) × (ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2)) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ∑ i ∈ ρ.1.2, ρ.2 i) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q27 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target)
        (fun ρ => Finset ρ.1.1.2) (HFinset I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Alphabet) (fixed Alphabet)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) s) a) S) z) q21 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q33 (q35.run (q40.run (q49.run i)))⟩, q38 (q40.run (q49.run i))⟩, q41
        (q49.run i)⟩, q36 (q40.run (q49.run i))⟩, q50 i⟩) q57 q60 :); (Transfer.doneBase q49.stage _ q61 :) :); (Transfer.discharge _ _ q27 _ _ q48 q62 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ q38 (@Transfer.Prog.models_empty _) q39)) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35.stage (Type 2) Alphabet) q65 :) :); (Transfer.discharge _ _
        (HFinset I) _ _ (@Transfer.Prog.rep_readType q32 _ _ _ _ (@Transfer.Prog.models_push q32 (PUnit.{1}) _ _ _ I _ q33 (@Transfer.Prog.models_empty q32) q34)) q67 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type (u_1 + 1)) (Type u_1)) q69 :)
      let q100 := opack fun i => Op.act u (ieval z i)
      have q120 := fun (q80 : ShelfModel.Stage) => have q118 := (fun (q81 : ShelfModel.Sample → Type u_1) (q82 : Rep q80 I q81) => have q116 := (fun (q83 : Reidx q80) (q84 : (i : ShelfModel.Sample) → Finset (q81 (q83.run i)))
        (q85 : Rep q83.stage S q84) => have q114 := (fun (q86 : ShelfModel.Sample → Alphabet) (q87 : Rep q83.stage s q86) => have q112 := (fun (q88 : Reidx q83.stage) (q89 : (i : ShelfModel.Sample) → (q86 (q88.run i)).Target)
        (q90 : Rep q88.stage a q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q81 (q83.run (q88.run i))) (@Transfer.Prog.models_empty q88.stage) (Rep.reidx
        (Rep.reidx q82 q83) q88) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q86 (q88.run i)) (@Transfer.Prog.models_empty q88.stage) (Rep.reidx q87 q88) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q89 q92 q90 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
        Type 1) (GermKit.U.standard (Type 1)) _ q21 _ (fun i => Alphabet.Expr (q86 (q88.run i)) (q89 i)) q91 q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q95 :); have q111 := (fun (q97 : Reidx q88.stage)
        (q98 : (i : ShelfModel.Sample) → q81 (q83.run (q88.run (q97.run i))) → Alphabet.Expr (q86 (q88.run (q97.run i))) (q89 (q97.run i))) (q99 : Rep q97.stage q100 q98) => have q101 := (Rep.reidx (Rep.reidx
        (Rep.reidx q82 q83) q88) q97 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q81 (q83.run (q88.run (q97.run i)))) (@Transfer.Prog.models_empty q97.stage) q101 :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q86 (q88.run (q97.run i))) q102 (Rep.reidx (Rep.reidx q87 q88) q97) :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Target) q7 _ a _ (fun i => q89 (q97.run i)) q103 (Rep.reidx q90 q97) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ S _ (fun i => q84 (q88.run (q97.run i))) q104 (Rep.reidx
        (Rep.reidx q85 q88) q97) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q27 _ q100 _ q98 q105 q99 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q86 (q88.run (q97.run i))) (@Transfer.Prog.models_empty q97.stage) (Rep.reidx (Rep.reidx q87 q88) q97) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q89
        (q97.run i)) q107 (Rep.reidx q90 q97) :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q108 :); have q110 := (@Transfer.Prog.fits q97.stage
        ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) × (ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2)) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ∑ i ∈ ρ.1.2, ρ.2 i) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q27 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target)
        (fun ρ => Finset ρ.1.1.2) (HFinset I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Alphabet) (fixed Alphabet)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) s) a) S) q100) q21 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q81 (q83.run (q88.run (q97.run i)))⟩, q86 (q88.run (q97.run i))⟩, q89
        (q97.run i)⟩, q84 (q88.run (q97.run i))⟩, q98 i⟩) q106 q109 :); (Transfer.doneBase q97.stage _ q110 :) :); (Transfer.discharge _ _ q27 _ _ q96 q111 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ q86 (@Transfer.Prog.models_empty _) q87)) q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83.stage (Type 2) Alphabet) q114 :) :); (Transfer.discharge _ _
        (HFinset I) _ _ (@Transfer.Prog.rep_readType q80 _ _ _ _ (@Transfer.Prog.models_push q80 (PUnit.{1}) _ _ _ I _ q81 (@Transfer.Prog.models_empty q80) q82)) q116 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q80 (Type (u_1 + 1)) (Type u_1)) q118 :)
      have q158 := fun (q1 : ShelfModel.Stage) => have q156 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q154 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Target)
        (q6 : Rep q4.stage a q5) => have q152 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Alphabet.Op (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage u q9) => have q11 := (@Transfer.tr_std q8.stage (Type (u_1 + 1))
        (Type u_1) :); have q151 := (fun (q12 : ShelfModel.Sample → Type u_1) (q13 : Rep q8.stage I q12) => have q149 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Finset (q12 (q14.run i))) (q16 : Rep q14.stage S q15) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q12 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q13 q14) :); have q18 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.Target) q7 _ a _ (fun i => q5 (q8.run (q14.run i))) q18 (Rep.reidx (Rep.reidx q6 q8) q14) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _
        (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q21 _ (fun i => Alphabet.Expr (q2 (q4.run (q8.run (q14.run i)))) (q5 (q8.run (q14.run i)))) q17 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :);
        have q148 := (fun (q24 : Reidx q14.stage) (q25 : (i : ShelfModel.Sample) → q12 (q14.run (q24.run i)) → Alphabet.Expr (q2 (q4.run (q8.run (q14.run (q24.run i))))) (q5 (q8.run (q14.run (q24.run i))))) (q26 : Rep q24.stage z q25) =>
        have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q14.run (q24.run i)))))
        (@Transfer.Prog.models_empty q24.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5 (q8.run (q14.run (q24.run i)))) q29 (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q14) q24) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.1.2) (ops s) _ u _ (fun i => q9 (q14.run (q24.run i))) q30 (Rep.reidx (Rep.reidx q10 q14) q24) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ I _ (fun i => q12 (q14.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q13 q14) q24) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q14.run (q24.run i))))) q72 q28 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5 (q8.run (q14.run (q24.run i)))) q73 (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q8) q14) q24) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ S _ (fun i => q15 (q24.run i)) q74 (Rep.reidx q16 q24) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q27 _ z _ q25 q75 q26 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ q76 :); have q78 := (@Transfer.Prog.models_push q24.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) q21 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Op ρ.1.2) (ops s)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) u) (sum S z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run
        (q24.run i))))⟩, q5 (q8.run (q14.run (q24.run i)))⟩, q9 (q14.run (q24.run i))⟩) (fun i => ∑ i_1 ∈ q15 (q24.run i), q25 i i_1) q31 q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.act._proof_1 s a u (sum S z)) _ q78 :);
        have q138 := (fun (q121 : Obj.El I) (q122 : Reidx q24.stage) (q123 : (i : ShelfModel.Sample) → q12 (q14.run (q24.run (q122.run i)))) (q124 : Rep q122.stage q121 q123) => have q125 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q14.run (q24.run (q122.run i)))))) (@Transfer.Prog.models_empty q122.stage) (@Rep.reidx _ _ _ s _ q28 q122) :); have q126 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q8) q14) q24) q122 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5 (q8.run (q14.run (q24.run (q122.run i))))) q125 q126 :); have q128 := (Rep.reidx (Rep.reidx
        (Rep.reidx q10 q14) q24) q122 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.1.2) (ops s) _ u _ (fun i => q9 (q14.run (q24.run (q122.run i)))) q127 q128 :); have q130 := (Rep.reidx (Rep.reidx
        (Rep.reidx q13 q14) q24) q122 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q12 (q14.run (q24.run (q122.run i)))) (@Transfer.Prog.models_empty q122.stage) q130 :);
        have q132 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q21 _ (fun i => Alphabet.Expr (q2 (q4.run (q8.run (q14.run (q24.run (q122.run i)))))) (q5 (q8.run (q14.run (q24.run (q122.run i)))))) q131
        (@Transfer.Prog.rep_readType _ _ _ _ _ q127) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q27 _ z _ (fun i => q25 (q122.run i)) q132 (Rep.reidx q26 q122) :); have q134 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) I _ q121 _ q123 q133 q124 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q21 z q121) _ q134 :); have q136 := (@Transfer.Prog.models_push q122.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) q21 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Op ρ.1.2) (ops s)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) u) (ieval z q121) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run
        (q14.run (q24.run (q122.run i)))))⟩, q5 (q8.run (q14.run (q24.run (q122.run i))))⟩, q9 (q14.run (q24.run (q122.run i)))⟩) (fun i => q25 (q122.run i) (q123 i)) q129 q135 :); (Transfer.Prog.rep_read _ _ _ _ _ (@Op.act._proof_1 s a u
        (ieval z q121)) _ q136 :) :); have q139 := (opack_rep _ q21 (fun i => Op.act u (ieval z i)) _ _ (fun i i_1 => DFunLike.coe (q9 (q14.run (q24.run i)) (q5 (q8.run (q14.run (q24.run i))))) (q25 i i_1)) (Rep.reidx
        (Rep.reidx q13 q14) q24) (@Transfer.Prog.rep_readType _ _ _ _ _ q30) q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q27 _ q100 _ (fun i i_1 => DFunLike.coe (q9 (q14.run
        (q24.run i)) (q5 (q8.run (q14.run (q24.run i))))) (q25 i i_1)) q75 q139 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q120) _ q140 :); have q142 := (Transfer.tr_eq _ _ (Op.act u (sum S z))
        (sum S q100) _ _ q79 q141 :); have q146 : (∀ (q143 : ShelfModel.Sample), DFunLike.coe (q9 (q14.run (q24.run q143)) (q5 (q8.run (q14.run (q24.run q143))))) (∑ i ∈ q15 (q24.run q143), q25 q143 i) = ∑ i ∈ q15 (q24.run q143), (fun i =>
                                        DFunLike.coe (q9 (q14.run (q24.run q143)) (q5 (q8.run (q14.run (q24.run q143))))) (q25 q143 i)) i) := (fun (q143 : ShelfModel.Sample) => let q144 := (q14.run (q24.run q143) :); (@q0 (q2 (q4.run
        (q8.run q144))) (q5 (q8.run q144)) (q9 q144) (q12 q144) (q15 (q24.run q143)) (q25 q143) :) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q142 q146) :) :); (Transfer.discharge _ _ q27 _ _ q23 q148 :) :);
        (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ q12 (@Transfer.Prog.models_empty _) q13)) q149 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ q11 q151 :) :); (Transfer.discharge _ _ (ops s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ s q2 q3 q4))) q152 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q154 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q156 :)
      exact Transfer.doneClose _ _ q158); clear s a I S z act_sum u; intro s a u I S z); exact _root_.map_sum ..

theorem on_sum {U : Region s} (h : ∀ i ∈ S, On (z i) U) :
    (sum S z).On U := by
  intro k t i m
  (suffices q0 : ∀ {I : Type u_1} (S : Finset I) {s : Alphabet} {U : Set (Alphabet.Store s)} {a : s.Target} (z : I → Alphabet.Expr s a), (∀ i ∈ S, ∀ (k : s.Tag) (t : ℝ), ∀ i_1 ∉ U, DFunLike.coe
     (z i) { tag := k, time := t, store := i_1 } = 0) → ∀ i ∉ U, ∀ (k : s.Tag) (t : ℝ), DFunLike.coe (∑ i ∈ S, z i) { tag := k, time := t, store := i } = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := fixed Alphabet
      let q16 := targets s
      let q21 := exprs a
      let q27 := Arr I q21
      have q150 := fun (q111 : ShelfModel.Stage) => have q112 := (@Transfer.tr_std q111 (Type (u_1 + 1)) (Type u_1) :); have q149 := (fun (q113 : ShelfModel.Sample → Type u_1) (q114 : Rep q111 I q113) => have q147 := (fun
        (q115 : Reidx q111) (q116 : (i : ShelfModel.Sample) → Finset (q113 (q115.run i))) (q117 : Rep q115.stage S q116) => have q145 := (fun (q118 : ShelfModel.Sample → Alphabet) (q119 : Rep q115.stage s q118) => have q143 := (fun
        (q120 : Reidx q115.stage) (q121 : (i : ShelfModel.Sample) → (q118 (q120.run i)).Target) (q122 : Rep q120.stage a q121) => have q123 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i =>
        q113 (q115.run (q120.run i))) (@Transfer.Prog.models_empty q120.stage) (Rep.reidx (Rep.reidx q114 q115) q120) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ s _ (fun i => q118 (q120.run i))
        (@Transfer.Prog.models_empty q120.stage) (Rep.reidx q119 q120) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q16 _ a _ q121 q124 q122 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q21 _ (fun i => Alphabet.Expr (q118 (q120.run i)) (q121 i)) q123 q126 :);
        have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q127 :); have q142 := (fun (q129 : Reidx q120.stage) (q130 : (i : ShelfModel.Sample) → q113 (q115.run (q120.run (q129.run i))) → Alphabet.Expr (q118 (q120.run
        (q129.run i))) (q121 (q129.run i))) (q131 : Rep q129.stage z q130) => have q132 := (Rep.reidx (Rep.reidx (Rep.reidx q114 q115) q120) q129 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q113 (q115.run (q120.run (q129.run i)))) (@Transfer.Prog.models_empty q129.stage) q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ s _ (fun i => q118 (q120.run
        (q129.run i))) q133 (Rep.reidx (Rep.reidx q119 q120) q129) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q16 _ a _ (fun i => q121 (q129.run i)) q134 (Rep.reidx q122 q129) :);
        have q136 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ S _ (fun i => q116 (q120.run (q129.run i))) q135 (Rep.reidx (Rep.reidx q117 q120) q129) :); have q137 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q27 _ z _ q130 q136 q131 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ s _ (fun i => q118 (q120.run (q129.run i))) (@Transfer.Prog.models_empty q129.stage) (Rep.reidx
        (Rep.reidx q119 q120) q129) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q16 _ a _ (fun i => q121 (q129.run i)) q138 (Rep.reidx q122 q129) :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) _ _ q139 :); have q141 := (@Transfer.Prog.fits q129.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) × (ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2)) (fun ρ =>
        Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ∑ i ∈ ρ.1.2, ρ.2 i) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q27
        (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) × ρ.2.Target) (fun ρ => Finset ρ.1.1.2) (HFinset I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Alphabet) (fun ρ => ρ.2.Target) q16
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Alphabet) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) s) a) S) z) q21 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q113
        (q115.run (q120.run (q129.run i)))⟩, q118 (q120.run (q129.run i))⟩, q121 (q129.run i)⟩, q116 (q120.run (q129.run i))⟩, q130 i⟩) q137 q140 :); (Transfer.doneBase q129.stage _ q141 :) :);
        (Transfer.discharge _ _ q27 _ _ q128 q142 :) :); (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q9 _ s _ q118 (@Transfer.Prog.models_empty _) q119)) q143 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q115.stage (Type 2) Alphabet) q145 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q111 _ _ _ _ (@Transfer.Prog.models_push q111
        (PUnit.{1}) _ _ _ I _ q113 (@Transfer.Prog.models_empty q111) q114)) q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ q112 q149 :)
      have q193 := fun (q1 : ShelfModel.Stage) => have q191 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q189 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i)))
        (q6 : Rep q4.stage S q5) => have q187 := (fun (q7 : ShelfModel.Sample → Alphabet) (q8 : Rep q4.stage s q7) => have q185 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Set (Alphabet.Store (q7 (q10.run i))))
        (q12 : Rep q10.stage U q11) => have q183 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → (q7 (q10.run (q13.run i))).Target) (q15 : Rep q13.stage a q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q9 _ s _ (fun i => q7 (q10.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q8 q10) q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q16 _ a _ q14 q18 q15 :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q21 _ (fun i => Alphabet.Expr (q7 (q10.run
        (q13.run i))) (q14 i)) q17 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q182 := (fun (q24 : Reidx q13.stage) (q25 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q13.run
        (q24.run i)))) → Alphabet.Expr (q7 (q10.run (q13.run (q24.run i)))) (q14 (q24.run i))) (q26 : Rep q24.stage z q25) => have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) q24 :); have q86 := (fun (q29 : Obj.El I)
        (q30 : Reidx q24.stage) (q31 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q13.run (q24.run (q30.run i)))))) (q32 : Rep q30.stage q29 q31) => have q33 := (Rep.reidx (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _
        (@Rep.reidx _ _ _ S q5 q6 q10) q13) q24) q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q10.run (q13.run (q24.run (q30.run i))))))
        (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ I _ q28 q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ S _ (fun i => q5 (q10.run (q13.run (q24.run (q30.run i))))) q34 q33 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q29 _ q31 q35 q32 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q36 :); have q38 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q10) q13) q24) q30 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ s _ (fun i => q7 (q10.run (q13.run (q24.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q38 :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Tag) _ _ q39 :); have q83 := (fun (q41 : Tag s) (q42 : Reidx q30.stage) (q43 : (i : ShelfModel.Sample) → (q7 (q10.run (q13.run (q24.run (q30.run (q42.run i)))))).Tag)
        (q44 : Rep q42.stage q41 q43) => have q56 := (Rep.reidx (@Rep.reidx _ _ _ U _ (@Rep.reidx _ _ _ U _ (@Rep.reidx _ _ _ U q11 q12 q13) q24) q30) q42 :); have q81 := (fun (q45 : Obj.El (fixed ℝ)) (q46 : Reidx q42.stage)
        (q47 : ShelfModel.Sample → ℝ) (q48 : Rep q46.stage q45 q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ s _ (fun i => q7 (q10.run (q13.run (q24.run (q30.run (q42.run (q46.run i)))))))
        (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ q9 _ s _ (@Rep.reidx _ q9 _ s _ q38 q42) q46) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q49 :); have q60 := (Rep.reidx
        (@Rep.reidx _ q16 _ a _ (@Rep.reidx _ q16 _ a _ (@Rep.reidx _ q16 _ a q14 q15 q24) q30) q42) q46 :); have q79 := (fun (q51 : Store s) (q52 : Reidx q46.stage) (q53 : (i : ShelfModel.Sample) → Alphabet.Store (q7 (q10.run (q13.run
        (q24.run (q30.run (q42.run (q46.run (q52.run i))))))))) (q54 : Rep q52.stage q51 q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ s _ (fun i => q7 (q10.run (q13.run (q24.run (q30.run (q42.run (q46.run
        (q52.run i)))))))) (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ q9 _ s _ (@Rep.reidx _ q9 _ s _ (@Rep.reidx _ q9 _ s _ q38 q42) q46) q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Set (Alphabet.Store ρ.2))
        (regions s) _ U _ (fun i => q11 (q13.run (q24.run (q30.run (q42.run (q46.run (q52.run i))))))) q55 (Rep.reidx (Rep.reidx q56 q46) q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2)
        (stores s) _ q51 _ q53 q57 q54 :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q16 _ a _ (fun i => q14 (q24.run (q30.run (q42.run
        (q46.run (q52.run i)))))) q55 (Rep.reidx q60 q52) :); have q62 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q28 q30) q42) q46) q52 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q10.run (q13.run (q24.run (q30.run (q42.run (q46.run (q52.run i))))))))) (@Transfer.Prog.models_empty q52.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        Type 1) (GermKit.U.standard (Type 1)) _ q21 _ (fun i => Alphabet.Expr (q7 (q10.run (q13.run (q24.run (q30.run (q42.run (q46.run (q52.run i)))))))) (q14 (q24.run (q30.run (q42.run (q46.run (q52.run i))))))) q63
        (@Transfer.Prog.rep_readType _ _ _ _ _ q61) :); have q65 := (Rep.reidx (@Rep.reidx _ q27 _ z _ (@Rep.reidx _ q27 _ z _ (@Rep.reidx _ q27 _ z q25 q26 q30) q42) q46) q52 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q27 _ z _ (fun i => q25 (q30.run (q42.run (q46.run (q52.run i))))) q64 q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q29 _ (fun i => q31 (q42.run (q46.run (q52.run i)))) q66
        (@Rep.reidx _ I _ q29 _ (@Rep.reidx _ I _ q29 _ (@Rep.reidx _ I _ q29 q31 q32 q42) q46) q52) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q21 z q29) _ q67 :); have q69 := (@Transfer.Prog.models_push q52.stage
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q16 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Alphabet) q9 Transfer.Prog.empty s) a) (ieval z q29) (fun i => ⟨⟨PUnit.unit, q7 (q10.run (q13.run (q24.run (q30.run (q42.run (q46.run (q52.run i)))))))⟩, q14 (q24.run (q30.run (q42.run (q46.run (q52.run i)))))⟩) (fun i => q25
        (q30.run (q42.run (q46.run (q52.run i)))) (q31 (q42.run (q46.run (q52.run i))))) q61 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Tag) (tags s) _ q41 _ (fun i => q43 (q46.run (q52.run i))) q69
        (@Rep.reidx _ _ _ q41 _ (@Rep.reidx _ _ _ q41 q43 q44 q46) q52) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q45 _ (fun i => q47 (q52.run i)) q70 (Rep.reidx q48 q52) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.1.1.1.2) (stores s) _ q51 _ q53 q71 q54 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@row._proof_1 s a (ieval z q29) q41 q45 q51) _ q72 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags s) _ q41 _ (fun i => q43 (q46.run (q52.run i))) q55 (@Rep.reidx _ _ _ q41 _ (@Rep.reidx _ _ _ q41 q43 q44 q46) q52) :); have q75 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2.Target) q16 _ a _ (fun i => q14 (q24.run (q30.run (q42.run (q46.run (q52.run i)))))) q74 (Rep.reidx q60 q52) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@instZeroCoef._proof_1 s q41 a) _ q75 :);
        have q77 := (Transfer.tr_eq _ _ (row (ieval z q29) q41 q45 q51) _ _ _ q73 q76 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q59) q77 :) :); (Transfer.tr_all (stores s) _ (fun i => i ∉ U → row (ieval z q29) q41 q45 i = 0)
        (fun i i_1 => i_1 ∉ q11 (q13.run (q24.run (q30.run (q42.run (q46.run i))))) → DFunLike.coe (q25 (q30.run (q42.run (q46.run i))) (q31 (q42.run (q46.run i)))) { tag := q43 (q46.run i), time := q47 i, store := i_1 } = 0) q50 q79 :) :);
        (Transfer.tr_all _ _ (fun t => ∀ i ∉ U, row (ieval z q29) q41 t i = 0) (fun i t => ∀ i_1 ∉ q11 (q13.run (q24.run (q30.run (q42.run i)))), DFunLike.coe (q25 (q30.run (q42.run i)) (q31
        (q42.run i))) { tag := q43 i, time := t, store := i_1 } = 0) (@Transfer.tr_std q42.stage Type ℝ) q81 :) :); have q84 := (Transfer.tr_all (tags s) _ (fun k => ∀ (t : Obj.El (fixed ℝ)), ∀ i ∉ U, row (ieval z q29) k t i = 0)
        (fun i k => ∀ (t : ℝ), ∀ i_1 ∉ q11 (q13.run (q24.run (q30.run i))), DFunLike.coe (q25 (q30.run i) (q31 i)) { tag := k, time := t, store := i_1 } = 0) q40 q83 :); (Transfer.tr_arrow _ (On (ieval z q29) U) _ _ q37 q84 :) :);
        have q87 := (Transfer.tr_all _ _ (fun i => i ∈ S → On (ieval z i) U) (fun i i_1 => i_1 ∈ q5 (q10.run (q13.run (q24.run i))) → ∀ (k : (q7 (q10.run (q13.run (q24.run i)))).Tag) (t : ℝ), ∀ i_2 ∉ q11 (q13.run (q24.run i)), DFunLike.coe
        (q25 i i_1) { tag := k, time := t, store := i_2 } = 0) q28 q86 :); have q181 := (fun (q88 : Reidx q24.stage) (q89 : ∀ (i : ShelfModel.Sample), ∀ i_1 ∈ q5 (q10.run (q13.run (q24.run (q88.run i)))), ∀ (k : (q7 (q10.run (q13.run
        (q24.run (q88.run i))))).Tag) (t : ℝ), ∀ i_2 ∉ q11 (q13.run (q24.run (q88.run i))), DFunLike.coe (q25 (q88.run i) i_1) { tag := k, time := t, store := i_2 } = 0) => have q155 := (Rep.reidx (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _
        (@Rep.reidx _ _ _ S q5 q6 q10) q13) q24) q88 :); have q179 := (fun (q90 : Reidx q88.stage) (q91 : (i : ShelfModel.Sample) → Alphabet.Store (q7 (q10.run (q13.run (q24.run (q88.run (q90.run i))))))) (q92 : Rep q90.stage i q91) =>
        have q93 := (Rep.reidx (@Rep.reidx _ _ _ U _ (@Rep.reidx _ _ _ U _ (@Rep.reidx _ _ _ U q11 q12 q13) q24) q88) q90 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ s _ (fun i => q7 (q10.run (q13.run (q24.run
        (q88.run (q90.run i)))))) (@Transfer.Prog.models_empty q90.stage) (@Rep.reidx _ q9 _ s _ (@Rep.reidx _ q9 _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q13) q24) q88) q90) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Set
        (Alphabet.Store ρ.2)) (regions s) _ U _ (fun i => q11 (q13.run (q24.run (q88.run (q90.run i))))) q94 q93 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ i _ q91 q95 q92 :);
        have q97 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q96 :); have q177 := (fun (q98 : Reidx q90.stage) (q99 : ∀ (i : ShelfModel.Sample), q91 (q98.run i) ∉ q11 (q13.run (q24.run (q88.run (q90.run (q98.run i)))))) =>
        have q100 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ s _ (fun i => q7 (q10.run (q13.run (q24.run (q88.run (q90.run (q98.run i))))))) (@Transfer.Prog.models_empty q98.stage) (@Rep.reidx _ q9 _ s _ (@Rep.reidx _ q9 _ s _
        (@Rep.reidx _ q9 _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q13) q24) q88) q90) q98) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Tag) _ _ q100 :); have q109 := (Rep.reidx (@Rep.reidx _ q16 _ a _
        (@Rep.reidx _ q16 _ a _ (@Rep.reidx _ q16 _ a q14 q15 q24) q88) q90) q98 :); have q176 := (fun (q102 : Reidx q98.stage) (q103 : (i : ShelfModel.Sample) → (q7 (q10.run (q13.run (q24.run (q88.run (q90.run (q98.run
        (q102.run i)))))))).Tag) (q104 : Rep q102.stage k q103) => have q107 := (Rep.reidx (@Rep.reidx _ q9 _ s _ (@Rep.reidx _ q9 _ s _ (@Rep.reidx _ q9 _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q13) q24) q88) q90) q98) q102 :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ s _ (fun i => q7 (q10.run (q13.run (q24.run (q88.run (q90.run (q98.run (q102.run i)))))))) (@Transfer.Prog.models_empty q102.stage) q107 :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q16 _ a _ (fun i => q14 (q24.run (q88.run (q90.run (q98.run (q102.run i)))))) q108 (Rep.reidx q109 q102) :); have q151 := (Rep.reidx (@Rep.reidx _ _ _ I _
        (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q28 q88) q90) q98) q102 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q10.run (q13.run (q24.run (q88.run
        (q90.run (q98.run (q102.run i))))))))) (@Transfer.Prog.models_empty q102.stage) q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ s _ (fun i => q7 (q10.run (q13.run (q24.run (q88.run (q90.run (q98.run
        (q102.run i)))))))) q152 q107 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q16 _ a _ (fun i => q14 (q24.run (q88.run (q90.run (q98.run (q102.run i)))))) q153 (Rep.reidx q109 q102) :); have q156 := (Rep.reidx
        (Rep.reidx (Rep.reidx q155 q90) q98) q102 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ S _ (fun i => q5 (q10.run (q13.run (q24.run (q88.run (q90.run (q98.run (q102.run i)))))))) q154 q156 :);
        have q158 := (Rep.reidx (@Rep.reidx _ q27 _ z _ (@Rep.reidx _ q27 _ z _ (@Rep.reidx _ q27 _ z q25 q26 q88) q90) q98) q102 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q27 _ z _
        (fun i => q25 (q88.run (q90.run (q98.run (q102.run i))))) q157 q158 :); have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q150) _ q159 :); have q161 := (@Transfer.Prog.models_push q102.stage
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q16 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Alphabet) q9 Transfer.Prog.empty s) a) (sum S z) (fun i => ⟨⟨PUnit.unit, q7 (q10.run (q13.run (q24.run (q88.run (q90.run (q98.run (q102.run i)))))))⟩, q14 (q24.run (q88.run (q90.run (q98.run (q102.run i)))))⟩) (fun i => ∑ i_1 ∈ q5
        (q10.run (q13.run (q24.run (q88.run (q90.run (q98.run (q102.run i))))))), q25 (q88.run (q90.run (q98.run (q102.run i)))) i_1) q110 q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Tag)
        (tags s) _ k _ q103 q161 q104 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags s) _ k _ q103 q108 q104 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Target) q16 _ a _ (fun i => q14 (q24.run
        (q88.run (q90.run (q98.run (q102.run i)))))) q166 (Rep.reidx q109 q102) :); have q168 := (Transfer.Prog.rep_read _ _ _ _ _ (@instZeroCoef._proof_1 s k a) _ q167 :); have q174 := (fun (q105 : ShelfModel.Sample → ℝ)
        (q106 : Rep q102.stage t q105) => have q163 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ q105 q162 q106 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.1.1.1.2) (stores s) _ i _ (fun i =>
        q91 (q98.run (q102.run i))) q163 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q91 q92 q98) q102) :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (@row._proof_1 s a (sum S z) k t i) _ q164 :); have q169 := (Transfer.tr_eq _ _ (row
        (sum S z) k t i) _ _ _ q165 q168 :); have q172 := (fun (q170 : ShelfModel.Sample) => q0 _ _ (q89 (q90.run (q98.run (q102.run q170)))) _ (q99 (q102.run q170)) (q103 q170) (q105 q170) :); (Transfer.doneBase q102.stage _
        (Transfer.finish _ _ q169 q172) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102.stage Type ℝ) q174 :) :); (Transfer.discharge _ _ (tags s) _ _ q101 q176 :) :); (Transfer.dischargeProof _ _ _ m _
        (Transfer.tr_not _ _ q97) q177 :) :); (Transfer.discharge _ _ (stores s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q9 _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q9 _ s _
        (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q13) q24) q88))) q179 :) :); (Transfer.dischargeProof _ _ _ h _ q87 q181 :) :); (Transfer.discharge _ _ q27 _ _ q23 q182 :) :); (Transfer.discharge _ _ q16 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q9 _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q9 _ s q7 q8 q10))) q183 :) :); (Transfer.discharge _ _ (regions s) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q9 _ s _ q7 (@Transfer.Prog.models_empty _) q8)) q185 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage
        (Type 2) Alphabet) q187 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q189 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q191 :)
      exact Transfer.doneClose _ _ q193); clear s a I S z on_sum U h k t i m; intro I S s U a z h i m k t)
  rw [DFinsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun _ hi => h _ hi _ _ _ m
