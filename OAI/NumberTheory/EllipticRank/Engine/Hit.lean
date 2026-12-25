-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Solution
public import OAI.NumberTheory.EllipticRank.Engine.Live

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}
variable {i j : Owner s} {D E : Board s}
variable {x y : Expr a} {r : Sensor a} {d : ℝˢ}

set_option maxHeartbeats 4000000 in
def request (D : Board s) (g : Guard s) (r : Sensor a) (y x : Expr a) :
    Message s := Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner (delta% ρ.2))) × Finset (Alphabet.Claim
      (delta% (delta% ρ.1).2))) × (delta% (delta% (delta% ρ.1).1).2).Target) × (delta% (delta% (delta% (delta% ρ.1).1).1).2).Sensor (delta% ρ.2)) × Alphabet.Expr (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
      (delta% (delta% ρ.1).2)) × Alphabet.Expr (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Alphabet.Message
      (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)) (fun ρ =>
      { parents := (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2), guard := (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2), tie := some
          ⟨(delta% (delta% (delta% (delta% ρ.1).1).1).2), ((delta% (delta% (delta% ρ.1).1).2), (delta% (delta% ρ.1).2), (delta% ρ.2))⟩ }) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner
      (delta% ρ.2))) × Finset (Alphabet.Claim (delta% (delta% ρ.1).2))) × (delta% (delta% (delta% ρ.1).1).2).Target) × (delta% (delta% (delta% (delta% ρ.1).1).1).2).Sensor (delta% ρ.2)) × Alphabet.Expr
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Alphabet.Expr (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (exprs a)
      (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner (delta% ρ.2))) × Finset (Alphabet.Claim
      (delta% (delta% ρ.1).2))) × (delta% (delta% (delta% ρ.1).1).2).Target) × (delta% (delta% (delta% (delta% ρ.1).1).1).2).Sensor (delta% ρ.2)) (fun ρ => Alphabet.Expr (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
      (delta% (delta% ρ.1).2)) (exprs a) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner (delta% ρ.2))) × Finset (Alphabet.Claim (delta% (delta% ρ.1).2))) × (delta% (delta% (delta% ρ.1).1).2).Target)
      (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2).Sensor (delta% ρ.2)) (sensors a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner (delta% ρ.2))) × Finset (Alphabet.Claim
      (delta% (delta% ρ.1).2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2).Target) (targets s) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner (delta% ρ.2))) (fun ρ => Finset (Alphabet.Claim
      (delta% (delta% ρ.1).2))) (HFinset (claims s)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Owner (delta% ρ.2))) (HFinset (owners s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
      (fixed Alphabet) Transfer.Prog.empty s) D) g) a) r) y) x) (messages s) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _
                        (owners s) _ (fun i => Alphabet.Owner (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q57 := (fun (q8 : Reidx q1)
                        (q9 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q8.run i)))) (q10 : Rep q8.stage D q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i =>
                        Alphabet.Claim (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q8.stage)
                        (@Rep.reidx q1 _ _ s q2 q3 q8))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :); have q55 := (fun (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2
                        (q8.run (q13.run i))))) (q15 : Rep q13.stage g q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q8.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage)
                        (Rep.reidx (Rep.reidx q3 q8) q13) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q16 :); have q54 := (fun (q18 : Reidx q13.stage) (q19 : (i : ShelfModel.Sample) → (q2 (q8.run (q13.run
                        (q18.run i)))).Target) (q20 : Rep q18.stage a q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q8.run (q13.run (q18.run i))))
                        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q13) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ q19 q21 q20 :);
                        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q22 :); have q53 := (fun (q24 : Reidx q18.stage) (q25 : (i : ShelfModel.Sample) → (q2 (q8.run (q13.run (q18.run (q24.run i))))).Sensor (q19
                        (q24.run i))) (q26 : Rep q24.stage r q25) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q13) q18) q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
                        (fun i => q2 (q8.run (q13.run (q18.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q19 (q24.run i)) q28
                        (Rep.reidx q20 q24) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q29 :); have q52 := (fun (q31 : Reidx q24.stage) (q32 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q8.run
                        (q13.run (q18.run (q24.run (q31.run i)))))) (q19 (q24.run (q31.run i)))) (q33 : Rep q31.stage y q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q8.run
                        (q13.run (q18.run (q24.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ s _ q27 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q19
                        (q24.run (q31.run i))) q34 (Rep.reidx (Rep.reidx q20 q24) q31) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q35 :); have q40 := (Rep.reidx (@Rep.reidx _ _ _ D _
                        (@Rep.reidx _ _ _ D _ (@Rep.reidx _ _ _ D q9 q10 q13) q18) q24) q31 :); have q51 := (fun (q37 : Reidx q31.stage) (q38 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q8.run (q13.run (q18.run (q24.run (q31.run
                        (q37.run i))))))) (q19 (q24.run (q31.run (q37.run i))))) (q39 : Rep q37.stage x q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q8.run (q13.run (q18.run
                        (q24.run (q31.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ q27 q31) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Finset
                        (Alphabet.Owner ρ.2)) (HFinset (owners s)) _ D _ (fun i => q9 (q13.run (q18.run (q24.run (q31.run (q37.run i)))))) q41 (Rep.reidx q40 q37) :); have q43 := (Rep.reidx (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _
                        (@Rep.reidx _ _ _ g q14 q15 q18) q24) q31) q37 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) (HFinset (claims s)) _ g _ (fun i => q14 (q18.run (q24.run (q31.run
                        (q37.run i))))) q42 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Target) (targets s) _ a _ (fun i => q19 (q24.run (q31.run (q37.run i)))) q44 (@Rep.reidx _ _ _ a _ (Rep.reidx
                        (Rep.reidx q20 q24) q31) q37) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.Sensor ρ.2) (sensors a) _ r _ (fun i => q25 (q31.run (q37.run i))) q45 (@Rep.reidx _ _ _ r _
                        (@Rep.reidx _ _ _ r q25 q26 q31) q37) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) (exprs a) _ y _ (fun i => q32 (q37.run i)) q46 (@Rep.reidx _ _ _ y q32 q33 q37) :);
                        have q48 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.2) (exprs a) _ x _ q38 q47 q39 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Message ρ.2) _ _ q41 :);
                        have q50 := (@Transfer.Prog.fits q37.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset
                        (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) × ρ.1.1.1.2.Sensor ρ.2) × Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) × Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.2) (fun ρ => Alphabet.Message ρ.1.1.1.1.1.1.2) (fun ρ =>
                        { parents := ρ.1.1.1.1.1.2, guard := ρ.1.1.1.1.2, tie := some ⟨ρ.1.1.1.2, (ρ.1.1.2, ρ.1.2, ρ.2)⟩ }) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset
                        (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) × ρ.1.1.1.2.Sensor ρ.2) × Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.2) (exprs a) (Transfer.Prog.push
                        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) × ρ.1.1.1.2.Sensor ρ.2) (fun ρ => Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) (exprs a)
                        (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) (fun ρ => ρ.1.1.1.2.Sensor ρ.2) (sensors a) (Transfer.Prog.push
                        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => ρ.1.1.2.Target) (targets s) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset
                        (Alphabet.Owner ρ.2)) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) (HFinset (claims s)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Owner ρ.2)) (HFinset (owners s))
                        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) D) g) a) r) y) x) (messages s) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q13.run (q18.run (q24.run (q31.run
                        (q37.run i))))))⟩, q9 (q13.run (q18.run (q24.run (q31.run (q37.run i)))))⟩, q14 (q18.run (q24.run (q31.run (q37.run i))))⟩, q19 (q24.run (q31.run (q37.run i)))⟩, q25 (q31.run (q37.run i))⟩, q32
                        (q37.run i)⟩, q38 i⟩) q48 q49 :); (Transfer.doneBase q37.stage _ q50 :) :); (Transfer.discharge _ _ (exprs a) _ _ q36 q51 :) :); (Transfer.discharge _ _ (exprs a) _ _ q30 q52 :) :); (Transfer.discharge _ _
                        (sensors a) _ _ q23 q53 :) :); (Transfer.discharge _ _ (targets s) _ _ q17 q54 :) :); (Transfer.discharge _ _ (HFinset (claims s)) _ _ q12 q55 :) :); (Transfer.discharge _ _ (HFinset (owners s)) _ _ q7 q57 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q59 :)
                      exact Transfer.doneClose _ _ q61))

theorem request_board (D : Board s) (g : Guard s) (r : Sensor a) (y x) :
    (request D g r y x).parents = D := by (suffices q0 : ∀ {x8 : Alphabet}, ∀ (x9 : Finset (Alphabet.Owner x8)), ∀ (x10 : Finset
                                             (Alphabet.Claim x8)), ∀ {x11 : x8.Target}, ∀ (x12 : x8.Sensor x11), ∀ (x13 : Alphabet.Expr x8 x11), ∀ (x14 : Alphabet.Expr x8 x11), @Eq (Finset (Alphabet.Owner x8)) (@Alphabet.Message.parents x8
                                             ({ parents := x9, guard := x10, tie := some ⟨x11, (x12, x13, x14)⟩ })) x9 from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q4 := fixed Alphabet
                                              let q12 := HFinset (owners s)
                                              let q18 := HFinset (claims s)
                                              let q24 := targets s
                                              let q38 := exprs a
                                              have q103 := fun (q45 : ShelfModel.Stage) => have q101 := (fun (q46 : ShelfModel.Sample → Alphabet) (q47 : Rep q45 s q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Alphabet) q4 _ s _ q46 (@Transfer.Prog.models_empty q45) q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _
                                                (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (owners s) _ (fun i => Alphabet.Owner (q46 i)) (@Transfer.Prog.models_empty q45) q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                Finset ρ.2) _ _ q50 :); have q100 := (fun (q52 : Reidx q45) (q53 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q46 (q52.run i)))) (q54 : Rep q52.stage D q53) =>
                                                have q55 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q46 (q52.run i))) (@Transfer.Prog.models_empty q52.stage)
                                                (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx q45 q4 _ s q46 q47 q52))) :);
                                                have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q55 :); have q99 := (fun (q57 : Reidx q52.stage) (q58 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q46 (q52.run
                                                (q57.run i))))) (q59 : Rep q57.stage g q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q46 (q52.run (q57.run i)))
                                                (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q47 q52) q57) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q60 :); have q98 := (fun
                                                (q62 : Reidx q57.stage) (q63 : (i : ShelfModel.Sample) → (q46 (q52.run (q57.run (q62.run i)))).Target) (q64 : Rep q62.stage a q63) => have q65 := (Rep.reidx (Rep.reidx
                                                (Rep.reidx q47 q52) q57) q62 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q46 (q52.run (q57.run (q62.run i))))
                                                (@Transfer.Prog.models_empty q62.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q24 _ a _ q63 q66 q64 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                ρ.1.2.Sensor ρ.2) _ _ q67 :); have q97 := (fun (q69 : Reidx q62.stage) (q70 : (i : ShelfModel.Sample) → (q46 (q52.run (q57.run (q62.run (q69.run i))))).Sensor (q63 (q69.run i)))
                                                (q71 : Rep q69.stage r q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q46 (q52.run (q57.run (q62.run (q69.run i)))))
                                                (@Transfer.Prog.models_empty q69.stage) (Rep.reidx q65 q69) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q24 _ a _ (fun i => q63 (q69.run i)) q72 (Rep.reidx q64 q69) :);
                                                have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q73 :); have q96 := (fun (q75 : Reidx q69.stage) (q76 : (i : ShelfModel.Sample) → Alphabet.Expr (q46 (q52.run
                                                (q57.run (q62.run (q69.run (q75.run i)))))) (q63 (q69.run (q75.run i)))) (q77 : Rep q75.stage y q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q46
                                                (q52.run (q57.run (q62.run (q69.run (q75.run i)))))) (@Transfer.Prog.models_empty q75.stage) (@Rep.reidx _ q4 _ s _ (Rep.reidx q65 q69) q75) :); have q79 := (Transfer.Prog.models_push _
                                                (fun ρ => ρ.2.Target) q24 _ a _ (fun i => q63 (q69.run (q75.run i))) q78 (Rep.reidx (Rep.reidx q64 q69) q75) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                Alphabet.Expr ρ.1.2 ρ.2) _ _ q79 :); have q84 := (Rep.reidx (@Rep.reidx _ q12 _ D _ (@Rep.reidx _ q12 _ D _ (@Rep.reidx _ q12 _ D q53 q54 q57) q62) q69) q75 :); have q95 := (fun
                                                (q81 : Reidx q75.stage) (q82 : (i : ShelfModel.Sample) → Alphabet.Expr (q46 (q52.run (q57.run (q62.run (q69.run (q75.run (q81.run i))))))) (q63 (q69.run (q75.run (q81.run i)))))
                                                (q83 : Rep q81.stage x q82) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q46 (q52.run (q57.run (q62.run (q69.run (q75.run (q81.run i)))))))
                                                (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ q4 _ s _ (@Rep.reidx _ q4 _ s _ (Rep.reidx q65 q69) q75) q81) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Finset
                                                (Alphabet.Owner ρ.2)) q12 _ D _ (fun i => q53 (q57.run (q62.run (q69.run (q75.run (q81.run i)))))) q85 (Rep.reidx q84 q81) :); have q87 := (Rep.reidx (@Rep.reidx _ q18 _ g _
                                                (@Rep.reidx _ q18 _ g _ (@Rep.reidx _ q18 _ g q58 q59 q62) q69) q75) q81 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q18 _ g _ (fun i => q58 (q62.run
                                                (q69.run (q75.run (q81.run i))))) q86 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Target) q24 _ a _ (fun i => q63 (q69.run (q75.run (q81.run i)))) q88
                                                (@Rep.reidx _ q24 _ a _ (Rep.reidx (Rep.reidx q64 q69) q75) q81) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.Sensor ρ.2) (sensors a) _ r _ (fun i => q70 (q75.run
                                                (q81.run i))) q89 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q70 q71 q75) q81) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) q38 _ y _ (fun i => q76
                                                (q81.run i)) q90 (@Rep.reidx _ q38 _ y q76 q77 q81) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.2) q38 _ x _ q82 q91 q83 :);
                                                have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Message ρ.2) _ _ q85 :); have q94 := (@Transfer.Prog.fits q81.stage
                                                ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset
                                                (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) × ρ.1.1.1.2.Sensor ρ.2) × Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) × Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.2) (fun ρ => Alphabet.Message ρ.1.1.1.1.1.1.2)
                                                (fun ρ => { parents := ρ.1.1.1.1.1.2, guard := ρ.1.1.1.1.2, tie := some ⟨ρ.1.1.1.2, (ρ.1.1.2, ρ.1.2, ρ.2)⟩ }) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset
                                                (Alphabet.Owner ρ.2)) × Finset (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) × ρ.1.1.1.2.Sensor ρ.2) × Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.2) q38
                                                (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) × ρ.1.1.1.2.Sensor ρ.2) (fun ρ =>
                                                Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) q38 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) (fun ρ =>
                                                ρ.1.1.1.2.Sensor ρ.2) (sensors a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => ρ.1.1.2.Target) q24
                                                (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                Finset (Alphabet.Owner ρ.2)) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) D) g) a) r) y) x) (messages s) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q46 (q52.run (q57.run
                                                (q62.run (q69.run (q75.run (q81.run i))))))⟩, q53 (q57.run (q62.run (q69.run (q75.run (q81.run i)))))⟩, q58 (q62.run (q69.run (q75.run (q81.run i))))⟩, q63 (q69.run (q75.run
                                                (q81.run i)))⟩, q70 (q75.run (q81.run i))⟩, q76 (q81.run i)⟩, q82 i⟩) q92 q93 :); (Transfer.doneBase q81.stage _ q94 :) :); (Transfer.discharge _ _ q38 _ _ q80 q95 :) :);
                                                (Transfer.discharge _ _ q38 _ _ q74 q96 :) :); (Transfer.discharge _ _ (sensors a) _ _ q68 q97 :) :); (Transfer.discharge _ _ q24 _ _ q61 q98 :) :);
                                                (Transfer.discharge _ _ q18 _ _ q56 q99 :) :); (Transfer.discharge _ _ q12 _ _ q51 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 (Type 2) Alphabet) q101 :)
                                              have q131 := fun (q1 : ShelfModel.Stage) => have q129 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q2
                                                (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                                (GermKit.U.standard (Type 1)) _ (owners s) _ (fun i => Alphabet.Owner (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :);
                                                have q128 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q9.run i)))) (q11 : Rep q9.stage D q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 q4 _ s q2 q3 q9))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                Finset ρ.2) _ _ q13 :); have q127 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q9.run (q15.run i))))) (q17 : Rep q15.stage g q16) =>
                                                have q19 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :);
                                                have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q19 :); have q126 := (fun (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → (q2 (q9.run (q15.run
                                                (q21.run i)))).Target) (q23 : Rep q21.stage a q22) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q9.run (q15.run (q21.run i))))
                                                (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q24 _ a _ q22 q25 q23 :);
                                                have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q26 :); have q125 := (fun (q28 : Reidx q21.stage) (q29 : (i : ShelfModel.Sample) → (q2 (q9.run (q15.run (q21.run
                                                (q28.run i))))).Sensor (q22 (q28.run i))) (q30 : Rep q28.stage r q29) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q21) q28 :);
                                                have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q9.run (q15.run (q21.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q31 :);
                                                have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q24 _ a _ (fun i => q22 (q28.run i)) q32 (Rep.reidx q23 q28) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                Alphabet.Expr ρ.1.2 ρ.2) _ _ q33 :); have q124 := (fun (q35 : Reidx q28.stage) (q36 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q9.run (q15.run (q21.run (q28.run (q35.run i)))))) (q22
                                                (q28.run (q35.run i)))) (q37 : Rep q35.stage y q36) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q9.run (q15.run (q21.run (q28.run (q35.run i))))))
                                                (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q4 _ s _ q31 q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q24 _ a _ (fun i => q22 (q28.run (q35.run i))) q39
                                                (Rep.reidx (Rep.reidx q23 q28) q35) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q40 :); have q104 := (Rep.reidx (@Rep.reidx _ q12 _ D _
                                                (@Rep.reidx _ q12 _ D _ (@Rep.reidx _ q12 _ D q10 q11 q15) q21) q28) q35 :); have q123 := (fun (q42 : Reidx q35.stage) (q43 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q9.run (q15.run
                                                (q21.run (q28.run (q35.run (q42.run i))))))) (q22 (q28.run (q35.run (q42.run i))))) (q44 : Rep q42.stage x q43) => have q105 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _
                                                (fun i => q2 (q9.run (q15.run (q21.run (q28.run (q35.run (q42.run i))))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q4 _ s _ (@Rep.reidx _ q4 _ s _ q31 q35) q42) :);
                                                have q106 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.2)) q12 _ D _ (fun i => q10 (q15.run (q21.run (q28.run (q35.run (q42.run i)))))) q105 (Rep.reidx q104 q42) :);
                                                have q107 := (Rep.reidx (@Rep.reidx _ q18 _ g _ (@Rep.reidx _ q18 _ g _ (@Rep.reidx _ q18 _ g q16 q17 q21) q28) q35) q42 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Finset
                                                (Alphabet.Claim ρ.1.2)) q18 _ g _ (fun i => q16 (q21.run (q28.run (q35.run (q42.run i))))) q106 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Target) q24 _ a _ (fun i =>
                                                q22 (q28.run (q35.run (q42.run i)))) q108 (@Rep.reidx _ q24 _ a _ (Rep.reidx (Rep.reidx q23 q28) q35) q42) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.Sensor ρ.2)
                                                (sensors a) _ r _ (fun i => q29 (q35.run (q42.run i))) q109 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q29 q30 q35) q42) :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) q38 _ y _ (fun i => q36 (q42.run i)) q110 (@Rep.reidx _ q38 _ y q36 q37 q42) :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.2) q38 _ x _ q43 q111 q44 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q103) _ q112 :);
                                                have q114 := (@Transfer.Prog.models_push q42.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                Alphabet) q4 Transfer.Prog.empty s) (request D g r y x) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q21.run (q28.run (q35.run (q42.run i))))))⟩) (fun i =>
                                                { parents := q10 (q15.run (q21.run (q28.run (q35.run (q42.run i))))), guard := q16 (q21.run (q28.run (q35.run (q42.run i)))), tie := some ⟨q22 (q28.run (q35.run (q42.run i))), (q29 (q35.run
                                                (q42.run i)), q36 (q42.run i), q43 i)⟩ }) q105 q113 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@Message.parents._proof_1 s (request D g r y x)) _ q114 :);
                                                have q116 := (Transfer.tr_eq _ _ (Message.parents (request D g r y x)) _ _ _ q115 (Rep.reidx q104 q42) :);
                                                have q121 : (∀ (q117 : ShelfModel.Sample), Eq (α := Finset (Alphabet.Owner (q2 (q9.run (q15.run (q21.run (q28.run (q35.run (q42.run q117)))))))))
                                                  (Alphabet.Message.parents { parents := q10 (q15.run (q21.run (q28.run (q35.run (q42.run q117))))), guard := q16 (q21.run (q28.run (q35.run (q42.run q117)))), tie := some (Sigma.mk (β := fun
                                                  (a : (q2 (q9.run (q15.run (q21.run (q28.run (q35.run (q42.run q117))))))).Target) => (q2 (q9.run (q15.run (q21.run (q28.run (q35.run (q42.run q117))))))).Sensor a × Alphabet.Expr (q2 (q9.run
                                                  (q15.run (q21.run (q28.run (q35.run (q42.run q117))))))) a × Alphabet.Expr (q2 (q9.run (q15.run (q21.run (q28.run (q35.run (q42.run q117))))))) a) (q22 (q28.run (q35.run (q42.run q117))))
                                                  (q29 (q35.run (q42.run q117)), q36 (q42.run q117), q43 q117)) }) (q10 (q15.run (q21.run (q28.run (q35.run (q42.run q117))))))) := (fun (q117 : ShelfModel.Sample) => let q118 := (q28.run
                                                (q35.run (q42.run q117)) :); let q119 := (q15.run (q21.run q118) :); (@q0 (q2 (q9.run q119)) (q10 q119) (q16 (q21.run q118)) (q22 q118) (q29 (q35.run (q42.run q117))) (q36 (q42.run q117))
                                                (q43 q117) :) :); (Transfer.doneBase q42.stage _ (Transfer.finish _ _ q116 q121) :) :); (Transfer.discharge _ _ q38 _ _ q41 q123 :) :); (Transfer.discharge _ _ q38 _ _ q34 q124 :) :);
                                                (Transfer.discharge _ _ (sensors a) _ _ q27 q125 :) :); (Transfer.discharge _ _ q24 _ _ q20 q126 :) :); (Transfer.discharge _ _ q18 _ _ q14 q127 :) :);
                                                (Transfer.discharge _ _ q12 _ _ q8 q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q129 :)
                                              exact Transfer.doneClose _ _ q131); clear s a request_board D g r y x; intro s D g a r y x); rfl

theorem request_job (D : Board s) (g : Guard s) (r : Sensor a) (y x) (f) :
    (request D g r y x).job f = plug f ▷ g ⊔ {see r 0 (plug f ⋆ₑ y-x)} := by
  (suffices q0 : ∀ {x9 : Alphabet}, ∀ (x10 : Finset (Alphabet.Owner x9)), ∀ (x11 : Finset
     (Alphabet.Claim x9)), ∀ {x12 : x9.Target}, ∀ (x13 : x9.Sensor x12), ∀ (x14 : Alphabet.Expr x9 x12), ∀ (x15 : Alphabet.Expr x9 x12), ∀ (x16 : Alphabet.Socket x9), @Eq (Finset (Alphabet.Claim x9))
     (Alphabet.Message.job { parents := x10, guard := x11, tie := some ⟨x12, (x13, x14, x15)⟩ } x16) (@Union.union (Finset (Alphabet.Claim x9)) (@Finset.instUnion (Alphabet.Claim x9) (fun a b => Classical.propDecidable (a = b)))
     (Alphabet.Op.load (Alphabet.post x16 0) x11) ({{ target := x12, sensor := x13, offset := 0, expr := DFunLike.coe (Alphabet.post x16 0 x12) x14 - x15 }})) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q12 := HFinset (owners s)
      let q13 := claims s
      let q19 := HFinset q13
      let q25 := targets s
      let q39 := exprs a
      have q110 := fun (q52 : ShelfModel.Stage) => have q108 := (fun (q53 : ShelfModel.Sample → Alphabet) (q54 : Rep q52 s q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q53
        (@Transfer.Prog.models_empty q52) q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (owners s) _
        (fun i => Alphabet.Owner (q53 i)) (@Transfer.Prog.models_empty q52) q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q57 :); have q107 := (fun (q59 : Reidx q52) (q60 : (i : ShelfModel.Sample) → Finset
        (Alphabet.Owner (q53 (q59.run i)))) (q61 : Rep q59.stage D q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q13 _ (fun i => Alphabet.Claim (q53 (q59.run i)))
        (@Transfer.Prog.models_empty q59.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx q52 q4 _ s q53 q54 q59))) :);
        have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q62 :); have q106 := (fun (q64 : Reidx q59.stage) (q65 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q53 (q59.run (q64.run i)))))
        (q66 : Rep q64.stage g q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q53 (q59.run (q64.run i))) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx q54 q59) q64) :);
        have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q67 :); have q105 := (fun (q69 : Reidx q64.stage) (q70 : (i : ShelfModel.Sample) → (q53 (q59.run (q64.run (q69.run i)))).Target) (q71 : Rep q69.stage a q70) =>
        have q72 := (Rep.reidx (Rep.reidx (Rep.reidx q54 q59) q64) q69 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q53 (q59.run (q64.run (q69.run i)))) (@Transfer.Prog.models_empty q69.stage) q72 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q25 _ a _ q70 q73 q71 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q74 :); have q104 := (fun (q76 : Reidx q69.stage)
        (q77 : (i : ShelfModel.Sample) → (q53 (q59.run (q64.run (q69.run (q76.run i))))).Sensor (q70 (q76.run i))) (q78 : Rep q76.stage r q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q53 (q59.run
        (q64.run (q69.run (q76.run i))))) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx q72 q76) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q25 _ a _ (fun i => q70 (q76.run i)) q79 (Rep.reidx q71 q76) :);
        have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q80 :); have q103 := (fun (q82 : Reidx q76.stage) (q83 : (i : ShelfModel.Sample) → Alphabet.Expr (q53 (q59.run (q64.run (q69.run (q76.run
        (q82.run i)))))) (q70 (q76.run (q82.run i)))) (q84 : Rep q82.stage y q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q53 (q59.run (q64.run (q69.run (q76.run (q82.run i))))))
        (@Transfer.Prog.models_empty q82.stage) (@Rep.reidx _ q4 _ s _ (Rep.reidx q72 q76) q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q25 _ a _ (fun i => q70 (q76.run (q82.run i))) q85 (Rep.reidx
        (Rep.reidx q71 q76) q82) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q86 :); have q91 := (Rep.reidx (@Rep.reidx _ q12 _ D _ (@Rep.reidx _ q12 _ D _
        (@Rep.reidx _ q12 _ D q60 q61 q64) q69) q76) q82 :); have q102 := (fun (q88 : Reidx q82.stage) (q89 : (i : ShelfModel.Sample) → Alphabet.Expr (q53 (q59.run (q64.run (q69.run (q76.run (q82.run (q88.run i))))))) (q70 (q76.run (q82.run
        (q88.run i))))) (q90 : Rep q88.stage x q89) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q53 (q59.run (q64.run (q69.run (q76.run (q82.run (q88.run i)))))))
        (@Transfer.Prog.models_empty q88.stage) (@Rep.reidx _ q4 _ s _ (@Rep.reidx _ q4 _ s _ (Rep.reidx q72 q76) q82) q88) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.2)) q12 _ D _ (fun i => q60 (q64.run
        (q69.run (q76.run (q82.run (q88.run i)))))) q92 (Rep.reidx q91 q88) :); have q94 := (Rep.reidx (@Rep.reidx _ q19 _ g _ (@Rep.reidx _ q19 _ g _ (@Rep.reidx _ q19 _ g q65 q66 q69) q76) q82) q88 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 _ g _ (fun i => q65 (q69.run (q76.run (q82.run (q88.run i))))) q93 q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2.Target) q25 _ a _ (fun i => q70 (q76.run (q82.run (q88.run i)))) q95 (@Rep.reidx _ q25 _ a _ (Rep.reidx (Rep.reidx q71 q76) q82) q88) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.Sensor ρ.2)
        (sensors a) _ r _ (fun i => q77 (q82.run (q88.run i))) q96 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q77 q78 q82) q88) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) q39 _ y _ (fun i => q83
        (q88.run i)) q97 (@Rep.reidx _ q39 _ y q83 q84 q88) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.2) q39 _ x _ q89 q98 q90 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Message ρ.2) _ _ q92 :); have q101 := (@Transfer.Prog.fits q88.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset
        (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) × ρ.1.1.1.2.Sensor ρ.2) × Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) × Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.2) (fun ρ => Alphabet.Message ρ.1.1.1.1.1.1.2) (fun ρ =>
        { parents := ρ.1.1.1.1.1.2, guard := ρ.1.1.1.1.2, tie := some ⟨ρ.1.1.1.2, (ρ.1.1.2, ρ.1.2, ρ.2)⟩ }) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset
        (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) × ρ.1.1.1.2.Sensor ρ.2) × Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.2) q39 (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset
        (Alphabet.Owner ρ.2)) × Finset (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) × ρ.1.1.1.2.Sensor ρ.2) (fun ρ => Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) q39 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset
        (Alphabet.Owner ρ.2)) × Finset (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) (fun ρ => ρ.1.1.1.2.Sensor ρ.2) (sensors a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset
        (Alphabet.Claim ρ.1.2)) (fun ρ => ρ.1.1.2.Target) q25 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet)
        (fun ρ => Finset (Alphabet.Owner ρ.2)) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) D) g) a) r) y) x) (messages s) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q53 (q59.run (q64.run (q69.run (q76.run (q82.run
        (q88.run i))))))⟩, q60 (q64.run (q69.run (q76.run (q82.run (q88.run i)))))⟩, q65 (q69.run (q76.run (q82.run (q88.run i))))⟩, q70 (q76.run (q82.run (q88.run i)))⟩, q77 (q82.run (q88.run i))⟩, q83 (q88.run i)⟩, q89 i⟩) q99 q100 :);
        (Transfer.doneBase q88.stage _ q101 :) :); (Transfer.discharge _ _ q39 _ _ q87 q102 :) :); (Transfer.discharge _ _ q39 _ _ q81 q103 :) :); (Transfer.discharge _ _ (sensors a) _ _ q75 q104 :) :);
        (Transfer.discharge _ _ q25 _ _ q68 q105 :) :); (Transfer.discharge _ _ q19 _ _ q63 q106 :) :); (Transfer.discharge _ _ q12 _ _ q58 q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 2) Alphabet) q108 :)
      let q123 := plug f
      let q124 := Op.act q123 y - x
      let q125 := see r 0 q124
      let q126 : (Guard s) := {q125}
      have q127 := @HFinset.instUnionEl._proof_1 q13 (Op.load q123 g) q126
      have q166 := fun (q1 : ShelfModel.Stage) => have q164 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (owners s) _ (fun i => Alphabet.Owner (q2 i))
        (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q163 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q9.run i))))
        (q11 : Rep q9.stage D q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q13 _ (fun i => Alphabet.Claim (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 q4 _ s q2 q3 q9))) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q14 :); have q162 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q9.run (q16.run i))))) (q18 : Rep q16.stage g q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q9) q16) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q20 :); have q161 := (fun
        (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → (q2 (q9.run (q16.run (q22.run i)))).Target) (q24 : Rep q22.stage a q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q9.run (q16.run
        (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q25 _ a _ q23 q26 q24 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q27 :); have q160 := (fun (q29 : Reidx q22.stage) (q30 : (i : ShelfModel.Sample) → (q2 (q9.run (q16.run (q22.run (q29.run i))))).Sensor (q23 (q29.run i)))
        (q31 : Rep q29.stage r q30) => have q32 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q22) q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q9.run (q16.run (q22.run
        (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q25 _ a _ (fun i => q23 (q29.run i)) q33 (Rep.reidx q24 q29) :);
        have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q34 :); have q159 := (fun (q36 : Reidx q29.stage) (q37 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q9.run (q16.run (q22.run (q29.run
        (q36.run i)))))) (q23 (q29.run (q36.run i)))) (q38 : Rep q36.stage y q37) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q9.run (q16.run (q22.run (q29.run (q36.run i))))))
        (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ s _ q32 q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q25 _ a _ (fun i => q23 (q29.run (q36.run i))) q40 (Rep.reidx (Rep.reidx q24 q29) q36) :);
        have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q41 :); have q111 := (Rep.reidx (@Rep.reidx _ q12 _ D _ (@Rep.reidx _ q12 _ D _ (@Rep.reidx _ q12 _ D q10 q11 q16) q22) q29) q36 :); have q158 := (fun
        (q43 : Reidx q36.stage) (q44 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q9.run (q16.run (q22.run (q29.run (q36.run (q43.run i))))))) (q23 (q29.run (q36.run (q43.run i))))) (q45 : Rep q43.stage x q44) =>
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q9.run (q16.run (q22.run (q29.run (q36.run (q43.run i))))))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ q4 _ s _
        (@Rep.reidx _ q4 _ s _ q32 q36) q43) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q46 :); have q113 := (Rep.reidx (@Rep.reidx _ q19 _ g _ (@Rep.reidx _ q19 _ g _
        (@Rep.reidx _ q19 _ g q17 q18 q22) q29) q36) q43 :); have q157 := (fun (q48 : Reidx q43.stage) (q49 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q9.run (q16.run (q22.run (q29.run (q36.run (q43.run (q48.run i)))))))))
        (q50 : Rep q48.stage f q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q9.run (q16.run (q22.run (q29.run (q36.run (q43.run (q48.run i)))))))) (@Transfer.Prog.models_empty q48.stage)
        (@Rep.reidx _ q4 _ s _ (@Rep.reidx _ q4 _ s _ (@Rep.reidx _ q4 _ s _ q32 q36) q43) q48) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.2)) q12 _ D _ (fun i => q10 (q16.run (q22.run (q29.run (q36.run
        (q43.run (q48.run i))))))) q51 (Rep.reidx (Rep.reidx q111 q43) q48) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 _ g _ (fun i => q17 (q22.run (q29.run (q36.run (q43.run
        (q48.run i)))))) q112 (Rep.reidx q113 q48) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Target) q25 _ a _ (fun i => q23 (q29.run (q36.run (q43.run (q48.run i))))) q114 (@Rep.reidx _ q25 _ a _
        (@Rep.reidx _ q25 _ a _ (Rep.reidx (Rep.reidx q24 q29) q36) q43) q48) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.Sensor ρ.2) (sensors a) _ r _ (fun i => q30 (q36.run (q43.run (q48.run i)))) q115
        (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q30 q31 q36) q43) q48) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) q39 _ y _ (fun i => q37 (q43.run (q48.run i))) q116
        (@Rep.reidx _ q39 _ y _ (@Rep.reidx _ q39 _ y q37 q38 q43) q48) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.2) q39 _ x _ (fun i => q44 (q48.run i)) q117
        (@Rep.reidx _ q39 _ x q44 q45 q48) :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q110) _ q118 :); have q120 := (@Transfer.Prog.models_push q48.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
        Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) (request D g r y x) (fun i => ⟨PUnit.unit, q2 (q9.run (q16.run (q22.run (q29.run (q36.run (q43.run (q48.run i)))))))⟩)
        (fun i => { parents := q10 (q16.run (q22.run (q29.run (q36.run (q43.run (q48.run i)))))), guard := q17 (q22.run (q29.run (q36.run (q43.run (q48.run i))))), tie := some ⟨q23 (q29.run (q36.run (q43.run (q48.run i)))), (q30 (q36.run
        (q43.run (q48.run i))), q37 (q43.run (q48.run i)), q44 (q48.run i))⟩ }) q51 q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.1.2) (sockets s) _ f _ q49 q120 q50 :);
        have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@Message.job._proof_1 s (request D g r y x) f) _ q121 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ q49 q51 q50 :);
        have q129 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q128 (@Transfer.tr_std q48.stage ℝ 0) :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@post._proof_1 s f 0) _ q129 :);
        have q131 := (@Transfer.Prog.models_push q48.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (ops s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) q123 (fun i => ⟨PUnit.unit, q2 (q9.run
        (q16.run (q22.run (q29.run (q36.run (q43.run (q48.run i)))))))⟩) (fun i => Alphabet.post (q49 i) 0) q51 q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 _ g _ (fun i => q17 (q22.run
        (q29.run (q36.run (q43.run (q48.run i)))))) q131 (Rep.reidx q113 q48) :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.load._proof_1 s q123 g) _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
        (GermKit.U.standard (Type 1)) _ q13 _ (fun i => Alphabet.Claim (q2 (q9.run (q16.run (q22.run (q29.run (q36.run (q43.run (q48.run i))))))))) (@Transfer.Prog.models_empty q48.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q51) :);
        have q135 := (@Transfer.Prog.models_push q48.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q13) (Op.load q123 g)
        (fun i => ⟨PUnit.unit, Alphabet.Claim (q2 (q9.run (q16.run (q22.run (q29.run (q36.run (q43.run (q48.run i))))))))⟩) (fun i => Alphabet.Op.load (Alphabet.post (q49 i) 0) (q17 (q22.run (q29.run (q36.run (q43.run
        (q48.run i))))))) q134 q133 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q25 _ a _ (fun i => q23 (q29.run (q36.run (q43.run (q48.run i))))) q51 (@Rep.reidx _ q25 _ a _ (@Rep.reidx _ q25 _ a _ (Rep.reidx
        (Rep.reidx q24 q29) q36) q43) q48) :); have q137 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q30 q31 q36) q43) q48 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) (sensors a) _ r _ (fun i => q30
        (q36.run (q43.run (q48.run i)))) q136 q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q138 (@Transfer.tr_std q48.stage ℝ 0) :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Op.act._proof_1 s a q123 y) _ (@Transfer.Prog.models_push _ _ _ q39 _ y _ _ (@Transfer.Prog.models_push _ _ _ _ _ q123 _ _ q136 q130) (@Rep.reidx _ q39 _ y _ (@Rep.reidx _ q39 _ y q37 q38 q43) q48)) :);
        have q141 := (@Transfer.Prog.models_push q48.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q39 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q25
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) a) (Op.act q123 y) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q16.run (q22.run (q29.run (q36.run (q43.run (q48.run i)))))))⟩, q23 (q29.run (q36.run (q43.run
        (q48.run i))))⟩) (fun i => DFunLike.coe (Alphabet.post (q49 i) 0 (q23 (q29.run (q36.run (q43.run (q48.run i)))))) (q37 (q43.run (q48.run i)))) q136 q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Expr ρ.1.1.2 ρ.1.2) q39 _ x _ (fun i => q44 (q48.run i)) q141 (@Rep.reidx _ q39 _ x q44 q45 q48) :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubExpr._proof_1 s a (Op.act q123 y) x) _ q142 :);
        have q144 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q39 _ q124 _ (fun i => DFunLike.coe (Alphabet.post (q49 i) 0 (q23 (q29.run (q36.run (q43.run (q48.run i)))))) (q37 (q43.run (q48.run i))) - q44
        (q48.run i)) q139 q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 s a r 0 q124) _ q144 :); have q146 := (@Transfer.Prog.models_push q48.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q13
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q13) q125 (fun i => ⟨PUnit.unit, Alphabet.Claim (q2 (q9.run (q16.run (q22.run (q29.run (q36.run (q43.run (q48.run i))))))))⟩)
        (fun i => { target := q23 (q29.run (q36.run (q43.run (q48.run i)))), sensor := q30 (q36.run (q43.run (q48.run i))), offset := 0, expr := DFunLike.coe (Alphabet.post (q49 i) 0 (q23 (q29.run (q36.run (q43.run (q48.run i)))))) (q37
                      (q43.run (q48.run i))) - q44 (q48.run i) }) q134 q145 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q13 q125) _ q146 :); have q148 := (@Transfer.Prog.models_push q48.stage
        ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) Transfer.Prog.empty q13) (Op.load q123 g)) q126 (fun i => ⟨⟨PUnit.unit, Alphabet.Claim (q2 (q9.run (q16.run (q22.run (q29.run (q36.run (q43.run (q48.run i))))))))⟩, Alphabet.Op.load (Alphabet.post (q49 i) 0) (q17 (q22.run
        (q29.run (q36.run (q43.run (q48.run i))))))⟩) (fun i => {{ target := q23 (q29.run (q36.run (q43.run (q48.run i)))), sensor := q30 (q36.run (q43.run (q48.run i))), offset := 0, expr := DFunLike.coe (Alphabet.post (q49 i) 0 (q23
                                                                     (q29.run (q36.run (q43.run (q48.run i)))))) (q37 (q43.run (q48.run i))) - q44 (q48.run i) }}) q135 q147 :); have q149 := (Transfer.tr_eq _ _ (Message.job
        (request D g r y x) f) _ _ _ q122 (Transfer.Prog.rep_read _ _ _ _ _ q127 _ q148) :);
        have q155 : (∀ (q150 : ShelfModel.Sample), @Eq (Finset (Alphabet.Claim (q2 (q9.run (q16.run (q22.run (q29.run (q36.run (q43.run (q48.run q150))))))))))
          (Alphabet.Message.job { parents := q10 (q16.run (q22.run (q29.run (q36.run (q43.run (q48.run q150)))))), guard := q17 (q22.run (q29.run (q36.run (q43.run (q48.run q150))))), tie := some ⟨q23 (q29.run (q36.run (q43.run
          (q48.run q150)))), (q30 (q36.run (q43.run (q48.run q150))), q37 (q43.run (q48.run q150)), q44 (q48.run q150))⟩ } (q49 q150)) (@Union.union (Finset (Alphabet.Claim (q2 (q9.run (q16.run (q22.run (q29.run (q36.run (q43.run
          (q48.run q150)))))))))) (@Finset.instUnion (Alphabet.Claim (q2 (q9.run (q16.run (q22.run (q29.run (q36.run (q43.run (q48.run q150))))))))) (fun a b => Classical.propDecidable (a = b))) (Alphabet.Op.load (Alphabet.post
          (q49 q150) 0) (q17 (q22.run (q29.run (q36.run (q43.run (q48.run q150))))))) ({{ target := q23 (q29.run (q36.run (q43.run (q48.run q150)))), sensor := q30 (q36.run (q43.run (q48.run q150))), offset := 0, expr := DFunLike.coe
                                                                                            (Alphabet.post (q49 q150) 0 (q23 (q29.run (q36.run (q43.run (q48.run q150)))))) (q37 (q43.run (q48.run q150))) - q44 (q48.run q150) }}))) := (fun
        (q150 : ShelfModel.Sample) => let q151 := (q36.run (q43.run (q48.run q150)) :); let q152 := (q22.run (q29.run q151) :); let q153 := (q16.run q152 :); (@q0 (q2 (q9.run q153)) (q10 q153) (q17 q152) (q23 (q29.run q151)) (q30 q151) (q37
        (q43.run (q48.run q150))) (q44 (q48.run q150)) (q49 q150) :) :); (Transfer.doneBase q48.stage _ (Transfer.finish _ _ q149 q155) :) :); (Transfer.discharge _ _ (sockets s) _ _ q47 q157 :) :);
        (Transfer.discharge _ _ q39 _ _ q42 q158 :) :); (Transfer.discharge _ _ q39 _ _ q35 q159 :) :); (Transfer.discharge _ _ (sensors a) _ _ q28 q160 :) :); (Transfer.discharge _ _ q25 _ _ q21 q161 :) :);
        (Transfer.discharge _ _ q19 _ _ q15 q162 :) :); (Transfer.discharge _ _ q12 _ _ q8 q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q164 :)
      exact Transfer.doneClose _ _ q166); clear s a request_job D g r y x f; intro s D g a r y x f); rfl

/-- New owner tasked with delivering `x`. -/
def Card.mint (F : Card B a) (D : Board s) (r : Sensor a) (x : Expr a) (n : ℕˢ) :=
  (request D F.g r F.x x).birth n

theorem Card.legal_mint : Legal (@Card.mint _ _ B) := by unfold mint; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                           fun J_5 r_4 x_5 a => Transfer.Prog.plot_read ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) × ℕ) (fun ρ => Alphabet.Owner ρ.1.1.2) (fun ρ =>
                                                           { time := 0, level := Finset.sup ρ.1.2.parents Alphabet.Owner.level + 1, nonce := ρ.2, handle := (Alphabet.messageCode ρ.1.1.2) ρ.1.2 }) (Transfer.Prog.plot_push
  ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
  (fixed Alphabet) Transfer.Prog.empty s) J_5) (Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset
  (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) × ρ.1.1.1.2.Sensor ρ.2) × Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) × Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.2) (fun ρ => Alphabet.Message ρ.1.1.1.1.1.1.2) (fun ρ =>
  { parents := ρ.1.1.1.1.1.2, guard := ρ.1.1.1.1.2, tie := some ⟨ρ.1.1.1.2, (ρ.1.1.2, ρ.1.2, ρ.2)⟩ }) (Transfer.Prog.plot_push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset
  (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) × ρ.1.1.1.2.Sensor ρ.2) × Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.2) (Transfer.Prog.plot_push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset
  (Alphabet.Owner ρ.2)) × Finset (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) × ρ.1.1.1.2.Sensor ρ.2) (fun ρ => Alphabet.Expr ρ.1.1.1.1.2 ρ.1.2) (Transfer.Prog.plot_push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset
  (Alphabet.Owner ρ.2)) × Finset (Alphabet.Claim ρ.1.2)) × ρ.1.1.2.Target) (fun ρ => ρ.1.1.1.2.Sensor ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) × Finset (Alphabet.Claim ρ.1.2))
  (fun ρ => ρ.1.1.2.Target) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset
  (Alphabet.Owner ρ.2)) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_5) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.app (legal_g J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5)
  (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
  (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
    (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (legal_x J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) ‹Plot x_5›)

namespace Market

/-- Witnessed membership in F at observation o: live substitution satisfying
the guard and locking the output to the given x. -/
def Hit (M : Market B) (o : Obs G) (r : Sensor a) (F : Card B a) (x : Expr a) :=
  ∃ u : Op s, M.Plays o u ∧ M.Silent o (u ▷ F.g) ∧ M.Silent o {see r 0 (u ⋆ₑ F.x - x)}

variable {F : Card B a}

namespace Valid

def tag (p : M.Valid o D) (hx : B.Good x) : Card B a :=
  ⟨D.jobs,x,p.ok,hx⟩

/-- Toll local criterion: can pay for minting. -/
theorem mint (p : M.Valid o D) (hr : B.sense r) (hx : B.Good x) (loc : x.On D.area)
    (z : o.Vanish (M.toll r (p.tag hx) F)) (n : ℕˢ) :
    M.Ready o (F.mint D r x n).socket ∧
    M.Silent o ((F.into (F.mint D r x n).socket).lock r x) := by
  let j := F.mint D r x n
  have par : j.parents = D := by unfold j; rw [Card.mint,Owner.parents_birth,request_board]
  have lvl : j.level = D.nextLevel := by simp [j,Card.mint,request_board]
  have job : j.job = (F.into j.socket).lock r x := by
    unfold j Card.mint
    rw [Owner.job_birth,request_job]; rfl
  have miss : j ∉ D := fun m => (Board.level_lt m).ne lvl
  have privateOn := (F.on_into j.socket).mono j.socket_in
  have v : M.Valid o j.cluster := by
    apply Valid.extend (by rw [par]; exact p)
    refine ⟨by rw [par]; exact p.closed,by rw [lvl,par]; exact fun _ => Board.level_lt,
      by rw [job]; exact (F.into _).ok_lock hr hx,?_,?_⟩
    · rw [job]
      exact (privateOn.mono (Owner.area_in j.self)).lock _
        (loc.mono (Board.area_mono (by unfold Owner.cluster; rw [par]; exact le_sup_left)))
    · rw [par,Owner.localJob,job, privateOn.cut_lock r (loc.mono (Board.area_miss miss)),M.full_into hr]
      have l : (p.tag hx).On D.area := ⟨p.place,loc⟩
      rw [M.toll_at hr _ _ (l.mono (Board.miss_socket miss))] at z
      exact z
  refine ⟨⟨_,v,Owner.socket_sub j.self⟩,_,v,.of_le v.ok ?_⟩
  exact job ▸ Board.le_jobs j.self

theorem toll_persist (p : M.Valid o D) (q : M.Valid o E) (l : D ≤ E)
    (hr : B.sense r) (hx : B.Good x) (loc : x.On D.area) (F : Card B a) :
    o.Vanish (M.toll r (q.tag hx) F - M.toll r (p.tag hx) F) := by
  obtain ⟨i,fresh⟩ := E.fresh
  have d : (p.tag hx).On D.area := ⟨p.place,loc⟩
  have e : (q.tag hx).On E.area := ⟨q.place,loc.mono (Board.area_mono l)⟩
  rw [M.toll_at hr _ _ (e.mono fresh),
    M.toll_at hr _ _ ((d.mono (Board.area_mono l)).mono fresh),sub_sub_sub_cancel_right]
  apply p.persist q l ((F.into i).ok_lock hr hx)
  intro j m n
  exact ((F.on_into i).mono (flip_compl (fun _ v => fresh (Owner.area_in m v)))).lock _
    (loc.mono (Board.area_miss n))

/-- Toll criterion for solvability. Forward by shear (`toll_free`), passing to a joint
board first via persistence. Backward by minting. -/
theorem hit_iff (p : M.Valid o D) (hr : B.sense r)
    (hx : B.Good x) (loc : x.On D.area) :
    M.Hit o r F x ↔ o.Vanish (M.toll r (p.tag hx) F) := by
  constructor
  · rintro ⟨u,⟨E,t,a⟩,g,e⟩
    have q := p.sup t
    have A : M.Action (D ⊔ E).area u := a.mono (Board.area_mono le_sup_right)
    have l : x.On (D ⊔ E).area := loc.mono (Board.area_mono le_sup_left)
    have z : o.Vanish (M.toll r (q.tag hx) F) := by
      obtain ⟨i,fresh⟩ := Board.fresh (D ⊔ E)
      have inside : (q.tag hx).On (D ⊔ E).area := ⟨q.place,l⟩
      exact toll_free (inside.mono fresh) (A.mono fresh)
        (g.knows q (A.on_load _)) (e.knows q (by simp [(A.inside F.x).sub l]))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
     let qq5 := Tropic.Step.two qq4
     let qq6 := Scale.R.val (toll M r (tag p hx) F)
     have qq7 := Tropic.Op.subRow qq4 (Scale.R.val (toll M r (tag q hx) F)) qq6
     let qq8 := Scale.R.val o.unit
     have qq9 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val (toll M r (tag q hx) F) - qq6) fun h => qq8) (Tropic.fork qq4 2 (fun h => qq6) fun h => Scale.R.val (toll M r
       (tag q hx) F)) }) 0 (Scale.R.val (toll M r (tag q hx) F) - qq6) 7 rfl rfl
     have qq10 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val (toll M r (tag q hx) F) - qq6) fun h => qq8) (Tropic.fork qq4 2 (fun h => qq6) fun h => Scale.R.val (toll M r
       (tag q hx) F)) }) 2 qq6 7 rfl rfl
     have qq11 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val (toll M r (tag q hx) F) - qq6) fun h => qq8) (Tropic.fork qq4 2 (fun h => qq6) fun h => Scale.R.val (toll M r
       (tag q hx) F)) }) 3 (Scale.R.val (toll M r (tag q hx) F)) 7 rfl rfl
     have qq12 := Tropic.Lin.radd _ _ _ _ qq9 _ _ qq10 _ _ qq11 qq7
     have qq13 := Tropic.Lin.ofZero _ _ false qq6 _ (Tropic.Lin.rzNeg _ _ _ qq12)
     have qq19 := fun (qq17 : Tropic.Good qq4 false false qq8) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq8) (¬Tropic.Good qq4 true true qq8) (Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) qq8) (Iff.mp (@RTrop.lt G 0 o.unit)
       (@Obs.pos G o)) (Tropic.Step.of_zero qq4 qq8 true qq17)
     have qq28 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val (toll M r (tag q hx) F) - qq6) fun h => qq8) (Tropic.fork qq4 2 (fun h => qq6) fun h => Scale.R.val (toll M r
       (tag q hx) F)) }) 1 qq8 7 rfl rfl
     have qq29 := @le_sup_left (Board s) instSemilatticeSupElHFinset D E
     have qq30 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v o.q) qq8 (Scale.R.val (toll M r (tag q hx) F) - qq6)) (@Iff.refl _) (toll_persist p q qq29 hr hx loc F)
     have qq32 := Tropic.checked qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val (toll M r (tag q hx) F) - qq6) fun h => qq8) (Tropic.fork qq4 2 (fun h => qq6) fun h => Scale.R.val (toll M r
       (tag q hx) F)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
     have qq34 := fun (qq1 : ¬Obs.Vanish o (toll M r (tag p hx) F)) => have qq16 := (fun (qq15 : ¬Tropic.Cmp qq4 (Scale.v o.q) qq8 qq6) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq15) :); have qq20 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq16) qq19 :); have qq22 := (fun (qq14 : Tropic.Cmp qq4 qq5 qq6 (Scale.R.val (toll M r (tag q hx) F))) => have qq21 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq11 _ _ (@Tropic.spot_intro qq4 _ 1 qq8 7 rfl rfl)
       (@Iff.mp _ _ (@Iff.refl _) z) (Tropic.Step.cmp_link _ _ _ _ qq14 qq20) _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.weak qq4 _ _ _ qq8 _ (@Tropic.spot_intro qq4 _ 1 qq8 7 rfl rfl) qq6 _ qq10 (Classical.byContradiction qq16) qq19
       (@Tropic.Mag.rootMark qq4 _)) _ (@Tropic.Mag.weak qq4 _ _ qq5 qq6 _ qq10 _ _ qq11 qq14 qq20 (@Tropic.Mag.twoMark qq4 _))) (@Tropic.checked qq4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq21 :) :);
       have qq23 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq11 qq22 :); have qq26 := (fun (qq2 : ¬Tropic.Cmp qq4 qq5 qq6 (Scale.R.val (toll M r (tag q hx) F) - qq6)) => have qq24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 3))) qq23 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ qq9 qq2) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro qq4 _ 2 qq6 7 rfl rfl) _
       (Tropic.Lin.plus _ _ _ _ _ qq13 _ qq24) 0 (@Tropic.checked qq4 _ _ 7 rfl rfl) qq20 :) :); have qq27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq26) qq20 :); have qq31 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak qq4 _ _ _ qq8 _ qq28 qq6 _ qq10 (Classical.byContradiction qq16) qq19 (@Tropic.Mag.rootMark qq4 _)) _ (@Tropic.Mag.weak qq4 _ _ qq5 qq6 _ qq10 _ _ qq9 (Classical.byContradiction qq26) qq20
       (@Tropic.Mag.twoMark qq4 _)) :); have qq33 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq9 _ _ qq28 qq30 qq27 _ qq31 qq32 :); (Tropic.Mag.finish _ _ qq33 :)
     exact Classical.byContradiction qq34)
  · intro z
    obtain ⟨f,h⟩ := p.mint hr hx loc z 0
    exact ⟨_,f.plays,h.fst,h.snd⟩

end Valid
