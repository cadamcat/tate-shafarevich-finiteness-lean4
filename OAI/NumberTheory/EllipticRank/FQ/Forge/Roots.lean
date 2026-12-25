-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Engine.SSA
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Exchange
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Join

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open Classical

variable {z : Input}

abbrev Foot (z : Input) := HFinset (keys (abc z))

def printFoot (i : Socket (abc z)) (s : Foot z) : Foot z :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters (delta% ρ.2))) × Finset (Alphabet.Key (letters (delta% (delta% ρ.1).2)))) (fun ρ => Finset (Alphabet.Key (letters (delta% (delta% (delta% ρ.1).1).2))))
    (fun ρ => Finset.image (Alphabet.Key.rename (delta% (delta% ρ.1).2) 0) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters (delta% ρ.2))) (fun ρ => Finset (Alphabet.Key (letters
    (delta% (delta% ρ.1).2)))) (Foot z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Socket (letters (delta% ρ.2))) (sockets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
    (delta% z.2)) i) s) (Foot z) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i))
         (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _
         (fun i => Alphabet.Key (letters (q2 i))) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q8 :); have q26 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Finset
         (Alphabet.Key (letters (q2 (q10.run i))))) (q12 : Rep q10.stage s q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q10.run i)))
         (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q10))) :);
         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q13 :); have q24 := (fun (q15 : Reidx q10.stage) (q16 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (q2 (q10.run (q15.run i)))))
         (q17 : Rep q15.stage i q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q10.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q10) q15) :);
         have q19 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.2)) (sockets (abc z)) _ i _ q16 q18 q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (Foot z) _ s _
         (fun i => q11 (q15.run i)) q19 (@Rep.reidx _ _ _ s q11 q12 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _ (fun i => Alphabet.Key (letters (q2 (q10.run
         (q15.run i))))) (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
         (abc._proof_1 z) _ q18))) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q21 :); have q23 := (@Transfer.Prog.fits q15.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) × Finset
         (Alphabet.Key (letters ρ.1.2))) (fun ρ => Finset (Alphabet.Key (letters ρ.1.1.2))) (fun ρ => Finset.image (Alphabet.Key.rename ρ.1.2 0) ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2))
         (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (Foot z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Socket (letters ρ.2)) (sockets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
         (fixed Frame) Transfer.Prog.empty z.f) i) s) (Foot z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q15.run i))⟩, q16 i⟩, q11 (q15.run i)⟩) q20 q22 :); (Transfer.doneBase q15.stage _ q23 :) :); (Transfer.discharge _ _ (sockets
         (abc z)) _ _ q14 q24 :) :); (Transfer.discharge _ _ (Foot z) _ _ q9 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q27 :)
       exact Transfer.doneClose _ _ q29))

theorem printFoot_mem (i : Socket (abc z)) (s) (j : Key (abc z)) :
    j ∈ printFoot i s ↔ ∃ k : Key (abc z), k ∈ s ∧ k.rename i 0 = j := by
  (suffices q0 : ∀ (capture : Frame) (i : Alphabet.Socket (letters capture)) (s : Finset (Alphabet.Key (letters capture))) (j : Alphabet.Key (letters capture)), j ∈ Finset.image
     (Alphabet.Key.rename i 0) s ↔ ∃ k ∈ s, Alphabet.Key.rename i 0 k = j from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed Alphabet
      let q12 := sockets (abc z)
      let q15 := keys (abc z)
      have q58 := fun (q31 : ShelfModel.Stage) => have q56 := (fun (q32 : ShelfModel.Sample → Frame) (q33 : Rep q31 z.f q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q32
        (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q32 i))
        (@Transfer.Prog.models_empty q31) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q15 _ (fun i =>
        Alphabet.Key (letters (q32 i))) (@Transfer.Prog.models_empty q31) q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q38 :); have q55 := (fun (q40 : Reidx q31) (q41 : (i : ShelfModel.Sample) → Finset
        (Alphabet.Key (letters (q32 (q40.run i))))) (q42 : Rep q40.stage s q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q32 (q40.run i))) (@Transfer.Prog.models_empty q40.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx q31 _ _ z.f q32 q33 q40))) :);
        have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q43 :); have q54 := (fun (q45 : Reidx q40.stage) (q46 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (q32 (q40.run (q45.run i)))))
        (q47 : Rep q45.stage i q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q32 (q40.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q33 q40) q45) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.2)) q12 _ i _ q46 q48 q47 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (Foot z) _ s _ (fun i => q41
        (q45.run i)) q49 (@Rep.reidx _ _ _ s q41 q42 q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q15 _ (fun i => Alphabet.Key (letters (q32 (q40.run (q45.run i)))))
        (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6
        (abc._proof_1 z) _ q48))) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q51 :); have q53 := (@Transfer.Prog.fits q45.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) × Finset
        (Alphabet.Key (letters ρ.1.2))) (fun ρ => Finset (Alphabet.Key (letters ρ.1.1.2))) (fun ρ => Finset.image (Alphabet.Key.rename ρ.1.2 0) ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2))
        (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (Foot z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Socket (letters ρ.2)) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) i) s) (Foot z) (fun i => ⟨⟨⟨PUnit.unit, q32 (q40.run (q45.run i))⟩, q46 i⟩, q41 (q45.run i)⟩) q50 q52 :); (Transfer.doneBase q45.stage _ q53 :) :);
        (Transfer.discharge _ _ q12 _ _ q44 q54 :) :); (Transfer.discharge _ _ (Foot z) _ _ q39 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 2) Frame) q56 :)
      have q92 := fun (q1 : ShelfModel.Stage) => have q90 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 i))
        (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q7 :); have q89 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (q2 (q9.run i))))
        (q11 : Rep q9.stage i q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6
        (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q9))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Key ρ.2) _ _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q15 _ (fun i => Alphabet.Key (letters (q2 (q9.run i)))) (@Transfer.Prog.models_empty q9.stage) q14 :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q16 :); have q88 := (fun (q18 : Reidx q9.stage) (q19 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q2 (q9.run (q18.run i))))))
        (q20 : Rep q18.stage s q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q9) q18) :);
        have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run (q18.run i))))
        (@Transfer.Prog.models_empty q18.stage) q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q23 :); have q87 := (fun (q25 : Reidx q18.stage) (q26 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2
        (q9.run (q18.run (q25.run i)))))) (q27 : Rep q25.stage j q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run (q18.run (q25.run i)))))
        (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx
        (Rep.reidx q3 q9) q18) q25))) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q15 _ (fun i =>
        Alphabet.Key (letters (q2 (q9.run (q18.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) q29 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q18.run (q25.run i))))
        (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q18) q25) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.2)) q12 _ i _ (fun i => q10 (q18.run (q25.run i))) q59
        (@Rep.reidx _ q12 _ i _ (@Rep.reidx _ q12 _ i q10 q11 q18) q25) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (Foot z) _ s _ (fun i => q19 (q25.run i)) q60 (Rep.reidx q20 q25) :);
        have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q61 :); have q63 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset q15)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q15) (printFoot i s) (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q9.run (q18.run (q25.run i)))))⟩) (fun i => Finset.image
        (Alphabet.Key.rename (q10 (q18.run (q25.run i))) 0) (q19 (q25.run i))) q30 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q15 _ j _ q26 q63 q27 :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q64 :); have q81 := (fun (q66 : Key (abc z)) (q67 : Reidx q25.stage) (q68 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2 (q9.run (q18.run (q25.run (q67.run i))))))) (q69 : Rep q67.stage q66 q68) =>
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run (q18.run (q25.run (q67.run i)))))) (@Transfer.Prog.models_empty q67.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6
        (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q18) q25) q67))) :);
        have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q15 _ (fun i => Alphabet.Key (letters (q2 (q9.run (q18.run
        (q25.run (q67.run i))))))) (@Transfer.Prog.models_empty q67.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q15) _ s _ (fun i => q19 (q25.run (q67.run i))) q72 (@Rep.reidx _ _ _ s _
        (Rep.reidx q20 q25) q67) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q15 _ q66 _ q68 q73 q69 :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet.Socket ρ.2) q12 _ i _ (fun i => q10 (q18.run (q25.run (q67.run i)))) q70 (@Rep.reidx _ q12 _ i _ (@Rep.reidx _ q12 _ i _ (@Rep.reidx _ q12 _ i q10 q11 q18) q25) q67) :); have q77 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q76 (@Transfer.tr_std q67.stage ℝ 0) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.1.1.2) q15 _ q66 _ q68 q77 q69 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Key.rename._proof_1 (abc z) i 0 q66) _ q78 :); have q80 := (Transfer.tr_eq _ _ (Key.rename i 0 q66) _ _ _ q79 (@Rep.reidx _ q15 _ j q26 q27 q67) :); (Transfer.tr_and _ _ _ _ q75 q80 :) :); have q82 := (Transfer.tr_ex q15 _
        (fun k => k ∈ s ∧ Key.rename i 0 k = j) (fun i k => k ∈ q19 (q25.run i) ∧ Alphabet.Key.rename (q10 (q18.run (q25.run i))) 0 k = q26 i) q29 q81 :); have q85 := (fun (q83 : ShelfModel.Sample) => q0 (q2 (q9.run (q18.run
        (q25.run q83)))) (q10 (q18.run (q25.run q83))) (q19 (q25.run q83)) (q26 q83) :); have q86 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q65 q82) q85 :); (Transfer.doneBase q25.stage _ q86 :) :);
        (Transfer.discharge _ _ q15 _ _ q24 q87 :) :); (Transfer.discharge _ _ (Foot z) _ _ q17 q88 :) :); (Transfer.discharge _ _ q12 _ _ q8 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q90 :)
      exact Transfer.doneClose _ _ q92); clear i s j; intro capture i s j); simp

theorem printFoot_mono (i : Socket (abc z)) {s t} (h : s ≤ t) :
    printFoot i s ≤ printFoot i t := by (suffices q0 : ∀ (capture : Frame) {s t : Finset (Alphabet.Key (letters capture))}, (∀ ⦃i : Alphabet.Key (letters capture)⦄, i ∈ s → i ∈ t) → ∀ (i : Alphabet.Socket
                                           (letters capture)) ⦃i_1 : Alphabet.Key (letters capture)⦄, i_1 ∈ Finset.image (Alphabet.Key.rename i 0) s → i_1 ∈ Finset.image (Alphabet.Key.rename i 0) t from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            let q6 := fixed Alphabet
                                            let q9 := GermKit.U.standard (Type 1)
                                            let q10 := keys (abc z)
                                            let q16 := Foot z
                                            let q35 := HFinset q10
                                            let q51 := sockets (abc z)
                                            have q91 := fun (q64 : ShelfModel.Stage) => have q89 := (fun (q65 : ShelfModel.Sample → Frame) (q66 : Rep q64 z.f q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                              (fixed Frame) _ z.f _ q65 (@Transfer.Prog.models_empty q64) q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Alphabet) q6 _ (abc z) _ (fun i => letters (q65 i)) (@Transfer.Prog.models_empty q64) q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q69 :);
                                              have q71 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Key (letters (q65 i))) (@Transfer.Prog.models_empty q64) q70 :);
                                              have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q71 :); have q88 := (fun (q73 : Reidx q64) (q74 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q65 (q73.run i)))))
                                              (q75 : Rep q73.stage s q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q65 (q73.run i))) (@Transfer.Prog.models_empty q73.stage)
                                              (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q73.stage)
                                              (@Rep.reidx q64 _ _ z.f q65 q66 q73))) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q76 :); have q87 := (fun (q78 : Reidx q73.stage)
                                              (q79 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (q65 (q73.run (q78.run i))))) (q80 : Rep q78.stage i q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                              (fixed Frame) _ z.f _ (fun i => q65 (q73.run (q78.run i))) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx (Rep.reidx q66 q73) q78) :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Alphabet.Socket (letters ρ.2)) q51 _ i _ q79 q81 q80 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q16 _ s _ (fun i => q74 (q78.run i)) q82
                                              (@Rep.reidx _ q16 _ s q74 q75 q78) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Key (letters (q65 (q73.run (q78.run i)))))
                                              (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q78.stage)
                                              (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ q81))) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q84 :); have q86 := (@Transfer.Prog.fits q78.stage
                                              ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => Finset (Alphabet.Key (letters ρ.1.1.2))) (fun ρ => Finset.image
                                              (Alphabet.Key.rename ρ.1.2 0) ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q16 (Transfer.Prog.push
                                              ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Socket (letters ρ.2)) q51 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) i) s) q16 (fun i =>
                                              ⟨⟨⟨PUnit.unit, q65 (q73.run (q78.run i))⟩, q79 i⟩, q74 (q78.run i)⟩) q83 q85 :); (Transfer.doneBase q78.stage _ q86 :) :); (Transfer.discharge _ _ q51 _ _ q77 q87 :) :);
                                              (Transfer.discharge _ _ q16 _ _ q72 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 (Type 2) Frame) q89 :)
                                            have q126 := fun (q99 : ShelfModel.Stage) => have q124 := (fun (q100 : ShelfModel.Sample → Frame) (q101 : Rep q99 z.f q100) => have q102 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                              (fixed Frame) _ z.f _ q100 (@Transfer.Prog.models_empty q99) q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q102 :); have q104 := (Transfer.Prog.models_push _
                                              (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q100 i)) (@Transfer.Prog.models_empty q99) q103 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q104 :);
                                              have q106 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Key (letters (q100 i))) (@Transfer.Prog.models_empty q99) q105 :);
                                              have q107 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q106 :); have q123 := (fun (q108 : Reidx q99) (q109 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q100
                                              (q108.run i))))) (q110 : Rep q108.stage t q109) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q100 (q108.run i)))
                                              (@Transfer.Prog.models_empty q108.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q108.stage)
                                              (@Rep.reidx q99 _ _ z.f q100 q101 q108))) :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q111 :); have q122 := (fun (q113 : Reidx q108.stage)
                                              (q114 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (q100 (q108.run (q113.run i))))) (q115 : Rep q113.stage i q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                              (fixed Frame) _ z.f _ (fun i => q100 (q108.run (q113.run i))) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx (Rep.reidx q101 q108) q113) :); have q117 := (Transfer.Prog.models_push _
                                              (fun ρ => Alphabet.Socket (letters ρ.2)) q51 _ i _ q114 q116 q115 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q16 _ t _ (fun i => q109
                                              (q113.run i)) q117 (@Rep.reidx _ q16 _ t q109 q110 q113) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Key (letters (q100 (q108.run
                                              (q113.run i))))) (@Transfer.Prog.models_empty q113.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q113.stage)
                                              (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ q116))) :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q119 :); have q121 := (@Transfer.Prog.fits q113.stage
                                              ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => Finset (Alphabet.Key (letters ρ.1.1.2))) (fun ρ => Finset.image
                                              (Alphabet.Key.rename ρ.1.2 0) ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q16 (Transfer.Prog.push
                                              ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Socket (letters ρ.2)) q51 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) i) t) q16 (fun i =>
                                              ⟨⟨⟨PUnit.unit, q100 (q108.run (q113.run i))⟩, q114 i⟩, q109 (q113.run i)⟩) q118 q120 :); (Transfer.doneBase q113.stage _ q121 :) :); (Transfer.discharge _ _ q51 _ _ q112 q122 :) :);
                                              (Transfer.discharge _ _ q16 _ _ q107 q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q99 (Type 2) Frame) q124 :)
                                            have q143 := fun (q1 : ShelfModel.Stage) => have q141 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                              (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Alphabet) q6 _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q7 :);
                                              have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Key (letters (q2 i))) (@Transfer.Prog.models_empty q1) q8 :); have q12 := (Transfer.Prog.rep_readType _
                                              (fun ρ => Finset ρ.2) _ _ q11 :); have q140 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q2 (q13.run i))))) (q15 : Rep q13.stage s q14) =>
                                              have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6
                                              (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q13))) :);
                                              have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Key (letters (q2
                                              (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q19 :); have q139 := (fun (q21 : Reidx q13.stage)
                                              (q22 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q2 (q13.run (q21.run i)))))) (q23 : Rep q21.stage t q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                              (fixed Frame) _ z.f _ (fun i => q2 (q13.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q13) q21) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
                                              (abc._proof_1 z) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q13.run (q21.run i))))
                                              (@Transfer.Prog.models_empty q21.stage) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q26 :); have q42 := (fun (q28 : Obj.El q10) (q29 : Reidx q21.stage)
                                              (q30 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2 (q13.run (q21.run (q29.run i)))))) (q31 : Rep q29.stage q28 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _
                                              (abc z) _ (fun i => letters (q2 (q13.run (q21.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _
                                              (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q13) q21) q29))) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              Alphabet.Key ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Key (letters (q2 (q13.run (q21.run (q29.run i))))))
                                              (@Transfer.Prog.models_empty q29.stage) q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q35 _ s _ (fun i => q14 (q21.run (q29.run i))) q34 (@Rep.reidx _ q16 _ s _
                                              (@Rep.reidx _ q16 _ s q14 q15 q21) q29) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q10 _ q28 _ q30 q36 q31 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                              ρ.2 ∈ ρ.1.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q35 _ t _ (fun i => q22 (q29.run i)) q34 (@Rep.reidx _ q16 _ t q22 q23 q29) :);
                                              have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q10 _ q28 _ q30 q39 q31 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q40 :);
                                              (Transfer.tr_arrow _ _ _ _ q38 q41 :) :); have q43 := (Transfer.tr_all q10 _ (fun ⦃i⦄ => i ∈ s → i ∈ t) (fun i ⦃i_1⦄ => i_1 ∈ q14 (q21.run i) → i_1 ∈ q22 i) q27 q42 :); have q138 := (fun
                                              (q44 : Reidx q21.stage) (q45 : ∀ (i : ShelfModel.Sample) ⦃i_1 : Alphabet.Key (letters (q2 (q13.run (q21.run (q44.run i)))))⦄, i_1 ∈ q14 (q21.run (q44.run i)) → i_1 ∈ q22 (q44.run i)) =>
                                              have q46 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q13.run (q21.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage)
                                              (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx
                                              (Rep.reidx q3 q13) q21) q44))) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q46 :); have q137 := (fun (q48 : Reidx q44.stage)
                                              (q49 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (q2 (q13.run (q21.run (q44.run (q48.run i))))))) (q50 : Rep q48.stage i q49) => have q52 := (Transfer.Prog.rep_read _ _ _ _ _
                                              (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx
                                              (Rep.reidx q3 q13) q21) q44) q48)) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q13.run (q21.run (q44.run (q48.run i))))))
                                              (@Transfer.Prog.models_empty q48.stage) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q53 :); have q132 := (fun (q55 : Obj.El q10) (q56 : Reidx q48.stage)
                                              (q57 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2 (q13.run (q21.run (q44.run (q48.run (q56.run i)))))))) (q58 : Rep q56.stage q55 q57) => have q59 := (Transfer.Prog.models_push _
                                              (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q13.run (q21.run (q44.run (q48.run (q56.run i)))))) (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _
                                              (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q13) q21) q44) q48) q56) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q59 :); have q61 := (Transfer.Prog.models_push _
                                              (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q13.run (q21.run (q44.run (q48.run (q56.run i))))))) (@Transfer.Prog.models_empty q56.stage) q60 :);
                                              have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Key (letters (q2
                                              (q13.run (q21.run (q44.run (q48.run (q56.run i)))))))) (@Transfer.Prog.models_empty q56.stage) q62 :); have q92 := (Rep.reidx (@Rep.reidx _ q16 _ s _ (@Rep.reidx _ q16 _ s _
                                              (@Rep.reidx _ q16 _ s q14 q15 q21) q44) q48) q56 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.2)) q51 _ i _ (fun i => q49 (q56.run i)) q59
                                              (@Rep.reidx _ q51 _ i q49 q50 q56) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q16 _ s _ (fun i => q14 (q21.run (q44.run (q48.run
                                              (q56.run i))))) q93 q92 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q91) _ q94 :); have q96 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Type 1)
                                              (fun ρ => Finset ρ.2) q35 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q9 Transfer.Prog.empty q10) (printFoot i s) (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q13.run (q21.run (q44.run
                                              (q48.run (q56.run i)))))))⟩) (fun i => Finset.image (Alphabet.Key.rename (q49 (q56.run i)) 0) (q14 (q21.run (q44.run (q48.run (q56.run i)))))) q63 q95 :);
                                              have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q10 _ q55 _ q57 q96 q58 :); have q98 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q97 :);
                                              have q127 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q16 _ t _ (fun i => q22 (q44.run (q48.run (q56.run i)))) q93 (@Rep.reidx _ q16 _ t _
                                              (@Rep.reidx _ q16 _ t _ (@Rep.reidx _ q16 _ t q22 q23 q44) q48) q56) :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q126) _ q127 :);
                                              have q129 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q35 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q9 Transfer.Prog.empty q10)
                                              (printFoot i t) (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q13.run (q21.run (q44.run (q48.run (q56.run i)))))))⟩) (fun i => Finset.image (Alphabet.Key.rename (q49 (q56.run i)) 0) (q22
                                              (q44.run (q48.run (q56.run i))))) q63 q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q10 _ q55 _ q57 q129 q58 :); have q131 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                              ρ.2 ∈ ρ.1.2) _ _ q130 :); (Transfer.tr_arrow _ _ _ _ q98 q131 :) :); have q133 := (Transfer.tr_all q10 _ (fun ⦃i_1⦄ => i_1 ∈ printFoot i s → i_1 ∈ printFoot i t) (fun i ⦃i_1⦄ =>
                                              i_1 ∈ Finset.image (Alphabet.Key.rename (q49 i) 0) (q14 (q21.run (q44.run (q48.run i)))) → i_1 ∈ Finset.image (Alphabet.Key.rename (q49 i) 0) (q22 (q44.run (q48.run i)))) q54 q132 :);
                                              have q135 := (fun (q134 : ShelfModel.Sample) => q0 _ (q45 (q48.run q134)) (q49 q134) :); (Transfer.doneBase q48.stage _ (Transfer.finish _ _ q133 q135) :) :);
                                              (Transfer.discharge _ _ q51 _ _ q47 q137 :) :); (Transfer.dischargeProof _ _ _ h _ q43 q138 :) :); (Transfer.discharge _ _ q16 _ _ q20 q139 :) :); (Transfer.discharge _ _ q16 _ _ q12 q140 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q141 :)
                                            exact Transfer.doneClose _ _ q143); clear i s t h; intro capture s t h i); exact Finset.image_subset_image h

theorem printFoot_range (i : Socket (abc z)) {s} {j : Key (abc z)} (h : j ∈ printFoot i s) :
    j.store ∈ i.range := by
  obtain ⟨k,_,rfl⟩ := (printFoot_mem ..).mp h; (suffices q0 : ∀ (capture : Frame) (i : Alphabet.Socket (letters capture)) (k : Alphabet.Key (letters capture)), (Alphabet.Key.rename i 0 k).store ∈ Set.range (DFunLike.coe i) from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                     (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q6 :);
                                                     have q35 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (q2 (q8.run i)))) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _
                                                     (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q8))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     Alphabet.Key ρ.2) _ _ q11 :); have q33 := (fun (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2 (q8.run (q13.run i))))) (q15 : Rep q13.stage k q14) =>
                                                     have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q8.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
                                                     (Rep.reidx q3 q8) q13) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
                                                     (abc z) _ (fun i => letters (q2 (q8.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.range._proof_1 (abc z) i) _
                                                     (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q18 (@Rep.reidx _ _ _ i q9 q10 q13)) :); have q20 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set
                                                     (Alphabet.Store ρ.2)) (regions (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (Socket.range i) (fun i => ⟨PUnit.unit, letters (q2
                                                     (q8.run (q13.run i)))⟩) (fun i => Set.range (DFunLike.coe (q9 (q13.run i)))) q18 q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets (abc z)) _ i _
                                                     (fun i => q9 (q13.run i)) q18 (Rep.reidx q10 q13) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q21 (@Transfer.tr_std q13.stage ℝ 0) :);
                                                     have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.1.1.2) (keys (abc z)) _ k _ q14 q22 q15 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.rename._proof_1
                                                     (abc z) i 0 k) _ q23 :); have q25 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) (keys (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                     Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (Key.rename i 0 k) (fun i => ⟨PUnit.unit, letters (q2 (q8.run (q13.run i)))⟩) (fun i => Alphabet.Key.rename (q9 (q13.run i)) 0
                                                     (q14 i)) q18 q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.store._proof_1 (abc z) (Key.rename i 0 k)) _ q25 :); have q27 := (@Transfer.Prog.models_push q13.stage
                                                     ((ρ : (_ : PUnit.{1}) × Alphabet) × Set (Alphabet.Store ρ.2)) (fun ρ => Alphabet.Store ρ.1.2) (stores (abc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set
                                                     (Alphabet.Store ρ.2)) (regions (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (Socket.range i)) (Key.store (Key.rename i 0 k))
                                                     (fun i => ⟨⟨PUnit.unit, letters (q2 (q8.run (q13.run i)))⟩, Set.range (DFunLike.coe (q9 (q13.run i)))⟩) (fun i => (Alphabet.Key.rename (q9 (q13.run i)) 0 (q14 i)).store) q20 q26 :);
                                                     have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q27 :); have q31 := (fun (q29 : ShelfModel.Sample) => q0 (q2 (q8.run (q13.run q29))) (q9 (q13.run q29)) (q14 q29) :);
                                                     (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q28 q31) :) :); (Transfer.discharge _ _ (keys (abc z)) _ _ q12 q33 :) :); (Transfer.discharge _ _ (sockets (abc z)) _ _ q7 q35 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q37 :)
                                                   exact Transfer.doneClose _ _ q39); rename_i qc0; clear i k qc0 h; intro capture i k); exact ⟨_,rfl⟩

@[simp] theorem root_sup (g h : Guard (abc z)) :
    root (g ⊔ h) = root g ⊔ root h := by (suffices q0 : ∀ (capture : Frame) (g h : Finset (Alphabet.Claim (letters capture))), roots (g ∪ h) = roots g ∪ roots h from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             let q8 := claims (abc z)
                                             let q14 := HFinset q8
                                             have q29 := @HFinset.instUnionEl._proof_1 (keys (abc z)) (root g) (root h)
                                             have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                               (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q6 :);
                                               have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Claim (letters (q2 i))) (@Transfer.Prog.models_empty q1) q7 :);
                                               have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q9 :); have q42 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q11.run i)))))
                                               (q13 : Rep q11.stage g q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q11.run i)))
                                               (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q11.stage)
                                               (@Rep.reidx q1 _ _ z.f q2 q3 q11))) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                               (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Claim (letters (q2 (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                               Finset ρ.2) _ _ q17 :); have q41 := (fun (q19 : Reidx q11.stage) (q20 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q11.run (q19.run i)))))) (q21 : Rep q19.stage h q20) =>
                                               have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
                                               (Rep.reidx q3 q11) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Claim (letters (q2 (q11.run (q19.run i)))))
                                               (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q19.stage)
                                               (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q22))) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ g _ (fun i => q12 (q19.run i)) q23
                                               (@Rep.reidx _ q14 _ g q12 q13 q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q14 _ h _ q20 q24 q21 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
                                               (@HFinset.instUnionEl._proof_1 q8 g h) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q14 _ (g ⊔ h) _ (fun i => q12
                                               (q19.run i) ∪ q20 i) q22 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@root._proof_1 z (g ⊔ h)) _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                               (GermKit.U.standard (Type 1)) _ (keys (abc z)) _ (fun i => Alphabet.Key (letters (q2 (q11.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                               (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q22))) :);
                                               have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@root._proof_1 z g) _ (@Transfer.Prog.models_push _ _ _ q14 _ g _ _ q22 (@Rep.reidx _ q14 _ g q12 q13 q19)) :);
                                               have q32 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset (keys (abc z))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
                                               (Type 1)) Transfer.Prog.empty (keys (abc z))) (root g) (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q11.run (q19.run i))))⟩) (fun i => roots (q12 (q19.run i))) q30 q31 :);
                                               have q33 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q14 _ h _ q20 q22 q21 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@root._proof_1 z h) _ q33 :);
                                               have q35 := (@Transfer.Prog.models_push q19.stage ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (HFinset (keys (abc z))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1)
                                               (fun ρ => Finset ρ.2) (HFinset (keys (abc z))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys (abc z))) (root g)) (root h) (fun i =>
                                               ⟨⟨PUnit.unit, Alphabet.Key (letters (q2 (q11.run (q19.run i))))⟩, roots (q12 (q19.run i))⟩) (fun i => roots (q20 i)) q32 q34 :); have q36 := (Transfer.tr_eq _ _ (root (g ⊔ h)) _ _ _ q28
                                               (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q35) :); have q39 := (fun (q37 : ShelfModel.Sample) => q0 (q2 (q11.run (q19.run q37))) (q12 (q19.run q37)) (q20 q37) :); (Transfer.doneBase q19.stage _
                                               (Transfer.finish _ _ q36 q39) :) :); (Transfer.discharge _ _ q14 _ _ q18 q41 :) :); (Transfer.discharge _ _ q14 _ _ q10 q42 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q43 :)
                                             exact Transfer.doneClose _ _ q45); clear g h; intro capture g h); ext; simp [roots,or_and_right,exists_or]

variable {a : Target (abc z)}

@[simp] theorem root_see (r : Sensor a) (d x) :
    root {see r d x} = x.support := by (suffices q0 : ∀ (capture : Frame), ∀ {x7 : (letters capture).Target}, ∀ (x8 : (letters capture).Sensor x7), ∀ (x9 : ℝ), ∀ (x10 : Alphabet.Expr (letters capture) x7), @Eq (Finset (Alphabet.Key
                                          (letters capture))) (roots {{ target := x7, sensor := x8, offset := x9, expr := x10 }}) (@DFinsupp.support (Alphabet.Key (letters capture)) (fun k => (letters capture).Coef k.tag x7) _ (fun
                                          (i : Alphabet.Key (letters capture)) => @NegZeroClass.toZero ((letters capture).Coef i.tag x7) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef i.tag x7)
                                          (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef i.tag x7) (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef i.tag x7) (@AddCommGroup.toDivisionAddCommMonoid
                                          ((letters capture).Coef i.tag x7) ((letters capture).group i.tag x7)))))) (fun (i : Alphabet.Key (letters capture)) => fun (x12 : (letters capture).Coef i.tag x7) => @instDecidableNot (@Eq
                                          ((letters capture).Coef i.tag x7) x12 (@OfNat.ofNat ((letters capture).Coef i.tag x7) (nat_lit 0) (@Zero.toOfNat0 ((letters capture).Coef i.tag x7) (@NegZeroClass.toZero
                                          ((letters capture).Coef i.tag x7) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef i.tag x7) (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef i.tag x7)
                                          (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef i.tag x7) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef i.tag x7) ((letters capture).group i.tag x7)))))))))
                                          (@propDecidable (@Eq ((letters capture).Coef i.tag x7) x12 (@OfNat.ofNat ((letters capture).Coef i.tag x7) (nat_lit 0) (@Zero.toOfNat0 ((letters capture).Coef i.tag x7) (@NegZeroClass.toZero
                                          ((letters capture).Coef i.tag x7) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef i.tag x7) (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef i.tag x7)
                                          (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef i.tag x7) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef i.tag x7)
                                          ((letters capture).group i.tag x7))))))))))) x10) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           let q27 := claims (abc z)
                                           let q28 : (Guard (abc z)) := {see r d x}
                                           have q30 := @HFinset.instSingletonEl._proof_1 q27 (see r d x)
                                           have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                             (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                             (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q6 :); have q51 := (fun
                                             (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → (letters (q2 (q8.run i))).Target) (q10 : Rep q8.stage a q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
                                             (abc z) _ (fun i => letters (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                             (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q8))) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets (abc z)) _ a _ q9 q11 q10 :);
                                             have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q12 :); have q50 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → (letters (q2 (q8.run
                                             (q14.run i)))).Sensor (q9 (q14.run i))) (q16 : Rep q14.stage r q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q8.run (q14.run i)))
                                             (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q8) q14) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q19 :); have q21 := (Transfer.Prog.models_push _
                                             (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q8.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ρ.2.Target) (targets (abc z)) _ a _ (fun i => q9 (q14.run i)) q21 (Rep.reidx q10 q14) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q22 :); have q48 := (fun
                                             (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q14.stage d q17) => have q47 := (fun (q24 : Reidx q14.stage) (q25 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q2 (q8.run (q14.run (q24.run i)))))
                                             (q9 (q14.run (q24.run i)))) (q26 : Rep q24.stage x q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q8.run (q14.run (q24.run i))))
                                             (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q24) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q27 _
                                             (fun i => Alphabet.Claim (letters (q2 (q8.run (q14.run (q24.run i)))))) (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                             (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q29))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                             (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q8.run (q14.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q29) :);
                                             have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets (abc z)) _ a _ (fun i => q9 (q14.run (q24.run i))) q32 (Rep.reidx (Rep.reidx q10 q14) q24) :);
                                             have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) (sensors a) _ r _ (fun i => q15 (q24.run i)) q33 (Rep.reidx q16 q24) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                             (fixed ℝ) _ d _ (fun i => q17 (q24.run i)) q34 (Rep.reidx q18 q24) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs a) _ x _ q25 q35 q26 :);
                                             have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 (abc z) a r d x) _ q36 :); have q38 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q27
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q27) (see r d x) (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q8.run (q14.run
                                             (q24.run i)))))⟩) (fun i => { target := q9 (q14.run (q24.run i)), sensor := q15 (q24.run i), offset := q17 (q24.run i), expr := q25 i }) q31 q37 :); have q39 := (Transfer.Prog.models_push _
                                             (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) (HFinset q27) _ q28 _ (fun i => {{ target := q9 (q14.run (q24.run i)), sensor := q15 (q24.run i), offset := q17 (q24.run i), expr := q25 i }}) q29
                                             (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q38) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@root._proof_1 z q28) _ q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@Expr.support._proof_1 (abc z) a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q25 q33 q26) :); have q42 := (Transfer.tr_eq _ _ (root q28) (Expr.support x) _ _ q40 q41 :); have q45 := (fun
                                             (q43 : ShelfModel.Sample) => @q0 (q2 (q8.run (q14.run (q24.run q43)))) (q9 (q14.run (q24.run q43))) (q15 (q24.run q43)) (q17 (q24.run q43)) (q25 q43) :); (Transfer.doneBase q24.stage _
                                             (Transfer.finish _ _ q42 q45) :) :); (Transfer.discharge _ _ (exprs a) _ _ q23 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℝ) q48 :) :); (Transfer.discharge _ _
                                             (sensors a) _ _ q13 q50 :) :); (Transfer.discharge _ _ (targets (abc z)) _ _ q7 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q53 :)
                                           exact Transfer.doneClose _ _ q55); clear a root_see r d x; intro capture a r d x); ext; simp [roots]

theorem support_plug (i) (x : Expr a) :
    (plug i ⋆ₑ x).support ≤ printFoot i x.support := by
  intro j m; rw [printFoot_mem]; exact (x.mem_post i 0).mp m

set_option maxHeartbeats 4000000 in
theorem root_plug (i) (g : Guard (abc z)) :
    root (plug i ▷ g) ≤ printFoot i (root g) := by
  have e := fun a (x : Expr (s := abc z) a) => support_plug i x
  (suffices q0 : ∀ (capture : Frame), ∀ (x6 : Alphabet.Socket (letters capture)), (∀ (a : (letters capture).Target), ∀ (x : Alphabet.Expr (letters capture) a), ∀ ⦃x9 : Alphabet.Key (letters capture)⦄, (@Membership.mem (Alphabet.Key
     (letters capture)) (Finset (Alphabet.Key (letters capture))) _ (@DFinsupp.support (Alphabet.Key (letters capture)) (fun k => (letters capture).Coef k.tag a) _ (fun (x10 : Alphabet.Key (letters capture)) => @NegZeroClass.toZero
     ((letters capture).Coef x10.tag a) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef x10.tag a) (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef x10.tag a) (@SubtractionCommMonoid.toSubtractionMonoid
     ((letters capture).Coef x10.tag a) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef x10.tag a) ((letters capture).group x10.tag a)))))) (fun (x10 : Alphabet.Key (letters capture)) => fun
     (x11 : (letters capture).Coef x10.tag a) => @instDecidableNot (@Eq ((letters capture).Coef x10.tag a) x11 (@OfNat.ofNat ((letters capture).Coef x10.tag a) (nat_lit 0) (@Zero.toOfNat0 ((letters capture).Coef x10.tag a)
     (@NegZeroClass.toZero ((letters capture).Coef x10.tag a) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef x10.tag a) (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef x10.tag a)
     (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef x10.tag a) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef x10.tag a) ((letters capture).group x10.tag a))))))))) (@propDecidable (@Eq
     ((letters capture).Coef x10.tag a) x11 (@OfNat.ofNat ((letters capture).Coef x10.tag a) (nat_lit 0) (@Zero.toOfNat0 ((letters capture).Coef x10.tag a) (@NegZeroClass.toZero ((letters capture).Coef x10.tag a)
     (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef x10.tag a) (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef x10.tag a) (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef x10.tag a)
     (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef x10.tag a) ((letters capture).group x10.tag a))))))))))) (DFunLike.coe (Alphabet.post x6 0 a) x)) x9) → @Membership.mem (Alphabet.Key (letters capture)) (Finset
     (Alphabet.Key (letters capture))) _ (@Finset.image (Alphabet.Key (letters capture)) (Alphabet.Key (letters capture)) _ (Alphabet.Key.rename x6 0) (@DFinsupp.support (Alphabet.Key (letters capture)) (fun k =>
     (letters capture).Coef k.tag a) _ (fun (x11 : Alphabet.Key (letters capture)) => @NegZeroClass.toZero ((letters capture).Coef x11.tag a) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef x11.tag a)
     (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef x11.tag a) (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef x11.tag a) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef x11.tag a)
     ((letters capture).group x11.tag a)))))) (fun (x11 : Alphabet.Key (letters capture)) => fun (x12 : (letters capture).Coef x11.tag a) => @instDecidableNot (@Eq ((letters capture).Coef x11.tag a) x12 (@OfNat.ofNat
     ((letters capture).Coef x11.tag a) (nat_lit 0) (@Zero.toOfNat0 ((letters capture).Coef x11.tag a) (@NegZeroClass.toZero ((letters capture).Coef x11.tag a) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef x11.tag a)
     (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef x11.tag a) (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef x11.tag a) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef x11.tag a)
     ((letters capture).group x11.tag a))))))))) (@propDecidable (@Eq ((letters capture).Coef x11.tag a) x12 (@OfNat.ofNat ((letters capture).Coef x11.tag a) (nat_lit 0) (@Zero.toOfNat0 ((letters capture).Coef x11.tag a)
     (@NegZeroClass.toZero ((letters capture).Coef x11.tag a) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef x11.tag a) (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef x11.tag a)
     (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef x11.tag a) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef x11.tag a) ((letters capture).group x11.tag a))))))))))) x)) x9) → ∀ (g : Finset
     (Alphabet.Claim (letters capture))) ⦃i : Alphabet.Key (letters capture)⦄, i ∈ roots (Alphabet.Op.load (Alphabet.post x6 0) g) → i ∈ Finset.image (Alphabet.Key.rename x6 0) (roots g) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed Alphabet
      let q12 := sockets (abc z)
      let q31 := keys (abc z)
      let q39 := plug i
      let q49 := HFinset q31
      let q65 := Foot z
      let q107 := HFinset (claims (abc z))
      have q159 := fun (q132 : ShelfModel.Stage) => have q157 := (fun (q133 : ShelfModel.Sample → Frame) (q134 : Rep q132 z.f q133) => have q135 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q133
        (@Transfer.Prog.models_empty q132) q134 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q133 i))
        (@Transfer.Prog.models_empty q132) q136 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q31 _
        (fun i => Alphabet.Key (letters (q133 i))) (@Transfer.Prog.models_empty q132) q138 :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q139 :); have q156 := (fun (q141 : Reidx q132)
        (q142 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q133 (q141.run i))))) (q143 : Rep q141.stage (root g) q142) => have q144 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q133
        (q141.run i))) (@Transfer.Prog.models_empty q141.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q141.stage)
        (@Rep.reidx q132 _ _ z.f q133 q134 q141))) :); have q145 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q144 :); have q155 := (fun (q146 : Reidx q141.stage) (q147 : (i : ShelfModel.Sample) → Alphabet.Socket
        (letters (q133 (q141.run (q146.run i))))) (q148 : Rep q146.stage i q147) => have q149 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q133 (q141.run (q146.run i)))
        (@Transfer.Prog.models_empty q146.stage) (Rep.reidx (Rep.reidx q134 q141) q146) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.2)) q12 _ i _ q147 q149 q148 :);
        have q151 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q65 _ (root g) _ (fun i => q142 (q146.run i)) q150 (@Rep.reidx _ q65 _ _ q142 q143 q146) :); have q152 := (Transfer.Prog.models_push _
        (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q31 _ (fun i => Alphabet.Key (letters (q133 (q141.run (q146.run i))))) (@Transfer.Prog.models_empty q146.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q146.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ q149))) :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q152 :);
        have q154 := (@Transfer.Prog.fits q146.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => Finset (Alphabet.Key (letters ρ.1.1.2))) (fun ρ => Finset.image
        (Alphabet.Key.rename ρ.1.2 0) ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q65 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Alphabet.Socket (letters ρ.2)) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) i) (root g)) q65 (fun i => ⟨⟨⟨PUnit.unit, q133 (q141.run (q146.run i))⟩, q147 i⟩, q142
        (q146.run i)⟩) q151 q153 :); (Transfer.doneBase q146.stage _ q154 :) :); (Transfer.discharge _ _ q12 _ _ q145 q155 :) :); (Transfer.discharge _ _ q65 _ _ q140 q156 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q132 (Type 2) Frame) q157 :)
      have q177 := fun (q1 : ShelfModel.Stage) => have q175 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 i))
        (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q7 :); have q174 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (q2 (q9.run i))))
        (q11 : Rep q9.stage i q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6
        (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q9))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q13 :);
        have q96 := (fun (q15 : Target (abc z)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → (letters (q2 (q9.run (q16.run i)))).Target) (q18 : Rep q16.stage q15 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q9) q16) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target)
        (targets (abc z)) _ q15 _ q17 q21 q18 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q22 :); have q94 := (fun (q24 : Expr q15) (q25 : Reidx q16.stage)
        (q26 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q2 (q9.run (q16.run (q25.run i))))) (q17 (q25.run i))) (q27 : Rep q25.stage q24 q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i =>
        letters (q2 (q9.run (q16.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q9) q16) q25))) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q28 :); have q40 := (@Expr.support._proof_1
        (abc z) q15 (Op.act q39 q24) :); have q81 := (fun (q53 : ShelfModel.Stage) => have q79 := (fun (q54 : ShelfModel.Sample → Frame) (q55 : Rep q53 z.f q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ q54 (@Transfer.Prog.models_empty q53) q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i =>
        letters (q54 i)) (@Transfer.Prog.models_empty q53) q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) _ q31 _ (fun i => Alphabet.Key (letters (q54 i))) (@Transfer.Prog.models_empty q53) q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q60 :); have q78 := (fun (q62 : Reidx q53)
        (q63 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q54 (q62.run i))))) (q64 : Rep q62.stage (Expr.support q24) q63) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q54
        (q62.run i))) (@Transfer.Prog.models_empty q62.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q62.stage)
        (@Rep.reidx q53 _ _ z.f q54 q55 q62))) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q66 :); have q77 := (fun (q68 : Reidx q62.stage) (q69 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (q54
        (q62.run (q68.run i))))) (q70 : Rep q68.stage i q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q54 (q62.run (q68.run i))) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx
        (Rep.reidx q55 q62) q68) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.2)) q12 _ i _ q69 q71 q70 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q65 _
        (Expr.support q24) _ (fun i => q63 (q68.run i)) q72 (@Rep.reidx _ q65 _ _ q63 q64 q68) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q31 _ (fun i => Alphabet.Key (letters (q54
        (q62.run (q68.run i))))) (@Transfer.Prog.models_empty q68.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q68.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ q71))) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q74 :); have q76 := (@Transfer.Prog.fits q68.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => Finset (Alphabet.Key (letters ρ.1.1.2))) (fun ρ => Finset.image (Alphabet.Key.rename ρ.1.2 0) ρ.2)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q65 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Socket (letters ρ.2)) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) i) (Expr.support q24)) q65 (fun i => ⟨⟨⟨PUnit.unit, q54 (q62.run (q68.run i))⟩, q69 i⟩, q63 (q68.run i)⟩) q73 q75 :);
        (Transfer.doneBase q68.stage _ q76 :) :); (Transfer.discharge _ _ q12 _ _ q67 q77 :) :); (Transfer.discharge _ _ q65 _ _ q61 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 (Type 2) Frame) q79 :) :);
        have q92 := (fun (q30 : Obj.El q31) (q32 : Reidx q25.stage) (q33 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run (q32.run i))))))) (q34 : Rep q32.stage q30 q33) =>
        have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx
        (Rep.reidx q3 q9) q16) q25) q32)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run (q16.run (q25.run (q32.run i)))))) (@Transfer.Prog.models_empty q32.stage) q35 :);
        have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q31 _ (fun i => Alphabet.Key (letters (q2 (q9.run (q16.run
        (q25.run (q32.run i))))))) (@Transfer.Prog.models_empty q32.stage) q37 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q12 _ i _ (fun i => q10 (q16.run (q25.run (q32.run i)))) q36 (@Rep.reidx _ q12 _ i _
        (@Rep.reidx _ q12 _ i _ (@Rep.reidx _ q12 _ i q10 q11 q16) q25) q32) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q41 (@Transfer.tr_std q32.stage ℝ 0) :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@post._proof_1 (abc z) i 0) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets (abc z)) _ q15 _ (fun i => q17 (q25.run (q32.run i))) q36
        (@Rep.reidx _ _ _ q15 _ (@Rep.reidx _ _ _ q15 q17 q18 q25) q32) :); have q45 := (@Transfer.Prog.models_push q32.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Op ρ.1.2) (ops (abc z)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q6 Transfer.Prog.empty (abc z)) q15) q39 (fun i => ⟨⟨PUnit.unit, letters (q2 (q9.run (q16.run (q25.run
        (q32.run i)))))⟩, q17 (q25.run (q32.run i))⟩) (fun i => Alphabet.post (q10 (q16.run (q25.run (q32.run i)))) 0) q44 q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) (exprs q15) _ q24 _ (fun i =>
        q26 (q32.run i)) q45 (@Rep.reidx _ _ _ q24 q26 q27 q32) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.act._proof_1 (abc z) q15 q39 q24) _ q46 :); have q48 := (@Transfer.Prog.models_push q32.stage
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs q15) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Alphabet) q6 Transfer.Prog.empty (abc z)) q15) (Op.act q39 q24) (fun i => ⟨⟨PUnit.unit, letters (q2 (q9.run (q16.run (q25.run (q32.run i)))))⟩, q17 (q25.run (q32.run i))⟩) (fun i => DFunLike.coe (Alphabet.post (q10 (q16.run (q25.run
        (q32.run i)))) 0 (q17 (q25.run (q32.run i)))) (q26 (q32.run i))) q44 q47 :); have q50 := (@Transfer.Prog.models_push q32.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q49 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1)
        (GermKit.U.standard (Type 1)) Transfer.Prog.empty q31) (Expr.support (Op.act q39 q24)) (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run (q32.run i))))))⟩) (fun (x55 : ShelfModel.Sample) => @DFinsupp.support
        (Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run (q32.run x55))))))) (fun k => (letters (q2 (q9.run (q16.run (q25.run (q32.run x55)))))).Coef k.tag (q17 (q25.run (q32.run x55)))) _ _ (fun (x56 : Alphabet.Key (letters (q2 (q9.run
        (q16.run (q25.run (q32.run x55))))))) => fun (x : (letters (q2 (q9.run (q16.run (q25.run (q32.run x55)))))).Coef x56.tag (q17 (q25.run (q32.run x55)))) => @instDecidableNot (x = 0) (propDecidable (x = 0))) (DFunLike.coe
        (Alphabet.post (q10 (q16.run (q25.run (q32.run x55)))) 0 (q17 (q25.run (q32.run x55)))) (q26 (q32.run x55)))) q38 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q48) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) q31 _ q30 _ q33 q50 q34 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q51 :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q25) q32 :); have q83 := (Transfer.Prog.models_push _
        (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q16.run (q25.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q82 :); have q84 := (Rep.reidx (@Rep.reidx _ q12 _ i _
        (@Rep.reidx _ q12 _ i q10 q11 q16) q25) q32 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.2)) q12 _ i _ (fun i => q10 (q16.run (q25.run (q32.run i)))) q83 q84 :);
        have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@Expr.support._proof_1 (abc z) q15 q24) _ (@Transfer.Prog.models_push _ _ _ _ _ q24 _ _ q44 (@Rep.reidx _ _ _ q24 q26 q27 q32)) :); have q87 := (@Transfer.Prog.models_push q32.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q65 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Socket (letters ρ.2)) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) i) (Expr.support q24) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q16.run (q25.run (q32.run i))))⟩, q10 (q16.run (q25.run (q32.run i)))⟩) (fun
        (x65 : ShelfModel.Sample) => @DFinsupp.support (Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run (q32.run x65))))))) (fun k => (letters (q2 (q9.run (q16.run (q25.run (q32.run x65)))))).Coef k.tag (q17 (q25.run
        (q32.run x65)))) _ _ (fun (x66 : Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run (q32.run x65))))))) => fun (x : (letters (q2 (q9.run (q16.run (q25.run (q32.run x65)))))).Coef x66.tag (q17 (q25.run (q32.run x65)))) =>
        @instDecidableNot (x = 0) (propDecidable (x = 0))) (q26 (q32.run x65))) q85 q86 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q81) _ q87 :); have q89 := (@Transfer.Prog.models_push q32.stage
        ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q49 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q31) (printFoot i (Expr.support q24)) (fun i => ⟨PUnit.unit, Alphabet.Key
        (letters (q2 (q9.run (q16.run (q25.run (q32.run i))))))⟩) (fun (x67 : ShelfModel.Sample) => @Finset.image (Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run (q32.run x67))))))) (Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run
        (q32.run x67))))))) _ (Alphabet.Key.rename (q10 (q16.run (q25.run (q32.run x67)))) 0) (@DFinsupp.support (Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run (q32.run x67))))))) (fun k => (letters (q2 (q9.run (q16.run (q25.run
        (q32.run x67)))))).Coef k.tag (q17 (q25.run (q32.run x67)))) _ _ (fun (x68 : Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run (q32.run x67))))))) => fun (x : (letters (q2 (q9.run (q16.run (q25.run (q32.run x67)))))).Coef x68.tag
        (q17 (q25.run (q32.run x67)))) => @instDecidableNot (x = 0) (propDecidable (x = 0))) (q26 (q32.run x67)))) q38 q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q31 _ q30 _ q33 q89 q34 :);
        have q91 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q90 :); (Transfer.tr_arrow _ _ _ _ q52 q91 :) :); (@Transfer.tr_all q25.stage q31 (fun i => Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run i))))))
        (fun ⦃i_1⦄ => i_1 ∈ Expr.support (Op.act q39 q24) → i_1 ∈ printFoot i (Expr.support q24)) (fun (x42 : ShelfModel.Sample) => fun ⦃x43 : Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run x42)))))⦄ => (@Membership.mem (Alphabet.Key
        (letters (q2 (q9.run (q16.run (q25.run x42)))))) (Finset (Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run x42))))))) _ (@DFinsupp.support (Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run x42)))))) (fun k => (letters (q2
        (q9.run (q16.run (q25.run x42))))).Coef k.tag (q17 (q25.run x42))) _ _ (fun (x44 : Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run x42)))))) => fun (x : (letters (q2 (q9.run (q16.run (q25.run x42))))).Coef x44.tag (q17
        (q25.run x42))) => @instDecidableNot (x = 0) (propDecidable (x = 0))) (DFunLike.coe (Alphabet.post (q10 (q16.run (q25.run x42))) 0 (q17 (q25.run x42))) (q26 x42))) x43) → @Membership.mem (Alphabet.Key (letters (q2 (q9.run (q16.run
        (q25.run x42)))))) (Finset (Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run x42))))))) _ (@Finset.image (Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run x42)))))) (Alphabet.Key (letters (q2 (q9.run (q16.run
        (q25.run x42)))))) _ (Alphabet.Key.rename (q10 (q16.run (q25.run x42))) 0) (@DFinsupp.support (Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run x42)))))) (fun k => (letters (q2 (q9.run (q16.run (q25.run x42))))).Coef k.tag (q17
        (q25.run x42))) _ _ (fun (x45 : Alphabet.Key (letters (q2 (q9.run (q16.run (q25.run x42)))))) => fun (x : (letters (q2 (q9.run (q16.run (q25.run x42))))).Coef x45.tag (q17 (q25.run x42))) => @instDecidableNot (x = 0) (propDecidable
        (x = 0))) (q26 x42))) x43) q29 q92 :) :); (@Transfer.tr_all q16.stage (exprs q15) (fun i => Alphabet.Expr (letters (q2 (q9.run (q16.run i)))) (q17 i)) (fun x => Expr.support (Op.act q39 x) ≤ printFoot i (Expr.support x)) (fun
        (x34 : ShelfModel.Sample) => fun (x : Alphabet.Expr (letters (q2 (q9.run (q16.run x34)))) (q17 x34)) => ∀ ⦃x36 : Alphabet.Key (letters (q2 (q9.run (q16.run x34))))⦄, (@Membership.mem (Alphabet.Key (letters (q2 (q9.run
        (q16.run x34))))) (Finset (Alphabet.Key (letters (q2 (q9.run (q16.run x34)))))) _ (@DFinsupp.support (Alphabet.Key (letters (q2 (q9.run (q16.run x34))))) (fun k => (letters (q2 (q9.run (q16.run x34)))).Coef k.tag (q17 x34)) _ _ (fun
        (x37 : Alphabet.Key (letters (q2 (q9.run (q16.run x34))))) => fun (x38 : (letters (q2 (q9.run (q16.run x34)))).Coef x37.tag (q17 x34)) => @instDecidableNot (x38 = 0) (propDecidable (x38 = 0))) (DFunLike.coe (Alphabet.post (q10
        (q16.run x34)) 0 (q17 x34)) x)) x36) → @Membership.mem (Alphabet.Key (letters (q2 (q9.run (q16.run x34))))) (Finset (Alphabet.Key (letters (q2 (q9.run (q16.run x34)))))) _ (@Finset.image (Alphabet.Key (letters (q2 (q9.run
        (q16.run x34))))) (Alphabet.Key (letters (q2 (q9.run (q16.run x34))))) _ (Alphabet.Key.rename (q10 (q16.run x34)) 0) (@DFinsupp.support (Alphabet.Key (letters (q2 (q9.run (q16.run x34))))) (fun k => (letters (q2 (q9.run
        (q16.run x34)))).Coef k.tag (q17 x34)) _ _ (fun (x38 : Alphabet.Key (letters (q2 (q9.run (q16.run x34))))) => fun (x39 : (letters (q2 (q9.run (q16.run x34)))).Coef x38.tag (q17 x34)) => @instDecidableNot (x39 = 0) (propDecidable
        (x39 = 0))) x)) x36) q23 q94 :) :); have q97 := (@Transfer.tr_all q9.stage (targets (abc z)) (fun i => (letters (q2 (q9.run i))).Target) (fun a => ∀ (x : Expr a), Expr.support (Op.act q39 x) ≤ printFoot i (Expr.support x)) (fun
        (x25 : ShelfModel.Sample) => fun (a : (letters (q2 (q9.run x25))).Target) => ∀ (x : Alphabet.Expr (letters (q2 (q9.run x25))) a), ∀ ⦃x28 : Alphabet.Key (letters (q2 (q9.run x25)))⦄, (@Membership.mem (Alphabet.Key (letters (q2
        (q9.run x25)))) (Finset (Alphabet.Key (letters (q2 (q9.run x25))))) _ (@DFinsupp.support (Alphabet.Key (letters (q2 (q9.run x25)))) (fun k => (letters (q2 (q9.run x25))).Coef k.tag a) _ _ (fun (x29 : Alphabet.Key (letters (q2
        (q9.run x25)))) => fun (x30 : (letters (q2 (q9.run x25))).Coef x29.tag a) => @instDecidableNot (x30 = 0) (propDecidable (x30 = 0))) (DFunLike.coe (Alphabet.post (q10 x25) 0 a) x)) x28) → @Membership.mem (Alphabet.Key (letters (q2
        (q9.run x25)))) (Finset (Alphabet.Key (letters (q2 (q9.run x25))))) _ (@Finset.image (Alphabet.Key (letters (q2 (q9.run x25)))) (Alphabet.Key (letters (q2 (q9.run x25)))) _ (Alphabet.Key.rename (q10 x25) 0) (@DFinsupp.support
        (Alphabet.Key (letters (q2 (q9.run x25)))) (fun k => (letters (q2 (q9.run x25))).Coef k.tag a) _ _ (fun (x30 : Alphabet.Key (letters (q2 (q9.run x25)))) => fun (x31 : (letters (q2 (q9.run x25))).Coef x30.tag a) => @instDecidableNot
        (x31 = 0) (propDecidable (x31 = 0))) x)) x28) q14 q96 :); have q173 := (fun (q98 : Reidx q9.stage) (q99 : ∀ (x27 : ShelfModel.Sample), ∀ (a : (letters (q2 (q9.run (q98.run x27)))).Target), ∀ (x : Alphabet.Expr (letters (q2 (q9.run
        (q98.run x27)))) a), ∀ ⦃x30 : Alphabet.Key (letters (q2 (q9.run (q98.run x27))))⦄, (@Membership.mem (Alphabet.Key (letters (q2 (q9.run (q98.run x27))))) (Finset (Alphabet.Key (letters (q2 (q9.run (q98.run x27)))))) _
        (@DFinsupp.support (Alphabet.Key (letters (q2 (q9.run (q98.run x27))))) (fun k => (letters (q2 (q9.run (q98.run x27)))).Coef k.tag a) _ _ (fun (x31 : Alphabet.Key (letters (q2 (q9.run (q98.run x27))))) => fun (x32 : (letters (q2
        (q9.run (q98.run x27)))).Coef x31.tag a) => @instDecidableNot (x32 = 0) (propDecidable (x32 = 0))) (DFunLike.coe (Alphabet.post (q10 (q98.run x27)) 0 a) x)) x30) → @Membership.mem (Alphabet.Key (letters (q2 (q9.run (q98.run x27)))))
        (Finset (Alphabet.Key (letters (q2 (q9.run (q98.run x27)))))) _ (@Finset.image (Alphabet.Key (letters (q2 (q9.run (q98.run x27))))) (Alphabet.Key (letters (q2 (q9.run (q98.run x27))))) _ (Alphabet.Key.rename (q10 (q98.run x27)) 0)
        (@DFinsupp.support (Alphabet.Key (letters (q2 (q9.run (q98.run x27))))) (fun k => (letters (q2 (q9.run (q98.run x27)))).Coef k.tag a) _ _ (fun (x32 : Alphabet.Key (letters (q2 (q9.run (q98.run x27))))) => fun (x33 : (letters (q2
        (q9.run (q98.run x27)))).Coef x32.tag a) => @instDecidableNot (x33 = 0) (propDecidable (x33 = 0))) x)) x30) => have q100 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run (q98.run i))))
        (@Transfer.Prog.models_empty q98.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q98.stage) (@Rep.reidx _ _ _ z.f _
        (Rep.reidx q3 q9) q98))) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims (abc z)) _
        (fun i => Alphabet.Claim (letters (q2 (q9.run (q98.run i))))) (@Transfer.Prog.models_empty q98.stage) q101 :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q102 :); have q172 := (fun (q104 : Reidx q98.stage)
        (q105 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q9.run (q98.run (q104.run i))))))) (q106 : Rep q104.stage g q105) => have q108 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i =>
        q2 (q9.run (q98.run (q104.run i)))) (@Transfer.Prog.models_empty q104.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q98) q104) :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q108 :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run (q98.run (q104.run i))))) (@Transfer.Prog.models_empty q104.stage) q109 :); have q111 := (Transfer.Prog.rep_readType _
        (fun ρ => Alphabet.Key ρ.2) _ _ q110 :); have q167 := (fun (q112 : Obj.El q31) (q113 : Reidx q104.stage) (q114 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2 (q9.run (q98.run (q104.run (q113.run i)))))))
        (q115 : Rep q113.stage q112 q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run (q98.run (q104.run (q113.run i)))))) (@Transfer.Prog.models_empty q113.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q113.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q9) q98) q104) q113))) :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q31 _ (fun i =>
        Alphabet.Key (letters (q2 (q9.run (q98.run (q104.run (q113.run i))))))) (@Transfer.Prog.models_empty q113.stage) q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q12 _ i _ (fun i => q10 (q98.run
        (q104.run (q113.run i)))) q116 (@Rep.reidx _ q12 _ i _ (@Rep.reidx _ q12 _ i _ (@Rep.reidx _ q12 _ i q10 q11 q98) q104) q113) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q119
        (@Transfer.tr_std q113.stage ℝ 0) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@post._proof_1 (abc z) i 0) _ q120 :); have q122 := (@Transfer.Prog.models_push q113.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2)
        (ops (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q6 Transfer.Prog.empty (abc z)) q39 (fun i => ⟨PUnit.unit, letters (q2 (q9.run (q98.run (q104.run (q113.run i)))))⟩) (fun i => Alphabet.post (q10 (q98.run (q104.run
        (q113.run i)))) 0) q116 q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q107 _ g _ (fun i => q105 (q113.run i)) q122 (@Rep.reidx _ q107 _ g q105 q106 q113) :);
        have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.load._proof_1 (abc z) q39 g) _ q123 :); have q125 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q98) q104) q113 :); have q126 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q98.run (q104.run (q113.run i))))) (@Transfer.Prog.models_empty q113.stage) q125 :); have q127 := (@Transfer.Prog.models_push q113.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Finset
        (Alphabet.Claim (letters ρ.2))) q107 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Op.load q39 g) (fun i => ⟨PUnit.unit, q2 (q9.run (q98.run (q104.run (q113.run i))))⟩) (fun i =>
        Alphabet.Op.load (Alphabet.post (q10 (q98.run (q104.run (q113.run i)))) 0) (q105 (q113.run i))) q126 q124 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@root._proof_1 z (Op.load q39 g)) _ q127 :);
        have q129 := (@Transfer.Prog.models_push q113.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q49 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q31) (root (Op.load q39 g))
        (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q9.run (q98.run (q104.run (q113.run i))))))⟩) (fun i => roots (Alphabet.Op.load (Alphabet.post (q10 (q98.run (q104.run (q113.run i)))) 0) (q105 (q113.run i)))) q118 q128 :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q31 _ q112 _ q114 q129 q115 :); have q131 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q130 :); have q160 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Socket (letters ρ.2)) q12 _ i _ (fun i => q10 (q98.run (q104.run (q113.run i)))) q126 (@Rep.reidx _ q12 _ i _ (@Rep.reidx _ q12 _ i _ (@Rep.reidx _ q12 _ i q10 q11 q98) q104) q113) :);
        have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@root._proof_1 z g) _ (@Transfer.Prog.models_push _ _ _ q107 _ g _ _ q126 (@Rep.reidx _ q107 _ g q105 q106 q113)) :); have q162 := (@Transfer.Prog.models_push q113.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q65 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Socket (letters ρ.2)) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) i) (root g) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q98.run (q104.run (q113.run i))))⟩, q10 (q98.run (q104.run (q113.run i)))⟩) (fun i => roots (q105
        (q113.run i))) q160 q161 :); have q163 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q159) _ q162 :); have q164 := (@Transfer.Prog.models_push q113.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q49
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q31) (printFoot i (root g)) (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q9.run (q98.run (q104.run (q113.run i))))))⟩) (fun i =>
        Finset.image (Alphabet.Key.rename (q10 (q98.run (q104.run (q113.run i)))) 0) (roots (q105 (q113.run i)))) q118 q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q31 _ q112 _ q114 q164 q115 :);
        have q166 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q165 :); (Transfer.tr_arrow _ _ _ _ q131 q166 :) :); have q168 := (Transfer.tr_all q31 _ (fun ⦃i_1⦄ => i_1 ∈ root (Op.load q39 g) → i_1 ∈ printFoot i (root g))
        (fun i ⦃i_1⦄ => i_1 ∈ roots (Alphabet.Op.load (Alphabet.post (q10 (q98.run (q104.run i))) 0) (q105 i)) → i_1 ∈ Finset.image (Alphabet.Key.rename (q10 (q98.run (q104.run i))) 0) (roots (q105 i))) q111 q167 :); have q170 := (fun
        (q169 : ShelfModel.Sample) => q0 _ _ (q99 (q104.run q169)) (q105 q169) :); (Transfer.doneBase q104.stage _ (Transfer.finish _ _ q168 q170) :) :); (Transfer.discharge _ _ q107 _ _ q103 q172 :) :);
        (Transfer.dischargeProof _ _ _ e _ q97 q173 :) :); (Transfer.discharge _ _ q12 _ _ q8 q174 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q175 :)
      exact Transfer.doneClose _ _ q177); clear i g e; intro capture i e g)
  intro j m; obtain ⟨_,h,t⟩ := Finset.mem_biUnion.mp m
  obtain ⟨c,k,rfl⟩ := Finset.mem_image.mp h
  change j ∈ (Alphabet.post i 0 _ c.expr).support at t
  have r := @e c.target c.expr j (by simpa using t)
  obtain ⟨u,d,rfl⟩ := Finset.mem_image.mp r
  exact Finset.mem_image.mpr ⟨u,Finset.mem_biUnion.mpr ⟨c,k,by simpa using d⟩,rfl⟩

namespace Firing

variable {ω : Oracle.Eye} {v : Mode z} {x y : Bed z} {p : Firing x} {s t : Foot z}

theorem Free.down (h : p.Free ω v s) (l : t ≤ s) : p.Free ω v t := by
  refine ⟨h.mirror,h.ok,fun q k => ?_⟩
  obtain ⟨f,hf,r⟩ := h.lifts q k
  exact ⟨f,hf,by (suffices qqq0 : ∀ (capture : Frame) {s : Finset (Alphabet.Key (letters capture))} {y x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {p : Assign x} (f : Slab.Hom y x)
                    (q : Assign y), (∀ j ∈ s, Assign.pre p f j = q j) → ∀ {t : Finset (Alphabet.Key (letters capture))}, (∀ ⦃i : Alphabet.Key (letters capture)⦄, i ∈ t → i ∈ s) → ∀ j ∈ t, Assign.pre p f j = q j from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qqi1
                     let qq4 := fixed Frame
                     let qq9 := keys (abc z)
                     let qq18 := beds z
                     let qq46 := HFinset qq9
                     have qq124 := fun (qq1 : ShelfModel.Stage) => have qq122 := (fun (qq2 : ShelfModel.Sample → Frame) (qq3 : Rep qq1 z.f qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ qq2
                       (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq5 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i =>
                       letters (qq2 i)) (@Transfer.Prog.models_empty qq1) qq6 :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq7 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                       (GermKit.U.standard (Type 1)) _ qq9 _ (fun i => Alphabet.Key (letters (qq2 i))) (@Transfer.Prog.models_empty qq1) qq8 :); have qq11 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq10 :);
                       have qq121 := (fun (qq12 : Reidx qq1) (qq13 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (qq2 (qq12.run i))))) (qq14 : Rep qq12.stage s qq13) => have qq119 := (fun (qq15 : Reidx qq12.stage)
                       (qq16 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq2 (qq12.run (qq15.run i))).C))) (qq17 : Rep qq15.stage qqi1 qq16) => have qq19 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _
                       (fun i => qq2 (qq12.run (qq15.run i))) (@Transfer.Prog.models_empty qq15.stage) (Rep.reidx (Rep.reidx qq3 qq12) qq15) :); have qq20 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym
                       (Catalog.tokens ρ.2.C))) _ _ qq19 :); have qq118 := (fun (qq21 : Reidx qq15.stage) (qq22 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq2 (qq12.run (qq15.run (qq21.run i)))).C)))
                       (qq23 : Rep qq21.stage x qq22) => have qq24 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq12) qq15) qq21 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq12.run (qq15.run
                       (qq21.run i)))) (@Transfer.Prog.models_empty qq21.stage) qq24 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq18 _ x _ qq22 qq25 qq23 :);
                       have qq27 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq26 :); have qq116 := (fun (qq28 : Reidx qq21.stage) (qq29 : (i : ShelfModel.Sample) → Assign (qq22 (qq28.run i)))
                       (qq30 : Rep qq28.stage p qq29) => have qq31 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq12.run (qq15.run (qq21.run (qq28.run i))))) (@Transfer.Prog.models_empty qq28.stage)
                       (Rep.reidx qq24 qq28) :); have qq32 := (Rep.reidx (@Rep.reidx _ qq18 _ qqi1 qq16 qq17 qq21) qq28 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq18 _ qqi1 _
                       (fun i => qq16 (qq21.run (qq28.run i))) qq31 qq32 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq18 _ x _ (fun i => qq22 (qq28.run i)) qq33
                       (Rep.reidx qq23 qq28) :); have qq35 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ qq34 :); have qq114 := (fun (qq36 : Reidx qq28.stage) (qq37 : (i : ShelfModel.Sample) → Slab.Hom (qq16 (qq21.run
                       (qq28.run (qq36.run i)))) (qq22 (qq28.run (qq36.run i)))) (qq38 : Rep qq36.stage f qq37) => have qq39 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq12.run (qq15.run (qq21.run (qq28.run
                       (qq36.run i)))))) (@Transfer.Prog.models_empty qq36.stage) (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq24 qq28) qq36) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                       (Catalog.tokens ρ.2.C))) qq18 _ qqi1 _ (fun i => qq16 (qq21.run (qq28.run (qq36.run i)))) qq39 (Rep.reidx qq32 qq36) :); have qq41 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq40 :);
                       have qq45 := (Rep.reidx (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s qq13 qq14 qq15) qq21) qq28) qq36 :); have qq112 := (fun (qq42 : Reidx qq36.stage) (qq43 : (i : ShelfModel.Sample) → Assign (qq16
                       (qq21.run (qq28.run (qq36.run (qq42.run i)))))) (qq44 : Rep qq42.stage q qq43) => have qq47 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq12.run (qq15.run (qq21.run (qq28.run (qq36.run
                       (qq42.run i))))))) (@Transfer.Prog.models_empty qq42.stage) (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq24 qq28) qq36) qq42) :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => Finset
                       (Alphabet.Key (letters ρ.2))) qq46 _ s _ (fun i => qq13 (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run i)))))) qq47 (Rep.reidx qq45 qq42) :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                       (Catalog.tokens ρ.1.2.C))) qq18 _ qqi1 _ (fun i => qq16 (qq21.run (qq28.run (qq36.run (qq42.run i))))) qq48 (@Rep.reidx _ qq18 _ qqi1 _ (Rep.reidx qq32 qq36) qq42) :); have qq50 := (Transfer.Prog.models_push _
                       (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq18 _ x _ (fun i => qq22 (qq28.run (qq36.run (qq42.run i)))) qq47 (@Rep.reidx _ qq18 _ x _ (@Rep.reidx _ qq18 _ x _ (Rep.reidx qq23 qq28) qq36) qq42) :);
                       have qq51 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq18 _ qqi1 _ (fun i => qq16 (qq21.run (qq28.run (qq36.run (qq42.run i))))) qq50 (Rep.reidx
                       (Rep.reidx qq32 qq36) qq42) :); have qq52 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.1.2) (firings x) _ p _ (fun i => qq29 (qq36.run (qq42.run i))) qq51 (Rep.reidx (Rep.reidx qq30 qq36) qq42) :);
                       have qq53 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links qqi1 x) _ f _ (fun i => qq37 (qq42.run i)) qq52 (@Rep.reidx _ _ _ f qq37 qq38 qq42) :); have qq54 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@pre._proof_1 z x qqi1 p f) _ qq53 :); have qq55 := (@Transfer.Prog.models_push qq42.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
                       (fun ρ => Assign ρ.2) (firings qqi1) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq18 (Transfer.Prog.push
                       ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) qq46 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) s) qqi1) (pre p f) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq12.run
                       (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run i))))))⟩, qq13 (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run i)))))⟩, qq16 (qq21.run (qq28.run (qq36.run (qq42.run i))))⟩) (fun i => Assign.pre (qq29 (qq36.run
                       (qq42.run i))) (qq37 (qq42.run i))) qq49 qq54 :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.1.2) (firings qqi1) _ q _ qq43 qq55 qq44 :); have qq57 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                       ∀ j ∈ ρ.1.1.1.2, ρ.1.2 j = ρ.2 j) _ _ qq56 :); have qq111 := (fun (qq58 : Reidx qq42.stage) (qq59 : ∀ (i : ShelfModel.Sample), ∀ j ∈ qq13 (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run i)))))), Assign.pre
                       (qq29 (qq36.run (qq42.run (qq58.run i)))) (qq37 (qq42.run (qq58.run i))) j = qq43 (qq58.run i) j) => have qq60 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq12.run (qq15.run (qq21.run
                       (qq28.run (qq36.run (qq42.run (qq58.run i)))))))) (@Transfer.Prog.models_empty qq58.stage) (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq24 qq28) qq36) qq42) qq58) :);
                       have qq61 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq60 :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (qq2 (qq12.run (qq15.run
                       (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run i))))))))) (@Transfer.Prog.models_empty qq58.stage) qq61 :); have qq63 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq62 :);
                       have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq9 _ (fun i => Alphabet.Key (letters (qq2 (qq12.run (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run i))))))))))
                       (@Transfer.Prog.models_empty qq58.stage) qq63 :); have qq65 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq64 :); have qq110 := (fun (qq66 : Reidx qq58.stage) (qq67 : (i : ShelfModel.Sample) → Finset
                       (Alphabet.Key (letters (qq2 (qq12.run (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run (qq66.run i)))))))))))) (qq68 : Rep qq66.stage t qq67) => have qq69 := (Rep.reidx (@Rep.reidx _ qq4 _ z.f _
                       (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq24 qq28) qq36) qq42) qq58) qq66 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq12.run (qq15.run (qq21.run
                       (qq28.run (qq36.run (qq42.run (qq58.run (qq66.run i))))))))) (@Transfer.Prog.models_empty qq66.stage) qq69 :); have qq71 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq70 :);
                       have qq72 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (qq2 (qq12.run (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run (qq66.run i))))))))))
                       (@Transfer.Prog.models_empty qq66.stage) qq71 :); have qq73 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq72 :); have qq87 := (fun (qq74 : Obj.El qq9) (qq75 : Reidx qq66.stage)
                       (qq76 : (i : ShelfModel.Sample) → Alphabet.Key (letters (qq2 (qq12.run (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run (qq66.run (qq75.run i)))))))))))) (qq77 : Rep qq75.stage qq74 qq76) =>
                       have qq78 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (qq2 (qq12.run (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run (qq66.run (qq75.run i)))))))))))
                       (@Transfer.Prog.models_empty qq75.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq75.stage)
                       (@Rep.reidx _ qq4 _ z.f _ qq69 qq75))) :); have qq79 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq78 :); have qq80 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
                       (Type 1)) _ qq9 _ (fun i => Alphabet.Key (letters (qq2 (qq12.run (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run (qq66.run (qq75.run i)))))))))))) (@Transfer.Prog.models_empty qq75.stage) qq79 :);
                       have qq81 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq46 _ t _ (fun i => qq67 (qq75.run i)) qq80 (@Rep.reidx _ _ _ t qq67 qq68 qq75) :); have qq82 := (Transfer.Prog.models_push _ (fun ρ =>
                       ρ.1.2) qq9 _ qq74 _ qq76 qq81 qq77 :); have qq83 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq82 :); have qq84 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq46 _ s _ (fun i => qq13 (qq15.run
                       (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run (qq66.run (qq75.run i))))))))) qq80 (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx qq45 qq42) qq58) qq66) qq75) :);
                       have qq85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) qq9 _ qq74 _ qq76 qq84 qq77 :); have qq86 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq85 :); (Transfer.tr_arrow _ _ _ _ qq83 qq86 :) :);
                       have qq88 := (Transfer.tr_all qq9 _ (fun ⦃i⦄ => i ∈ t → i ∈ s) (fun i ⦃i_1⦄ => i_1 ∈ qq67 i → i_1 ∈ qq13 (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run (qq66.run i)))))))) qq73 qq87 :);
                       have qq95 := (Rep.reidx (@Rep.reidx _ qq18 _ x _ (@Rep.reidx _ qq18 _ x _ (@Rep.reidx _ qq18 _ x _ (Rep.reidx qq23 qq28) qq36) qq42) qq58) qq66 :); have qq109 := (fun (qq89 : Reidx qq66.stage)
                       (qq90 : ∀ (i : ShelfModel.Sample) ⦃i_1 : Alphabet.Key (letters (qq2 (qq12.run (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run (qq66.run (qq89.run i)))))))))))⦄, i_1 ∈ qq67 (qq89.run i) → i_1 ∈ qq13
                       (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run (qq66.run (qq89.run i))))))))) => have qq91 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq12.run (qq15.run (qq21.run
                       (qq28.run (qq36.run (qq42.run (qq58.run (qq66.run (qq89.run i)))))))))) (@Transfer.Prog.models_empty qq89.stage) (@Rep.reidx _ qq4 _ z.f _ qq69 qq89) :); have qq92 := (Transfer.Prog.models_push _ (fun ρ => Finset
                       (Alphabet.Key (letters ρ.2))) qq46 _ t _ (fun i => qq67 (qq89.run i)) qq91 (Rep.reidx qq68 qq89) :); have qq93 := (Rep.reidx (@Rep.reidx _ qq18 _ qqi1 _ (@Rep.reidx _ qq18 _ qqi1 _ (Rep.reidx
                       (Rep.reidx qq32 qq36) qq42) qq58) qq66) qq89 :); have qq94 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq18 _ qqi1 _ (fun i => qq16 (qq21.run (qq28.run (qq36.run (qq42.run
                       (qq58.run (qq66.run (qq89.run i)))))))) qq92 qq93 :); have qq96 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq18 _ x _ (fun i => qq22 (qq28.run (qq36.run (qq42.run (qq58.run
                       (qq66.run (qq89.run i))))))) qq91 (Rep.reidx qq95 qq89) :); have qq97 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq18 _ qqi1 _ (fun i => qq16 (qq21.run (qq28.run (qq36.run
                       (qq42.run (qq58.run (qq66.run (qq89.run i)))))))) qq96 qq93 :); have qq98 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.1.2) (firings x) _ p _ (fun i => qq29 (qq36.run (qq42.run (qq58.run (qq66.run
                       (qq89.run i)))))) qq97 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx qq30 qq36) qq42) qq58) qq66) qq89) :); have qq99 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
                       (@Rep.reidx _ _ _ f qq37 qq38 qq42) qq58) qq66) qq89 :); have qq100 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links qqi1 x) _ f _ (fun i => qq37 (qq42.run (qq58.run (qq66.run
                       (qq89.run i))))) qq98 qq99 :); have qq101 := (Transfer.Prog.rep_read _ _ _ _ _ (@pre._proof_1 z x qqi1 p f) _ qq100 :); have qq102 := (@Transfer.Prog.models_push qq89.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset
                       (Alphabet.Key (letters ρ.2))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.2) (firings qqi1) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ =>
                       Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq18 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) qq46 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       Frame) qq4 Transfer.Prog.empty z.f) t) qqi1) (pre p f) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq12.run (qq15.run (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run (qq66.run (qq89.run i)))))))))⟩, qq67 (qq89.run i)⟩, qq16
                       (qq21.run (qq28.run (qq36.run (qq42.run (qq58.run (qq66.run (qq89.run i)))))))⟩) (fun i => Assign.pre (qq29 (qq36.run (qq42.run (qq58.run (qq66.run (qq89.run i)))))) (qq37 (qq42.run (qq58.run (qq66.run
                       (qq89.run i)))))) qq94 qq101 :); have qq103 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.1.2) (firings qqi1) _ q _ (fun i => qq43 (qq58.run (qq66.run (qq89.run i)))) qq102 (@Rep.reidx _ _ _ q _
                       (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq43 qq44 qq58) qq66) qq89) :); have qq104 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ j ∈ ρ.1.1.1.2, ρ.1.2 j = ρ.2 j) _ _ qq103 :); have qq107 := (fun
                       (qq105 : ShelfModel.Sample) => qqq0 _ _ _ (qq59 (qq66.run (qq89.run qq105))) (qq90 qq105) :); have qq108 := (Transfer.finish (Agree t (pre p f) q) _ qq104 qq107 :); (Transfer.doneBase qq89.stage _ qq108 :) :);
                       (Transfer.dischargeProof _ _ _ l _ qq88 qq109 :) :); (Transfer.discharge _ _ (Foot z) _ _ qq65 qq110 :) :); (Transfer.dischargeProof _ _ _ r _ qq57 qq111 :) :); (Transfer.discharge _ _
                       (firings qqi1) _ _ qq41 qq112 :) :); (Transfer.discharge _ _ (links qqi1 x) _ _ qq35 qq114 :) :); (Transfer.discharge _ _ (firings x) _ _ qq27 qq116 :) :); (Transfer.discharge _ _ qq18 _ _ qq20 qq118 :) :);
                       (Transfer.discharge _ _ qq18 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 qq4 _ z.f qq2 qq3 qq12))) qq119 :) :);
                       (Transfer.discharge _ _ (Foot z) _ _ qq11 qq121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Frame) qq122 :)
                     exact Transfer.doneClose _ _ qq124); rename_i qqc0; clear x p s t down h l qqc0 q k f hf r; intro capture s _ x p f q r t l); exact fun j m => r j (l m)⟩

variable (i : Socket (abc z))

def inside (p : Firing x) : Firing x := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Assign (delta% ρ.2)) × Alphabet.Socket (letters (delta% (delta% (delta% ρ.1).1).2)))
  (fun ρ => Assign (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Assign.inner (delta% (delta% ρ.1).2) (delta% ρ.2) 0) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Assign
  (delta% ρ.2)) (fun ρ => Alphabet.Socket (letters (delta% (delta% (delta% ρ.1).1).2))) (sockets (abc z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Assign
  (delta% ρ.2)) (firings x) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
  (delta% z.2)) x) p) i) (firings x) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab
                                               (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                               (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q5 q7 q6 :);
                                               have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q8 :); have q28 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Assign (q5 (q10.run i)))
                                               (q12 : Rep q10.stage p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage)
                                               (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
                                               (abc z) _ (fun i => letters (q2 (q4.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q15 :);
                                               have q26 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (q2 (q4.run (q10.run (q17.run i)))))) (q19 : Rep q17.stage i q18) =>
                                               have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx
                                               (Rep.reidx q3 q4) q10) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q5 (q10.run (q17.run i))) q20
                                               (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q5 q6 q10) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _ (fun i => q11 (q17.run i)) q21
                                               (Rep.reidx q12 q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) (sockets (abc z)) _ i _ q18 q22 q19 :); have q24 := (Transfer.Prog.rep_readType _
                                               (fun ρ => Assign ρ.2) _ _ q21 :); have q25 := (@Transfer.Prog.fits q17.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                               (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Alphabet.Socket (letters ρ.1.1.2)) (fun ρ => Assign ρ.1.1.2) (fun ρ => Assign.inner ρ.1.2 ρ.2 0) (Transfer.Prog.push
                                               ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) (sockets (abc z)) (Transfer.Prog.push
                                               ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings x) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
                                               (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) p) i) (firings x) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run
                                               (q17.run i)))⟩, q5 (q10.run (q17.run i))⟩, q11 (q17.run i)⟩, q18 i⟩) q23 q24 :); (Transfer.doneBase q17.stage _ q25 :) :); (Transfer.discharge _ _ (sockets (abc z)) _ _ q16 q26 :) :);
                                               (Transfer.discharge _ _ (firings x) _ _ q9 q28 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                               (@Transfer.Prog.models_empty q1) q3)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q31 :)
                                             exact Transfer.doneClose _ _ q33))
def outside (p : Firing x) : Firing x := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Assign (delta% ρ.2)) × Alphabet.Socket (letters
  (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Assign (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Assign.outer (delta% (delta% ρ.1).2) (delta% ρ.2) 0) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
  (Catalog.tokens (delta% ρ.2).C))) × Assign (delta% ρ.2)) (fun ρ => Alphabet.Socket (letters (delta% (delta% (delta% ρ.1).1).2))) (sockets (abc z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens
  (delta% ρ.2).C))) (fun ρ => Assign (delta% ρ.2)) (firings x) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty (delta% z.2)) x) p) i) (firings x) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab
                                                (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                                (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q5 q7 q6 :);
                                                have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q8 :); have q28 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Assign (q5 (q10.run i)))
                                                (q12 : Rep q10.stage p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage)
                                                (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
                                                (abc z) _ (fun i => letters (q2 (q4.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q15 :);
                                                have q26 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (q2 (q4.run (q10.run (q17.run i)))))) (q19 : Rep q17.stage i q18) =>
                                                have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx
                                                (Rep.reidx q3 q4) q10) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q5 (q10.run (q17.run i))) q20
                                                (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q5 q6 q10) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _ (fun i => q11 (q17.run i)) q21
                                                (Rep.reidx q12 q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) (sockets (abc z)) _ i _ q18 q22 q19 :); have q24 := (Transfer.Prog.rep_readType _
                                                (fun ρ => Assign ρ.2) _ _ q21 :); have q25 := (@Transfer.Prog.fits q17.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                                (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Alphabet.Socket (letters ρ.1.1.2)) (fun ρ => Assign ρ.1.1.2) (fun ρ => Assign.outer ρ.1.2 ρ.2 0) (Transfer.Prog.push
                                                ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) (sockets (abc z)) (Transfer.Prog.push
                                                ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings x) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
                                                (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) p) i) (firings x) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run
                                                (q17.run i)))⟩, q5 (q10.run (q17.run i))⟩, q11 (q17.run i)⟩, q18 i⟩) q23 q24 :); (Transfer.doneBase q17.stage _ q25 :) :); (Transfer.discharge _ _ (sockets (abc z)) _ _ q16 q26 :) :);
                                                (Transfer.discharge _ _ (firings x) _ _ q9 q28 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                (@Transfer.Prog.models_empty q1) q3)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q31 :)
                                              exact Transfer.doneClose _ _ q33))

theorem Ok.inside (h : p.Ok ω v) : (p.inside i).Ok ω v := by
  have e : p.inside i = p.cross (Socket.id _) i 0 := by
    (suffices q0 : ∀ (capture : Frame) {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {p : Assign x} (i : Alphabet.Socket (letters capture)), Assign.inner p i 0 = Assign.outer (Assign.inner p i 0) (Function.Embedding.refl
       (Alphabet.Store (letters capture))) 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q20 := sockets (abc z)
        have q51 := fun (q21 : ShelfModel.Stage) => have q49 := (fun (q22 : ShelfModel.Sample → Frame) (q23 : Rep q21 z.f q22) => have q47 := (fun (q24 : Reidx q21) (q25 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q22
          (q24.run i)).C))) (q26 : Rep q24.stage x q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q22 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q23 q24) :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q25 q27 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q28 :); have q46 := (fun
          (q30 : Reidx q24.stage) (q31 : (i : ShelfModel.Sample) → Assign (q25 (q30.run i))) (q32 : Rep q30.stage p q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q22
          (q24.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q30.stage)
          (@Rep.reidx _ _ _ z.f _ (Rep.reidx q23 q24) q30))) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q33 :); have q45 := (fun (q35 : Reidx q30.stage) (q36 : (i : ShelfModel.Sample) → Alphabet.Socket
          (letters (q22 (q24.run (q30.run (q35.run i)))))) (q37 : Rep q35.stage i q36) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q24) q30) q35 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
          (fun i => q22 (q24.run (q30.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q25 (q30.run
          (q35.run i))) q39 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q25 q26 q30) q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _ (fun i => q31 (q35.run i)) q40 (Rep.reidx q32 q35) :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) q20 _ i _ q36 q41 q37 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q40 :); have q44 := (@Transfer.Prog.fits q35.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Alphabet.Socket (letters ρ.1.1.2)) (fun ρ => Assign ρ.1.1.2) (fun ρ => Assign.inner ρ.1.2 ρ.2 0) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) q20 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings x) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) x) p) i) (firings x) (fun i => ⟨⟨⟨⟨PUnit.unit, q22 (q24.run (q30.run (q35.run i)))⟩, q25 (q30.run (q35.run i))⟩, q31 (q35.run i)⟩, q36 i⟩) q42 q43 :);
          (Transfer.doneBase q35.stage _ q44 :) :); (Transfer.discharge _ _ q20 _ _ q34 q45 :) :); (Transfer.discharge _ _ (firings x) _ _ q29 q46 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q21 _ _ _ _
          (@Transfer.Prog.models_push q21 (PUnit.{1}) _ _ _ z.f _ q22 (@Transfer.Prog.models_empty q21) q23)) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Frame) q49 :)
        have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q68 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2
          (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q8 :); have q67 := (fun
          (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Assign (q5 (q10.run i))) (q12 : Rep q10.stage p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
          (abc z) _ (fun i => letters (q2 (q4.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q15 :); have q66 := (fun (q17 : Reidx q10.stage)
          (q18 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (q2 (q4.run (q10.run (q17.run i)))))) (q19 : Rep q17.stage i q18) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
          (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _
          (fun i => q5 (q10.run (q17.run i))) q52 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q5 q6 q10) q17) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _ (fun i => q11 (q17.run i)) q53
          (Rep.reidx q12 q17) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) q20 _ i _ q18 q54 q19 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q55 :);
          have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Socket.id._proof_1 (abc z)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (abc._proof_1 z) _ q52)) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q55 (@Transfer.tr_std q17.stage ℝ 0) :); have q59 := (@Transfer.Prog.models_push q17.stage
          ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Alphabet.Socket (letters ρ.1.1.2)) × ℝ) (fun ρ => Alphabet.Socket (letters ρ.1.1.1.1.2)) q20 (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Alphabet.Socket (letters ρ.1.1.2)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab
          (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) q20 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings x)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) p) i) 0) (Socket.id (abc z))
          (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩, q5 (q10.run (q17.run i))⟩, q11 (q17.run i)⟩, q18 i⟩, 0⟩) (fun i => Function.Embedding.refl (Alphabet.Store (letters (q2 (q4.run (q10.run (q17.run i))))))) q58 q57 :);
          have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@cross._proof_1 z x p (Socket.id (abc z)) i 0) _ q59 :); have q61 := (Transfer.tr_eq _ _ (Firing.inside i p) (Firing.cross p (Socket.id (abc z)) i 0) _ _ q56 q60 :); have q64 := (fun
          (q62 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q17.run q62)))) (q5 (q10.run (q17.run q62))) (q11 (q17.run q62)) (q18 q62) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q61 q64) :) :);
          (Transfer.discharge _ _ q20 _ _ q16 q66 :) :); (Transfer.discharge _ _ (firings x) _ _ q9 q67 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q70 :)
        exact Transfer.doneClose _ _ q72); clear x p i inside h; intro capture x p i); funext j
    have e := Assign.outer_rename (p.inner i 0) (.refl _) 0 j
    unfold Alphabet.Key.rename at e; rw [add_zero] at e; exact e.symm
  rw [e]; exact h.cross _ _ z.G.mod_zero le_rfl

theorem Ok.outside (h : p.Ok ω v) : (p.outside i).Ok ω v := by
  have e : p.outside i = p.cross i (Socket.id _) 0 := by
    (suffices q0 : ∀ (capture : Frame) {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {p : Assign x} (i : Alphabet.Socket (letters capture)), Assign.outer p i 0 = Assign.outer (Assign.inner p (Function.Embedding.refl (Alphabet.Store
       (letters capture))) 0) i 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q20 := sockets (abc z)
        have q51 := fun (q21 : ShelfModel.Stage) => have q49 := (fun (q22 : ShelfModel.Sample → Frame) (q23 : Rep q21 z.f q22) => have q47 := (fun (q24 : Reidx q21) (q25 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q22
          (q24.run i)).C))) (q26 : Rep q24.stage x q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q22 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q23 q24) :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q25 q27 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q28 :); have q46 := (fun
          (q30 : Reidx q24.stage) (q31 : (i : ShelfModel.Sample) → Assign (q25 (q30.run i))) (q32 : Rep q30.stage p q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q22
          (q24.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q30.stage)
          (@Rep.reidx _ _ _ z.f _ (Rep.reidx q23 q24) q30))) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q33 :); have q45 := (fun (q35 : Reidx q30.stage) (q36 : (i : ShelfModel.Sample) → Alphabet.Socket
          (letters (q22 (q24.run (q30.run (q35.run i)))))) (q37 : Rep q35.stage i q36) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q24) q30) q35 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
          (fun i => q22 (q24.run (q30.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q25 (q30.run
          (q35.run i))) q39 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q25 q26 q30) q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _ (fun i => q31 (q35.run i)) q40 (Rep.reidx q32 q35) :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) q20 _ i _ q36 q41 q37 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q40 :); have q44 := (@Transfer.Prog.fits q35.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Alphabet.Socket (letters ρ.1.1.2)) (fun ρ => Assign ρ.1.1.2) (fun ρ => Assign.outer ρ.1.2 ρ.2 0) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) q20 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings x) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) x) p) i) (firings x) (fun i => ⟨⟨⟨⟨PUnit.unit, q22 (q24.run (q30.run (q35.run i)))⟩, q25 (q30.run (q35.run i))⟩, q31 (q35.run i)⟩, q36 i⟩) q42 q43 :);
          (Transfer.doneBase q35.stage _ q44 :) :); (Transfer.discharge _ _ q20 _ _ q34 q45 :) :); (Transfer.discharge _ _ (firings x) _ _ q29 q46 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q21 _ _ _ _
          (@Transfer.Prog.models_push q21 (PUnit.{1}) _ _ _ z.f _ q22 (@Transfer.Prog.models_empty q21) q23)) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Frame) q49 :)
        have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q69 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2
          (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q8 :); have q68 := (fun
          (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Assign (q5 (q10.run i))) (q12 : Rep q10.stage p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
          (abc z) _ (fun i => letters (q2 (q4.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q15 :); have q67 := (fun (q17 : Reidx q10.stage)
          (q18 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (q2 (q4.run (q10.run (q17.run i)))))) (q19 : Rep q17.stage i q18) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
          (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _
          (fun i => q5 (q10.run (q17.run i))) q52 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q5 q6 q10) q17) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _ (fun i => q11 (q17.run i)) q53
          (Rep.reidx q12 q17) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) q20 _ i _ q18 q54 q19 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q55 :);
          have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Socket.id._proof_1 (abc z)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (abc._proof_1 z) _ q52)) :); have q58 := (@Transfer.Prog.models_push q17.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) q20
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings x) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C)))
          (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) p) (Socket.id (abc z)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩, q5 (q10.run (q17.run i))⟩, q11 (q17.run i)⟩)
          (fun i => Function.Embedding.refl (Alphabet.Store (letters (q2 (q4.run (q10.run (q17.run i))))))) q54 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q58
          (@Transfer.tr_std q17.stage ℝ 0) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.1.1.1.1.2)) q20 _ i _ q18 q59 q19 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@cross._proof_1 z x p i
          (Socket.id (abc z)) 0) _ q60 :); have q62 := (Transfer.tr_eq _ _ (Firing.outside i p) (Firing.cross p i (Socket.id (abc z)) 0) _ _ q56 q61 :); have q65 := (fun (q63 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q17.run q63))))
          (q5 (q10.run (q17.run q63))) (q11 (q17.run q63)) (q18 q63) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q62 q65) :) :); (Transfer.discharge _ _ q20 _ _ q16 q67 :) :); (Transfer.discharge _ _
          (firings x) _ _ q9 q68 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q69 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q71 :)
        exact Transfer.doneClose _ _ q73); clear x p i outside h; intro capture x p i); congr 1
    funext j; unfold Assign.inner Alphabet.Key.rename; rw [add_zero]; rfl
  rw [e]; exact h.cross _ _ z.G.mod_zero le_rfl

set_option maxHeartbeats 4000000 in
theorem Free.outside (h : p.Free ω v s) : (p.outside i).Free ω v (printFoot i s) := by
  refine ⟨h.mirror,h.ok.outside _, fun q k => ?_⟩
  obtain ⟨f,hf,r⟩ := h.lifts _ (k.inside i)
  refine ⟨f,hf,?_⟩
  (suffices qqq0 : ∀ (capture : Frame) {s : Finset (Alphabet.Key (letters capture))} {y x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {p : Assign x} (f : Slab.Hom y x) (q : Assign y) (i : Alphabet.Socket
     (letters capture)), (∀ j ∈ s, Assign.pre p f j = Assign.inner q i 0 j) → ∀ j ∈ Finset.image (Alphabet.Key.rename i 0) s, Assign.pre (Assign.outer p i 0) f j = q j from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1
      let qq4 := fixed Frame
      let qq7 := fixed Alphabet
      let qq10 := keys (abc z)
      let qq19 := beds z
      let qq32 := firings x
      let qq47 := firings qqi1
      let qq54 := sockets (abc z)
      have qq95 := fun (qq65 : ShelfModel.Stage) => have qq93 := (fun (qq66 : ShelfModel.Sample → Frame) (qq67 : Rep qq65 z.f qq66) => have qq91 := (fun (qq68 : Reidx qq65) (qq69 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens
        (qq66 (qq68.run i)).C))) (qq70 : Rep qq68.stage qqi1 qq69) => have qq71 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq66 (qq68.run i)) (@Transfer.Prog.models_empty qq68.stage) (Rep.reidx qq67 qq68) :);
        have qq72 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq19 _ qqi1 _ qq69 qq71 qq70 :); have qq73 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq72 :); have qq90 := (fun
        (qq74 : Reidx qq68.stage) (qq75 : (i : ShelfModel.Sample) → Assign (qq69 (qq74.run i))) (qq76 : Rep qq74.stage q qq75) => have qq77 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq66
        (qq68.run (qq74.run i)))) (@Transfer.Prog.models_empty qq74.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq74.stage)
        (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq67 qq68) qq74))) :); have qq78 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ qq77 :); have qq89 := (fun (qq79 : Reidx qq74.stage)
        (qq80 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (qq66 (qq68.run (qq74.run (qq79.run i)))))) (qq81 : Rep qq79.stage i qq80) => have qq82 := (Rep.reidx (Rep.reidx (Rep.reidx qq67 qq68) qq74) qq79 :);
        have qq83 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq66 (qq68.run (qq74.run (qq79.run i)))) (@Transfer.Prog.models_empty qq79.stage) qq82 :); have qq84 := (Transfer.Prog.models_push _ (fun ρ => Slab
        (Catalog.Sym (Catalog.tokens ρ.2.C))) qq19 _ qqi1 _ (fun i => qq69 (qq74.run (qq79.run i))) qq83 (@Rep.reidx _ qq19 _ qqi1 _ (@Rep.reidx _ qq19 _ qqi1 qq69 qq70 qq74) qq79) :); have qq85 := (Transfer.Prog.models_push _ (fun ρ =>
        Assign ρ.2) qq47 _ q _ (fun i => qq75 (qq79.run i)) qq84 (Rep.reidx qq76 qq79) :); have qq86 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) qq54 _ i _ qq80 qq85 qq81 :);
        have qq87 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq84 :); have qq88 := (@Transfer.Prog.fits qq79.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
        (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Alphabet.Socket (letters ρ.1.1.2)) (fun ρ => Assign ρ.1.1.2) (fun ρ => Assign.inner ρ.1.2 ρ.2 0) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
        (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) qq54 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) qq47 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq19 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) qqi1) q) i) qq47 (fun i => ⟨⟨⟨⟨PUnit.unit, qq66 (qq68.run (qq74.run
        (qq79.run i)))⟩, qq69 (qq74.run (qq79.run i))⟩, qq75 (qq79.run i)⟩, qq80 i⟩) qq86 qq87 :); (Transfer.doneBase qq79.stage _ qq88 :) :); (Transfer.discharge _ _ qq54 _ _ qq78 qq89 :) :);
        (Transfer.discharge _ _ qq47 _ _ qq73 qq90 :) :); (Transfer.discharge _ _ qq19 _ _ (@Transfer.Prog.rep_readType qq65 _ _ _ _ (@Transfer.Prog.models_push qq65 (PUnit.{1}) _ qq4 _ z.f _ qq66
        (@Transfer.Prog.models_empty qq65) qq67)) qq91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq65 (Type 2) Frame) qq93 :)
      have qq133 := fun (qq106 : ShelfModel.Stage) => have qq131 := (fun (qq107 : ShelfModel.Sample → Frame) (qq108 : Rep qq106 z.f qq107) => have qq109 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ qq107
        (@Transfer.Prog.models_empty qq106) qq108 :); have qq110 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq109 :); have qq111 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq107 i))
        (@Transfer.Prog.models_empty qq106) qq110 :); have qq112 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq111 :); have qq113 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq10 _
        (fun i => Alphabet.Key (letters (qq107 i))) (@Transfer.Prog.models_empty qq106) qq112 :); have qq114 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq113 :); have qq130 := (fun (qq115 : Reidx qq106)
        (qq116 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (qq107 (qq115.run i))))) (qq117 : Rep qq115.stage s qq116) => have qq118 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq107
        (qq115.run i))) (@Transfer.Prog.models_empty qq115.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq115.stage)
        (@Rep.reidx qq106 qq4 _ z.f qq107 qq108 qq115))) :); have qq119 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ qq118 :); have qq129 := (fun (qq120 : Reidx qq115.stage)
        (qq121 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (qq107 (qq115.run (qq120.run i))))) (qq122 : Rep qq120.stage i qq121) => have qq123 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq107 (qq115.run
        (qq120.run i))) (@Transfer.Prog.models_empty qq120.stage) (Rep.reidx (Rep.reidx qq108 qq115) qq120) :); have qq124 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.2)) qq54 _ i _ qq121 qq123 qq122 :);
        have qq125 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (Foot z) _ s _ (fun i => qq116 (qq120.run i)) qq124 (@Rep.reidx _ _ _ s qq116 qq117 qq120) :); have qq126 := (Transfer.Prog.models_push _
        (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq10 _ (fun i => Alphabet.Key (letters (qq107 (qq115.run (qq120.run i))))) (@Transfer.Prog.models_empty qq120.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq7 _ _ _ _ (@Transfer.Prog.models_empty qq120.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ qq123))) :); have qq127 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ qq126 :); have qq128 := (@Transfer.Prog.fits qq120.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => Finset (Alphabet.Key
        (letters ρ.1.1.2))) (fun ρ => Finset.image (Alphabet.Key.rename ρ.1.2 0) ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Socket (letters ρ.2)) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (Foot z)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Socket (letters ρ.2)) qq54 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) i) s) (Foot z) (fun i => ⟨⟨⟨PUnit.unit, qq107 (qq115.run
        (qq120.run i))⟩, qq121 i⟩, qq116 (qq120.run i)⟩) qq125 qq127 :); (Transfer.doneBase qq120.stage _ qq128 :) :); (Transfer.discharge _ _ qq54 _ _ qq119 qq129 :) :); (Transfer.discharge _ _ (Foot z) _ _ qq114 qq130 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq106 (Type 2) Frame) qq131 :)
      have qq170 := fun (qq140 : ShelfModel.Stage) => have qq168 := (fun (qq141 : ShelfModel.Sample → Frame) (qq142 : Rep qq140 z.f qq141) => have qq166 := (fun (qq143 : Reidx qq140) (qq144 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
        (Catalog.tokens (qq141 (qq143.run i)).C))) (qq145 : Rep qq143.stage x qq144) => have qq146 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq141 (qq143.run i)) (@Transfer.Prog.models_empty qq143.stage)
        (Rep.reidx qq142 qq143) :); have qq147 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq19 _ x _ qq144 qq146 qq145 :); have qq148 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Assign ρ.2) _ _ qq147 :); have qq165 := (fun (qq149 : Reidx qq143.stage) (qq150 : (i : ShelfModel.Sample) → Assign (qq144 (qq149.run i))) (qq151 : Rep qq149.stage p qq150) => have qq152 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) qq7 _ (abc z) _ (fun i => letters (qq141 (qq143.run (qq149.run i)))) (@Transfer.Prog.models_empty qq149.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq149.stage) (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq142 qq143) qq149))) :); have qq153 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ qq152 :);
        have qq164 := (fun (qq154 : Reidx qq149.stage) (qq155 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (qq141 (qq143.run (qq149.run (qq154.run i)))))) (qq156 : Rep qq154.stage i qq155) => have qq157 := (Rep.reidx (Rep.reidx
        (Rep.reidx qq142 qq143) qq149) qq154 :); have qq158 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq141 (qq143.run (qq149.run (qq154.run i)))) (@Transfer.Prog.models_empty qq154.stage) qq157 :);
        have qq159 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq19 _ x _ (fun i => qq144 (qq149.run (qq154.run i))) qq158 (@Rep.reidx _ qq19 _ x _
        (@Rep.reidx _ qq19 _ x qq144 qq145 qq149) qq154) :); have qq160 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) qq32 _ p _ (fun i => qq150 (qq154.run i)) qq159 (Rep.reidx qq151 qq154) :);
        have qq161 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) qq54 _ i _ qq155 qq160 qq156 :); have qq162 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq159 :);
        have qq163 := (@Transfer.Prog.fits qq154.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) × Alphabet.Socket (letters ρ.1.1.2)) (fun ρ => Assign ρ.1.1.2) (fun ρ =>
        Assign.outer ρ.1.2 ρ.2 0) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) qq54 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) qq32 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq19
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) x) p) i) qq32 (fun i => ⟨⟨⟨⟨PUnit.unit, qq141 (qq143.run (qq149.run (qq154.run i)))⟩, qq144 (qq149.run (qq154.run i))⟩, qq150
        (qq154.run i)⟩, qq155 i⟩) qq161 qq162 :); (Transfer.doneBase qq154.stage _ qq163 :) :); (Transfer.discharge _ _ qq54 _ _ qq153 qq164 :) :); (Transfer.discharge _ _ qq32 _ _ qq148 qq165 :) :); (Transfer.discharge _ _ qq19 _ _
        (@Transfer.Prog.rep_readType qq140 _ _ _ _ (@Transfer.Prog.models_push qq140 (PUnit.{1}) _ qq4 _ z.f _ qq141 (@Transfer.Prog.models_empty qq140) qq142)) qq166 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq140 (Type 2) Frame) qq168 :)
      have qq196 := fun (qq1 : ShelfModel.Stage) => have qq194 := (fun (qq2 : ShelfModel.Sample → Frame) (qq3 : Rep qq1 z.f qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ qq2
        (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq5 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq2 i))
        (@Transfer.Prog.models_empty qq1) qq6 :); have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq8 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq10 _ (fun i =>
        Alphabet.Key (letters (qq2 i))) (@Transfer.Prog.models_empty qq1) qq9 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq11 :); have qq193 := (fun (qq13 : Reidx qq1) (qq14 : (i : ShelfModel.Sample) → Finset
        (Alphabet.Key (letters (qq2 (qq13.run i))))) (qq15 : Rep qq13.stage s qq14) => have qq191 := (fun (qq16 : Reidx qq13.stage) (qq17 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq2 (qq13.run (qq16.run i))).C)))
        (qq18 : Rep qq16.stage qqi1 qq17) => have qq20 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq16.run i))) (@Transfer.Prog.models_empty qq16.stage) (Rep.reidx (Rep.reidx qq3 qq13) qq16) :);
        have qq21 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ qq20 :); have qq190 := (fun (qq22 : Reidx qq16.stage) (qq23 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq2
        (qq13.run (qq16.run (qq22.run i)))).C))) (qq24 : Rep qq22.stage x qq23) => have qq25 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq13) qq16) qq22 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2
        (qq13.run (qq16.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage) qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq19 _ x _ qq23 qq26 qq24 :);
        have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq27 :); have qq189 := (fun (qq29 : Reidx qq22.stage) (qq30 : (i : ShelfModel.Sample) → Assign (qq23 (qq29.run i))) (qq31 : Rep qq29.stage p qq30) =>
        have qq33 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq16.run (qq22.run (qq29.run i))))) (@Transfer.Prog.models_empty qq29.stage) (Rep.reidx qq25 qq29) :); have qq34 := (Rep.reidx
        (@Rep.reidx _ qq19 _ qqi1 qq17 qq18 qq22) qq29 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq19 _ qqi1 _ (fun i => qq17 (qq22.run (qq29.run i))) qq33 qq34 :);
        have qq36 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq19 _ x _ (fun i => qq23 (qq29.run i)) qq35 (Rep.reidx qq24 qq29) :); have qq37 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Slab.Hom ρ.1.2 ρ.2) _ _ qq36 :); have qq187 := (fun (qq38 : Reidx qq29.stage) (qq39 : (i : ShelfModel.Sample) → Slab.Hom (qq17 (qq22.run (qq29.run (qq38.run i)))) (qq23 (qq29.run (qq38.run i)))) (qq40 : Rep qq38.stage f qq39) =>
        have qq41 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq16.run (qq22.run (qq29.run (qq38.run i)))))) (@Transfer.Prog.models_empty qq38.stage) (@Rep.reidx _ qq4 _ z.f _
        (Rep.reidx qq25 qq29) qq38) :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq19 _ qqi1 _ (fun i => qq17 (qq22.run (qq29.run (qq38.run i)))) qq41 (Rep.reidx qq34 qq38) :);
        have qq43 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq42 :); have qq56 := (Rep.reidx (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s qq14 qq15 qq16) qq22) qq29) qq38 :); have qq186 := (fun
        (qq44 : Reidx qq38.stage) (qq45 : (i : ShelfModel.Sample) → Assign (qq17 (qq22.run (qq29.run (qq38.run (qq44.run i)))))) (qq46 : Rep qq44.stage q qq45) => have qq48 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq44.stage) (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq25 qq29) qq38) qq44)) :); have qq49 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq2 (qq13.run (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run i)))))))) (@Transfer.Prog.models_empty qq44.stage) qq48 :); have qq50 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Socket ρ.2) _ _ qq49 :); have qq185 := (fun (qq51 : Reidx qq44.stage) (qq52 : (i : ShelfModel.Sample) → Alphabet.Socket (letters (qq2 (qq13.run (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run i))))))))))
        (qq53 : Rep qq51.stage i qq52) => have qq55 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run i))))))))
        (@Transfer.Prog.models_empty qq51.stage) (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq25 qq29) qq38) qq44) qq51) :); have qq57 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Alphabet.Key (letters ρ.2))) (HFinset qq10) _ s _ (fun i => qq14 (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run i))))))) qq55 (Rep.reidx (Rep.reidx qq56 qq44) qq51) :); have qq58 := (Transfer.Prog.models_push _
        (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq19 _ qqi1 _ (fun i => qq17 (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run i)))))) qq57 (@Rep.reidx _ qq19 _ qqi1 _ (@Rep.reidx _ qq19 _ qqi1 _
        (Rep.reidx qq34 qq38) qq44) qq51) :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq19 _ x _ (fun i => qq23 (qq29.run (qq38.run (qq44.run (qq51.run i))))) qq55
        (@Rep.reidx _ qq19 _ x _ (@Rep.reidx _ qq19 _ x _ (@Rep.reidx _ qq19 _ x _ (Rep.reidx qq24 qq29) qq38) qq44) qq51) :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq19 _ qqi1 _
        (fun i => qq17 (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run i)))))) qq59 (@Rep.reidx _ qq19 _ qqi1 _ (@Rep.reidx _ qq19 _ qqi1 _ (Rep.reidx qq34 qq38) qq44) qq51) :); have qq61 := (Transfer.Prog.models_push _ (fun ρ =>
        Assign ρ.1.2) qq32 _ p _ (fun i => qq30 (qq38.run (qq44.run (qq51.run i)))) qq60 (@Rep.reidx _ qq32 _ p _ (@Rep.reidx _ qq32 _ p _ (@Rep.reidx _ qq32 _ p qq30 qq31 qq38) qq44) qq51) :); have qq62 := (Transfer.Prog.models_push _
        (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links qqi1 x) _ f _ (fun i => qq39 (qq44.run (qq51.run i))) qq61 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f qq39 qq40 qq44) qq51) :); have qq63 := (Transfer.Prog.rep_read _ _ _ _ _
        (@pre._proof_1 z x qqi1 p f) _ qq62 :); have qq64 := (@Transfer.Prog.models_push qq51.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ =>
        Assign ρ.2) qq47 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq19 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset
        (Alphabet.Key (letters ρ.2))) (HFinset qq10) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) s) qqi1) (pre p f) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq13.run (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run
        (qq51.run i)))))))⟩, qq14 (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run i))))))⟩, qq17 (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run i)))))⟩) (fun i => Assign.pre (qq30 (qq38.run (qq44.run (qq51.run i)))) (qq39
        (qq44.run (qq51.run i)))) qq58 qq63 :); have qq96 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq19 _ qqi1 _ (fun i => qq17 (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run i)))))) qq55
        (@Rep.reidx _ qq19 _ qqi1 _ (@Rep.reidx _ qq19 _ qqi1 _ (Rep.reidx qq34 qq38) qq44) qq51) :); have qq97 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) qq47 _ q _ (fun i => qq45 (qq51.run i)) qq96 (Rep.reidx qq46 qq51) :);
        have qq98 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) qq54 _ i _ qq52 qq97 qq53 :); have qq99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq95) _ qq98 :);
        have qq100 := (@Transfer.Prog.models_push qq51.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Assign ρ.2) (fun ρ => Assign ρ.1.2) qq47
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.2) qq47 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Finset
        (Alphabet.Key (letters ρ.2))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq19 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (HFinset qq10)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) s) qqi1) (pre p f)) (inside i q) (fun i => ⟨⟨⟨⟨PUnit.unit, qq2 (qq13.run (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run i)))))))⟩, qq14
        (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run i))))))⟩, qq17 (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run i)))))⟩, Assign.pre (qq30 (qq38.run (qq44.run (qq51.run i)))) (qq39 (qq44.run (qq51.run i)))⟩) (fun i =>
        Assign.inner (qq45 (qq51.run i)) (qq52 i) 0) qq64 qq99 :); have qq101 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ j ∈ ρ.1.1.1.2, ρ.1.2 j = ρ.2 j) _ _ qq100 :); have qq184 := (fun (qq102 : Reidx qq51.stage)
        (qq103 : ∀ (i : ShelfModel.Sample), ∀ j ∈ qq14 (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run (qq102.run i))))))), Assign.pre (qq30 (qq38.run (qq44.run (qq51.run (qq102.run i))))) (qq39 (qq44.run (qq51.run
        (qq102.run i)))) j = Assign.inner (qq45 (qq51.run (qq102.run i))) (qq52 (qq102.run i)) 0 j) => have qq104 := (Rep.reidx (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _
        (Rep.reidx qq25 qq29) qq38) qq44) qq51) qq102 :); have qq105 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq13.run (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run (qq102.run i)))))))))
        (@Transfer.Prog.models_empty qq102.stage) qq104 :); have qq134 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq133) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ _ _ qq54 _ i _ _ qq105
        (@Rep.reidx _ qq54 _ i qq52 qq53 qq102)) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx qq56 qq44) qq51) qq102)) :); have qq135 := (@Transfer.Prog.models_push qq102.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key
        (letters ρ.2))) (HFinset qq10) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) (printFoot i s) (fun i => ⟨PUnit.unit, qq2 (qq13.run (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run
        (qq102.run i))))))))⟩) (fun i => Finset.image (Alphabet.Key.rename (qq52 (qq102.run i)) 0) (qq14 (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run (qq102.run i))))))))) qq105 qq134 :);
        have qq136 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq19 _ qqi1 _ (fun i => qq17 (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run (qq102.run i))))))) qq135 (@Rep.reidx _ qq19 _ qqi1 _
        (@Rep.reidx _ qq19 _ qqi1 _ (@Rep.reidx _ qq19 _ qqi1 _ (Rep.reidx qq34 qq38) qq44) qq51) qq102) :); have qq137 := (Rep.reidx (@Rep.reidx _ qq19 _ x _ (@Rep.reidx _ qq19 _ x _ (@Rep.reidx _ qq19 _ x _
        (Rep.reidx qq24 qq29) qq38) qq44) qq51) qq102 :); have qq138 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq19 _ x _ (fun i => qq23 (qq29.run (qq38.run (qq44.run (qq51.run
        (qq102.run i)))))) qq105 qq137 :); have qq139 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq19 _ qqi1 _ (fun i => qq17 (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run
        (qq102.run i))))))) qq138 (@Rep.reidx _ qq19 _ qqi1 _ (@Rep.reidx _ qq19 _ qqi1 _ (@Rep.reidx _ qq19 _ qqi1 _ (Rep.reidx qq34 qq38) qq44) qq51) qq102) :); have qq171 := (Rep.reidx (@Rep.reidx _ qq32 _ p _ (@Rep.reidx _ qq32 _ p _
        (@Rep.reidx _ qq32 _ p qq30 qq31 qq38) qq44) qq51) qq102 :); have qq172 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) qq32 _ p _ (fun i => qq30 (qq38.run (qq44.run (qq51.run (qq102.run i))))) qq138 qq171 :);
        have qq173 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket (letters ρ.1.1.2)) qq54 _ i _ (fun i => qq52 (qq102.run i)) qq172 (@Rep.reidx _ qq54 _ i qq52 qq53 qq102) :); have qq174 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ qq170) _ qq173 :); have qq175 := (@Transfer.Prog.models_push qq102.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
        (fun ρ => Assign ρ.1.2) qq32 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq19 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
        (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq19 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) x) qqi1) (Firing.outside i p) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq13.run (qq16.run (qq22.run (qq29.run
        (qq38.run (qq44.run (qq51.run (qq102.run i))))))))⟩, qq23 (qq29.run (qq38.run (qq44.run (qq51.run (qq102.run i)))))⟩, qq17 (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run (qq102.run i))))))⟩) (fun i => Assign.outer (qq30 (qq38.run
        (qq44.run (qq51.run (qq102.run i))))) (qq52 (qq102.run i)) 0) qq139 qq174 :); have qq176 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links qqi1 x) _ f _ (fun i => qq39 (qq44.run (qq51.run
        (qq102.run i)))) qq175 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f qq39 qq40 qq44) qq51) qq102) :); have qq177 := (Transfer.Prog.rep_read _ _ _ _ _ (@pre._proof_1 z x qqi1 (Firing.outside i p) f) _ qq176 :);
        have qq178 := (@Transfer.Prog.models_push qq102.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.2) qq47 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq19 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2)))
        (HFinset qq10) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) (printFoot i s)) qqi1) (pre (Firing.outside i p) f) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq13.run (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run
        (qq51.run (qq102.run i))))))))⟩, Finset.image (Alphabet.Key.rename (qq52 (qq102.run i)) 0) (qq14 (qq16.run (qq22.run (qq29.run (qq38.run (qq44.run (qq51.run (qq102.run i))))))))⟩, qq17 (qq22.run (qq29.run (qq38.run (qq44.run
        (qq51.run (qq102.run i))))))⟩) (fun i => Assign.pre (Assign.outer (qq30 (qq38.run (qq44.run (qq51.run (qq102.run i))))) (qq52 (qq102.run i)) 0) (qq39 (qq44.run (qq51.run (qq102.run i))))) qq136 qq177 :);
        have qq179 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.1.2) qq47 _ q _ (fun i => qq45 (qq51.run (qq102.run i))) qq178 (@Rep.reidx _ qq47 _ q _ (Rep.reidx qq46 qq51) qq102) :); have qq180 := (Transfer.Prog.tr_readProp _
        (fun ρ => ∀ j ∈ ρ.1.1.1.2, ρ.1.2 j = ρ.2 j) _ _ qq179 :); have qq182 := (fun (qq181 : ShelfModel.Sample) => qqq0 _ _ _ _ (qq103 qq181) :); have qq183 := (Transfer.finish (Agree (printFoot i s) (pre
        (Firing.outside i p) f) q) _ qq180 qq182 :); (Transfer.doneBase qq102.stage _ qq183 :) :); (Transfer.dischargeProof _ _ _ r _ qq101 qq184 :) :); (Transfer.discharge _ _ qq54 _ _ qq50 qq185 :) :);
        (Transfer.discharge _ _ qq47 _ _ qq43 qq186 :) :); (Transfer.discharge _ _ (links qqi1 x) _ _ qq37 qq187 :) :); (Transfer.discharge _ _ qq32 _ _ qq28 qq189 :) :); (Transfer.discharge _ _ qq19 _ _ qq21 qq190 :) :);
        (Transfer.discharge _ _ qq19 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 qq4 _ z.f qq2 qq3 qq13))) qq191 :) :);
        (Transfer.discharge _ _ (Foot z) _ _ qq12 qq193 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Frame) qq194 :)
      exact Transfer.doneClose _ _ qq196); rename_i qqc0; clear x p s i outside h qqc0 q k f hf r; intro capture s _ x p f q i r); intro j m
  obtain ⟨j,n,rfl⟩ := Finset.mem_image.mp m
  simp only [Assign.pre,Assign.outer_rename]
  exact r j n

def stitch (j) (p : Firing x) (q : Firing y) :=
  join i.range (p.outside i) (q.outside j)

/-- Combine assignments free on footprints, apart socket relocations. -/
theorem Free.stitch {q : Firing y} (h : p.Free ω v s) (k : q.Free ω v t)
    {i j} (a : i.Apart j) :
    (stitch i j p q).Free ω v (printFoot i s ⊔ printFoot j t) := by
  refine (h.outside _).join _ (k.outside _) (fun u m => ?_)
  rcases mem_sup.mp m with l|l
  · exact ⟨fun _ => l,fun n => (n (printFoot_range i l)).elim⟩
  · have e := a.symm (printFoot_range j l)
    exact ⟨fun n => ((show u.store ∉ i.range from by simpa using e) n).elim,fun _ => l⟩
