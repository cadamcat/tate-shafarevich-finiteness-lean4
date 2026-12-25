-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Capacity
public import OAI.NumberTheory.EllipticRank.Engine.Regions

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

variable {s : AlphabetH} {I : NSA.Obj.{0}}

/-- Partition memory into channels (for hyperfinite nonempty index). -/
def channel (s : AlphabetH) (i : I) : Socket s := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × Type) × (delta% ρ.2)) (fun ρ => Alphabet.Socket (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Alphabet.channel
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × Type) (fun ρ => (delta% ρ.2)) I (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Type)
  (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) I) i) (sockets s) (by
                                                      (set_option backward.isDefEq.respectTransparency false in
                                                       have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q15 := (fun (q4 : ShelfModel.Sample → Type)
                                                         (q5 : Rep q1 I q4) => have q14 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → q4 (q6.run i)) (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                         (GermKit.U.standard Type) _ I _ (fun i => q4 (q6.run i)) q9 (Rep.reidx q5 q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ q7 q10 q8 :);
                                                         have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q9 :); have q13 := (@Transfer.Prog.fits q6.stage ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × Type) × ρ.2)
                                                         (fun ρ => Alphabet.Socket ρ.1.1.2) (fun ρ => Alphabet.channel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × Type) (fun ρ => ρ.2) I (Transfer.Prog.push
                                                         ((_ : PUnit.{1}) × Alphabet) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) I) i) (sockets s)
                                                         (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run i)⟩, q4 (q6.run i)⟩, q7 i⟩) q11 q12 :); (Transfer.doneBase q6.stage _ q13 :) :); (Transfer.discharge _ _ _ _ _ q5 q14 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q17 :)
                                                       exact Transfer.doneClose _ _ q19))

theorem channel_apart [h : HFinite I] {i j : I} (n : i ≠ j) :
    (channel s i).Apart (channel s j) := by
  (suffices q0 : ∀ {I : Type} [h : Finite I] {i j : I}, ¬i = j → ∀ {s : Alphabet} ⦃i_1 : Alphabet.Store s⦄, i_1 ∈ Set.range (DFunLike.coe (Alphabet.channel s I i)) → i_1 ∈ (Set.range (DFunLike.coe (Alphabet.channel s I j)))ᶜ from (by
      set_option backward.isDefEq.respectTransparency false in
      have q41 := fun (q23 : ShelfModel.Stage) => have q39 := (fun (q24 : ShelfModel.Sample → Alphabet) (q25 : Rep q23 s q24) => have q37 := (fun (q26 : ShelfModel.Sample → Type) (q27 : Rep q23 I q26) => have q36 := (fun (q28 : Reidx q23)
        (q29 : (i : ShelfModel.Sample) → q26 (q28.run i)) (q30 : Rep q28.stage i q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q24 (q28.run i)) (@Transfer.Prog.models_empty q28.stage)
        (Rep.reidx q25 q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q26 (q28.run i)) q31 (Rep.reidx q27 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2) I _ i _ q29 q32 q30 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q31 :); have q35 := (@Transfer.Prog.fits q28.stage ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × Type) × ρ.2) (fun ρ =>
        Alphabet.Socket ρ.1.1.2) (fun ρ => Alphabet.channel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × Type) (fun ρ => ρ.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) I) i) (sockets s) (fun i => ⟨⟨⟨PUnit.unit, q24 (q28.run i)⟩, q26 (q28.run i)⟩, q29 i⟩) q33 q34 :);
        (Transfer.doneBase q28.stage _ q35 :) :); (Transfer.discharge _ _ _ _ _ q27 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q37 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 2) Alphabet) q39 :)
      let q50 := channel s j
      have q69 := fun (q51 : ShelfModel.Stage) => have q67 := (fun (q52 : ShelfModel.Sample → Alphabet) (q53 : Rep q51 s q52) => have q65 := (fun (q54 : ShelfModel.Sample → Type) (q55 : Rep q51 I q54) => have q64 := (fun (q56 : Reidx q51)
        (q57 : (i : ShelfModel.Sample) → q54 (q56.run i)) (q58 : Rep q56.stage j q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q52 (q56.run i)) (@Transfer.Prog.models_empty q56.stage)
        (Rep.reidx q53 q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q54 (q56.run i)) q59 (Rep.reidx q55 q56) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2) I _ j _ q57 q60 q58 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q59 :); have q63 := (@Transfer.Prog.fits q56.stage ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × Type) × ρ.2) (fun ρ =>
        Alphabet.Socket ρ.1.1.2) (fun ρ => Alphabet.channel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × Type) (fun ρ => ρ.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) I) j) (sockets s) (fun i => ⟨⟨⟨PUnit.unit, q52 (q56.run i)⟩, q54 (q56.run i)⟩, q57 i⟩) q61 q62 :);
        (Transfer.doneBase q56.stage _ q63 :) :); (Transfer.discharge _ _ _ _ _ q55 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 1) Type) q65 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 2) Alphabet) q67 :)
      have q97 := fun (q1 : ShelfModel.Stage) => have q95 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q94 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q92 := (fun (q7 : Reidx q5.stage)
        (q8 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run i))) (q9 : Rep q7.stage i q8) => have q90 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run (q10.run i)))) (q12 : Rep q10.stage j q11) =>
        have q13 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q9 q10) q12 :); have q88 := (fun (q14 : Reidx q10.stage) (q15 : ∀ (i : ShelfModel.Sample), ¬q8 (q10.run (q14.run i)) = q11 (q14.run i)) => have q86 := (fun
        (q16 : ShelfModel.Sample → Alphabet) (q17 : Rep q14.stage s q16) => have q78 := (fun (q18 : Store s) (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → Alphabet.Store (q16 (q19.run i))) (q21 : Rep q19.stage q18 q20) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q16 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q17 q19) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q19.run i)))))) q22 (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q3 q5) q7) q10) q14) q19) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ (fun i => q8 (q10.run (q14.run (q19.run i)))) q42 (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (Rep.reidx q9 q10) q14) q19) :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q43 :); have q45 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (channel s i) (fun i => ⟨PUnit.unit, q16 (q19.run i)⟩) (fun i => Alphabet.channel (q16 (q19.run i)) (q2 (q5.run (q7.run (q10.run (q14.run
        (q19.run i)))))) (q8 (q10.run (q14.run (q19.run i))))) q22 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.range._proof_1 s (channel s i)) _ q45 :); have q47 := (@Transfer.Prog.models_push q19.stage
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Socket.range (channel s i)) (fun i => ⟨PUnit.unit, q16
        (q19.run i)⟩) (fun i => Set.range (DFunLike.coe (Alphabet.channel (q16 (q19.run i)) (q2 (q5.run (q7.run (q10.run (q14.run (q19.run i)))))) (q8 (q10.run (q14.run (q19.run i))))))) q22 q46 :); have q48 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q18 _ q20 q47 q21 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q48 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q69) _
        (@Transfer.Prog.models_push _ _ _ I _ j _ _ q42 (@Rep.reidx _ I _ j _ (@Rep.reidx _ I _ j q11 q12 q14) q19)) :); have q71 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2)
        (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q50 (fun i => ⟨PUnit.unit, q16 (q19.run i)⟩) (fun i => Alphabet.channel (q16 (q19.run i)) (q2 (q5.run (q7.run (q10.run (q14.run
        (q19.run i)))))) (q11 (q14.run (q19.run i)))) q22 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.range._proof_1 s q50) _ q71 :); have q73 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Alphabet)
        (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Socket.range q50) (fun i => ⟨PUnit.unit, q16 (q19.run i)⟩) (fun i => Set.range (DFunLike.coe
        (Alphabet.channel (q16 (q19.run i)) (q2 (q5.run (q7.run (q10.run (q14.run (q19.run i)))))) (q11 (q14.run (q19.run i)))))) q22 q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@instComplRegion._proof_1 s
        (Socket.range q50)) _ q73 :); have q75 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) ((Socket.range q50)ᶜ) (fun i => ⟨PUnit.unit, q16 (q19.run i)⟩) (fun i => (Set.range (DFunLike.coe (Alphabet.channel (q16 (q19.run i)) (q2 (q5.run (q7.run (q10.run (q14.run (q19.run i))))))
        (q11 (q14.run (q19.run i))))))ᶜ) q22 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q18 _ q20 q75 q21 :); have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q76 :);
        (Transfer.tr_arrow _ _ _ _ q49 q77 :) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q16 (@Transfer.Prog.models_empty q14.stage) q17 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Store ρ.2) _ _ q79 :); have q81 := (Transfer.tr_all (stores s) _ (fun ⦃i_1⦄ => i_1 ∈ Socket.range (channel s i) → i_1 ∈ (Socket.range q50)ᶜ) (fun i ⦃i_1⦄ => i_1 ∈ Set.range (DFunLike.coe (Alphabet.channel (q16 i) (q2
        (q5.run (q7.run (q10.run (q14.run i))))) (q8 (q10.run (q14.run i))))) → i_1 ∈ (Set.range (DFunLike.coe (Alphabet.channel (q16 i) (q2 (q5.run (q7.run (q10.run (q14.run i))))) (q11 (q14.run i)))))ᶜ) q80 q78 :); have q84 := (fun
        (q82 : ShelfModel.Sample) => @q0 _ (q6 (q7.run (q10.run (q14.run q82)))) _ _ (q15 q82) (q16 q82) :); have q85 := (Transfer.finish (Socket.Apart (channel s i) q50) _ q81 q84 :); (Transfer.doneBase q14.stage _ q85 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 2) Alphabet) q86 :) :); (Transfer.dischargeProof _ _ _ n _ (Transfer.tr_not _ _ q13) q88 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q5) q7) q90 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q5) q92 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q95 :)
      exact Transfer.doneClose _ _ q97); clear s I channel_apart h i j n; intro I h i j n s)
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  have : (i,x) = (j,y) := Alphabet.channel_joint e.symm
  exact n (congrArg Prod.fst this)

theorem channel_surj [h : HFinite I] (k : I) (x : Store s) :
    ∃ i : I, ∃ y : Store s, channel s i y = x := by
  have : ∃ i : I, True := ⟨k,trivial⟩
  (suffices q0 : ∀ {I : Type} [h : Finite I], (∃ (i : I), True) → ∀ {s : Alphabet} (x : Alphabet.Store s), ∃ (i : I) (y : Alphabet.Store s), DFunLike.coe (Alphabet.channel s I i) y = x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q71 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q11 := (fun (q7 : Obj.El I) (q8 : Reidx q5.stage)
        (q9 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run i))) (q10 : Rep q8.stage q7 q9) => @Transfer.tr_const q8.stage True :); have q12 := (Transfer.tr_ex _ _ (fun i => True) (fun i i_1 => True) (Rep.reidx q3 q5) q11 :);
        have q70 := (fun (q13 : Reidx q5.stage) (q14 : ∀ (i : ShelfModel.Sample), ∃ (i : q2 (q5.run (q13.run i))), True) => have q68 := (fun (q15 : ShelfModel.Sample → Alphabet) (q16 : Rep q13.stage s q15) => have q66 := (fun
        (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → Alphabet.Store (q15 (q17.run i))) (q19 : Rep q17.stage x q18) => have q60 := (fun (q20 : Obj.El I) (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run
        (q17.run (q21.run i))))) (q23 : Rep q21.stage q20 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q15 (q17.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx
        (Rep.reidx q16 q17) q21) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q24 :); have q50 := (fun (q32 : ShelfModel.Stage) => have q48 := (fun (q33 : ShelfModel.Sample → Alphabet)
        (q34 : Rep q32 s q33) => have q46 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q32 I q35) => have q45 := (fun (q37 : Reidx q32) (q38 : (i : ShelfModel.Sample) → q35 (q37.run i)) (q39 : Rep q37.stage q20 q38) =>
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q33 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q34 q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q35 (q37.run i)) q40 (Rep.reidx q36 q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q20 _ q38 q41 q39 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Socket ρ.2) _ _ q40 :); have q44 := (@Transfer.Prog.fits q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × Type) × ρ.2) (fun ρ => Alphabet.Socket ρ.1.1.2) (fun ρ => Alphabet.channel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Alphabet) × Type) (fun ρ => ρ.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) I) q20) (sockets s) (fun i => ⟨⟨⟨PUnit.unit, q33 (q37.run i)⟩, q35 (q37.run i)⟩, q38 i⟩) q42 q43 :); (Transfer.doneBase q37.stage _ q44 :) :); (Transfer.discharge _ _ _ _ _ q36 q45 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 1) Type) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 2) Alphabet) q48 :) :); have q58 := (fun (q26 : Store s) (q27 : Reidx q21.stage)
        (q28 : (i : ShelfModel.Sample) → Alphabet.Store (q15 (q17.run (q21.run (q27.run i))))) (q29 : Rep q27.stage q26 q28) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q17) q21) q27 :); have q31 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q15 (q17.run (q21.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) q30 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
        (fun i => q2 (q5.run (q13.run (q17.run (q21.run (q27.run i)))))) q31 (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q17) q21) q27) :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2) I _ q20 _ (fun i => q22 (q27.run i)) q51 (Rep.reidx q23 q27) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q52 :); have q54 := (@Transfer.Prog.models_push q27.stage
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (channel s q20) (fun i => ⟨PUnit.unit, q15 (q17.run (q21.run
        (q27.run i)))⟩) (fun i => Alphabet.channel (q15 (q17.run (q21.run (q27.run i)))) (q2 (q5.run (q13.run (q17.run (q21.run (q27.run i)))))) (q22 (q27.run i))) q31 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Store ρ.1.2) (stores s) _ q26 _ q28 q54 q29 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.fn._proof_1 s (channel s q20) q26) _ q55 :); (Transfer.tr_eq _ _ (Socket.fn (channel s q20) q26) _ _ _ q56 (Rep.reidx
        (Rep.reidx q19 q21) q27) :) :); (Transfer.tr_ex (stores s) _ (fun y => Socket.fn (channel s q20) y = x) (fun i y => DFunLike.coe (Alphabet.channel (q15 (q17.run (q21.run i))) (q2 (q5.run (q13.run (q17.run (q21.run i)))))
        (q22 i)) y = q18 (q21.run i)) q25 q58 :) :); have q61 := (Transfer.tr_ex _ _ (fun i => ∃ y, Socket.fn (channel s i) y = x) (fun i i_1 => ∃ y, DFunLike.coe (Alphabet.channel (q15 (q17.run i)) (q2 (q5.run (q13.run
        (q17.run i)))) i_1) y = q18 i) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q17) q60 :); have q64 := (fun (q62 : ShelfModel.Sample) => @q0 _ (q6 (q13.run (q17.run q62))) (q14 (q17.run q62)) (q15 (q17.run q62)) (q18 q62) :);
        (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q61 q64) :) :); (Transfer.discharge _ _ (stores s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ q15
        (@Transfer.Prog.models_empty _) q16)) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage (Type 2) Alphabet) q68 :) :); (Transfer.dischargeProof _ _ _ this _ q12 q70 :) :);
        (Transfer.dischargeProof _ _ _ h _ q4 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q72 :)
      exact Transfer.doneClose _ _ q74); clear s I channel_surj h k x this; intro I h this s x)
  have : Nonempty I := ⟨this.choose⟩
  exact Alphabet.channel_surj x

def L (s : AlphabetH) : Socket s := channel (I := fixed Bool) s (std false)
def R (s : AlphabetH) : Socket s := channel (I := fixed Bool) s (std true)

theorem LR : (L s).Apart (R s) :=
  have : HFinite (fixed Bool) := by (suffices q0 : Finite Bool from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                        have q2 := @Transfer.tr_std ShelfModel.Stage.first Type Bool
                                        have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q1 q2
                                        have q4 := Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q3
                                        exact Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (fixed Bool)) _ q4) (fun (q5 : ShelfModel.Sample) => q0))); infer_instance
  channel_apart (I := fixed Bool) (i := std false) (j := std true) (by (suffices q0 : ¬false = true from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                                                           have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                                                           have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q2)
                                                                           exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide)

/-- Assemble a family of apart sockets into one socket. -/
theorem glue_channels [h : HFinite I] (F : I ⟶ᵢ sockets s)
    (apart : ∀ i j, i ≠ j → Socket.Apart (F i) (F j)) :
    ∃ k : Socket s, ∀ i : I, k.comp (channel s i) = F i := by
  (suffices q0 : ∀ {x6 : Type}, ∀ [x7 : Finite x6], ∀ {x8 : Alphabet}, ∀ (x9 : x6 → Alphabet.Socket x8), (∀ (i j : x6), ¬i = j → ∀ ⦃i_1 : Alphabet.Store x8⦄, i_1 ∈ Set.range (DFunLike.coe (x9 i)) → i_1 ∈ (Set.range (DFunLike.coe
     (x9 j)))ᶜ) → @Exists (Alphabet.Socket x8) (fun (k : Alphabet.Socket x8) => ∀ (i : x6), @Eq (Alphabet.Socket x8) (Function.Embedding.trans (Alphabet.channel x8 x6 i) k) (x9 i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := sockets s
      have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q120 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q118 := (fun (q7 : ShelfModel.Sample → Alphabet) (q8 : Rep q5.stage s q7) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q7 (@Transfer.Prog.models_empty q5.stage) q8 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q11 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Alphabet.Socket (q7 i)) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :);
        have q117 := (fun (q15 : Reidx q5.stage) (q16 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run i)) → Alphabet.Socket (q7 (q15.run i))) (q17 : Rep q15.stage F q16) => have q60 := (fun (q18 : Obj.El I) (q19 : Reidx q15.stage)
        (q20 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run (q19.run i)))) (q21 : Rep q19.stage q18 q20) =>
        have q58 : (∀ (q22 : Obj.El I) (q23 : Reidx q19.stage) (q24 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run (q19.run (q23.run i))))), Rep q23.stage q22 q24 → Transfer.Tr q23.stage (¬q18 = q22 → Socket.Apart (ieval F q18)
          (ieval F q22)) fun i => ¬q20 (q23.run i) = q24 i → ∀ y ∈ Set.range (DFunLike.coe (q16 (q19.run (q23.run i)) (q20 (q23.run i)))), y ∈ (Set.range (DFunLike.coe (q16 (q19.run (q23.run i)) (q24 i))))ᶜ) := (fun (q22 : Obj.El I)
        (q23 : Reidx q19.stage) (q24 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run (q19.run (q23.run i))))) (q25 : Rep q23.stage q22 q24) => have q26 := (Transfer.tr_not _ _ (@Transfer.tr_eq _ I _ q18 q22 _ q24
        (@Rep.reidx _ I _ q18 q20 q21 q23) q25) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q7 (q15.run (q19.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q8 q15) q19) q23) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q27 :); let q46 := (ieval F q22 :); have q55 := (fun (q29 : Store s) (q30 : Reidx q23.stage)
        (q31 : (i : ShelfModel.Sample) → Alphabet.Store (q7 (q15.run (q19.run (q23.run (q30.run i)))))) (q32 : Rep q30.stage q29 q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
        (q5.run (q15.run (q19.run (q23.run (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q19) q23) q30) :); have q34 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q8 q15) q19) q23) q30 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q7 (q15.run (q19.run (q23.run (q30.run i)))))
        (@Transfer.Prog.models_empty q30.stage) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _
        (fun i => Alphabet.Socket (q7 (q15.run (q19.run (q23.run (q30.run i)))))) q33 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q10) _ F _ (fun i => q16 (q19.run (q23.run (q30.run i)))) q37
        (@Rep.reidx _ _ _ F _ (@Rep.reidx _ _ _ F _ (@Rep.reidx _ _ _ F q16 q17 q19) q23) q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q18 _ (fun i => q20 (q23.run (q30.run i))) q38 (@Rep.reidx _ I _ q18 _
        (@Rep.reidx _ I _ q18 q20 q21 q23) q30) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 F q18) _ q39 :); have q41 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
        Alphabet.Socket ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (ieval F q18) (fun i => ⟨PUnit.unit, q7 (q15.run (q19.run (q23.run (q30.run i))))⟩) (fun i => q16 (q19.run (q23.run
        (q30.run i))) (q20 (q23.run (q30.run i)))) q35 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.range._proof_1 s (ieval F q18)) _ q41 :); have q43 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Alphabet)
        (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Socket.range (ieval F q18)) (fun i => ⟨PUnit.unit, q7 (q15.run (q19.run (q23.run
        (q30.run i))))⟩) (fun i => Set.range (DFunLike.coe (q16 (q19.run (q23.run (q30.run i))) (q20 (q23.run (q30.run i)))))) q35 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2)
        (stores s) _ q29 _ q31 q43 q32 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q44 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 F q22) _
        (@Transfer.Prog.models_push _ _ _ I _ q22 _ _ q38 (@Rep.reidx _ I _ q22 q24 q25 q30)) :); have q48 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q46 (fun i => ⟨PUnit.unit, q7 (q15.run (q19.run (q23.run (q30.run i))))⟩) (fun i => q16 (q19.run (q23.run (q30.run i))) (q24
        (q30.run i))) q35 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.range._proof_1 s q46) _ q48 :); have q50 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2))
        (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Socket.range q46) (fun i => ⟨PUnit.unit, q7 (q15.run (q19.run (q23.run (q30.run i))))⟩) (fun i => Set.range (DFunLike.coe (q16
        (q19.run (q23.run (q30.run i))) (q24 (q30.run i))))) q35 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@instComplRegion._proof_1 s (Socket.range q46)) _ q50 :); have q52 := (@Transfer.Prog.models_push q30.stage
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) ((Socket.range q46)ᶜ) (fun i => ⟨PUnit.unit, q7 (q15.run (q19.run
        (q23.run (q30.run i))))⟩) (fun i => (Set.range (DFunLike.coe (q16 (q19.run (q23.run (q30.run i))) (q24 (q30.run i)))))ᶜ) q35 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2)
        (stores s) _ q29 _ q31 q52 q32 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q53 :); (Transfer.tr_arrow _ _ _ _ q45 q54 :) :); have q56 := (Transfer.tr_all (stores s) _ (fun ⦃i⦄ => i ∈ Socket.range
        (ieval F q18) → i ∈ (Socket.range q46)ᶜ) (fun i ⦃i_1⦄ => i_1 ∈ Set.range (DFunLike.coe (q16 (q19.run (q23.run i)) (q20 (q23.run i)))) → i_1 ∈ (Set.range (DFunLike.coe (q16 (q19.run (q23.run i)) (q24 i))))ᶜ) q28 q55 :);
        (Transfer.tr_arrow _ (Socket.Apart (ieval F q18) q46) _ _ q26 q56 :) :); (Transfer.tr_all _ _ (fun j => q18 ≠ j → Socket.Apart (ieval F q18) (ieval F j)) (fun i j => ¬q20 i = j → ∀ ⦃i_1 : Alphabet.Store (q7 (q15.run
        (q19.run i)))⦄, i_1 ∈ Set.range (DFunLike.coe (q16 (q19.run i) (q20 i))) → i_1 ∈ (Set.range (DFunLike.coe (q16 (q19.run i) j)))ᶜ) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q19) q58 :) :); have q61 := (Transfer.tr_all _ _
        (fun i => ∀ (j : Obj.El I), i ≠ j → Socket.Apart (ieval F i) (ieval F j)) (fun i i_1 => ∀ (j : q2 (q5.run (q15.run i))), ¬i_1 = j → ∀ ⦃i_2 : Alphabet.Store (q7 (q15.run i))⦄, i_2 ∈ Set.range (DFunLike.coe
        (q16 i i_1)) → i_2 ∈ (Set.range (DFunLike.coe (q16 i j)))ᶜ) (Rep.reidx (Rep.reidx q3 q5) q15) q60 :); have q116 := (fun (q62 : Reidx q15.stage) (q63 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q5.run (q15.run
        (q62.run i)))), ¬i_1 = j → ∀ ⦃i_2 : Alphabet.Store (q7 (q15.run (q62.run i)))⦄, i_2 ∈ Set.range (DFunLike.coe (q16 (q62.run i) i_1)) → i_2 ∈ (Set.range (DFunLike.coe (q16 (q62.run i) j)))ᶜ) => have q110 := (fun (q64 : Socket s)
        (q65 : Reidx q62.stage) (q66 : (i : ShelfModel.Sample) → Alphabet.Socket (q7 (q15.run (q62.run (q65.run i))))) (q67 : Rep q65.stage q64 q66) => have q68 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q62) q65 :);
        have q108 := (fun (q69 : Obj.El I) (q70 : Reidx q65.stage) (q71 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run (q62.run (q65.run (q70.run i)))))) (q72 : Rep q70.stage q69 q71) => have q73 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q15) q62) q65) q70 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q7 (q15.run (q62.run (q65.run (q70.run i))))) (@Transfer.Prog.models_empty q70.stage) q73 :);
        have q93 := (fun (q75 : ShelfModel.Stage) => have q91 := (fun (q76 : ShelfModel.Sample → Alphabet) (q77 : Rep q75 s q76) => have q89 := (fun (q78 : ShelfModel.Sample → Type) (q79 : Rep q75 I q78) => have q88 := (fun
        (q80 : Reidx q75) (q81 : (i : ShelfModel.Sample) → q78 (q80.run i)) (q82 : Rep q80.stage q69 q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q76 (q80.run i))
        (@Transfer.Prog.models_empty q80.stage) (Rep.reidx q77 q80) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q78 (q80.run i)) q83 (Rep.reidx q79 q80) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q69 _ q81 q84 q82 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q83 :); have q87 := (@Transfer.Prog.fits q80.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × Type) × ρ.2) (fun ρ => Alphabet.Socket ρ.1.1.2) (fun ρ => Alphabet.channel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × Type) (fun ρ => ρ.2) I
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) I) q69) q10 (fun i => ⟨⟨⟨PUnit.unit, q76
        (q80.run i)⟩, q78 (q80.run i)⟩, q81 i⟩) q85 q86 :); (Transfer.doneBase q80.stage _ q87 :) :); (Transfer.discharge _ _ _ _ _ q79 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 (Type 1) Type) q89 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 (Type 2) Alphabet) q91 :) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q15.run (q62.run (q65.run
        (q70.run i)))))) q74 (@Rep.reidx _ _ _ I _ q68 q70) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q69 _ q71 q94 q72 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q93) _ q95 :);
        have q97 := (@Transfer.Prog.models_push q70.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (channel s q69) (fun i =>
        ⟨PUnit.unit, q7 (q15.run (q62.run (q65.run (q70.run i))))⟩) (fun i => Alphabet.channel (q7 (q15.run (q62.run (q65.run (q70.run i))))) (q2 (q5.run (q15.run (q62.run (q65.run (q70.run i)))))) (q71 i)) q74 q96 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.1.2) q10 _ q64 _ (fun i => q66 (q70.run i)) q97 (@Rep.reidx _ q10 _ q64 q66 q67 q70) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.comp._proof_1 s q64
        (channel s q69)) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q15.run (q62.run (q65.run (q70.run i)))))) (@Transfer.Prog.models_empty q70.stage)
        (@Rep.reidx _ _ _ I _ q68 q70) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q74 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i =>
        Alphabet.Socket (q7 (q15.run (q62.run (q65.run (q70.run i)))))) q100 q101 :); have q103 := (Rep.reidx (@Rep.reidx _ _ _ F _ (@Rep.reidx _ _ _ F q16 q17 q62) q65) q70 :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) (Arr I q10) _ F _ (fun i => q16 (q62.run (q65.run (q70.run i)))) q102 q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q69 _ q71 q104 q72 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q10 F q69) _ q105 :); (Transfer.tr_eq _ _ (Socket.comp q64 (channel s q69)) (ieval F q69) _ _ q99 q106 :) :); (@Transfer.tr_all q65.stage I (fun i => q2 (q5.run (q15.run (q62.run (q65.run i))))) (fun i =>
        Socket.comp q64 (channel s i) = ieval F i) (fun i i_1 => Function.Embedding.trans (Alphabet.channel (q7 (q15.run (q62.run (q65.run i)))) (q2 (q5.run (q15.run (q62.run (q65.run i))))) i_1) (q66 i) = q16 (q62.run
        (q65.run i)) i_1) q68 q108 :) :); have q111 := (Transfer.tr_ex q10 _ (fun k => ∀ (i : Obj.El I), Socket.comp k (channel s i) = ieval F i) (fun i k => ∀ (i_1 : q2 (q5.run (q15.run (q62.run i)))), Function.Embedding.trans
        (Alphabet.channel (q7 (q15.run (q62.run i))) (q2 (q5.run (q15.run (q62.run i)))) i_1) k = q16 (q62.run i) i_1) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s _ (Rep.reidx q8 q15) q62))) q110 :); have q114 := (fun (q112 : ShelfModel.Sample) => @q0 _ (q6 (q15.run (q62.run q112))) _ _ (q63 q112) :); (Transfer.doneBase q62.stage _
        (Transfer.finish _ _ q111 q114) :) :); (Transfer.dischargeProof _ _ _ apart _ q61 q116 :) :); (Transfer.discharge _ _ (Arr I q10) _ _ q14 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage
        (Type 2) Alphabet) q118 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q121 :)
      exact Transfer.doneClose _ _ q123); clear s I glue_channels h F apart; intro I h s F apart)
  rcases isEmpty_or_nonempty I with hi|hi
  · exact ⟨.refl _,fun i => isEmptyElim i⟩
  let e : I × s.Store ≃ s.Store := Equiv.ofBijective _
    ⟨Alphabet.channel_joint,fun x => by
      obtain ⟨i,y,a⟩ := Alphabet.channel_surj (I := I) x
      exact ⟨(i,y),a⟩⟩
  let u : I × s.Store ↪ s.Store := ⟨fun p => F p.1 p.2, by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    obtain rfl : i = j := by
      by_contra q
      exact apart i j q (Set.mem_range_self x) ⟨y,he.symm⟩
    obtain rfl : x = y := (F i).injective he
    rfl⟩
  refine ⟨e.symm.toEmbedding.trans u, fun i => ?_⟩
  ext x
  change u (e.symm (e (i,x))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem from_pair {f i : Socket s} (h : f.Apart i) :
    ∃ k : Socket s, k.comp (L s) = f ∧ k.comp (R s) = i := by
  have : HFinite (fixed Bool) := by (suffices q0 : Finite Bool from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                        have q2 := @Transfer.tr_std ShelfModel.Stage.first Type Bool
                                        have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q1 q2
                                        have q4 := Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q3
                                        exact Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (fixed Bool)) _ q4) (fun (q5 : ShelfModel.Sample) => q0))); infer_instance
  let F : fixed Bool ⟶ᵢ sockets s := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket (delta% ρ.2)) × Alphabet.Socket (delta% (delta% ρ.1).2)) (fun ρ => Bool → Alphabet.Socket (delta% (delta% (delta% ρ.1).1).2))
    (fun ρ b => if b = true then (delta% (delta% ρ.1).2) else (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket (delta% ρ.2)) (fun ρ => Alphabet.Socket (delta% (delta% ρ.1).2)) (sockets s)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket (delta% ρ.2)) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) i) f) (Arr (fixed Bool) (sockets s)) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Socket
                                            (q2 (q4.run i))) (q6 : Rep q4.stage i q5) => have q17 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage f q8) =>
                                            have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                            have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ i _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Alphabet.Socket ρ.1.2) (sockets s) _ f _ q8 q11 q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool)
                                            (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage Type Bool) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (sockets s) _ (fun i =>
                                            Alphabet.Socket (q2 (q4.run (q7.run i)))) q13 (@Transfer.Prog.rep_readType _ _ _ _ _ q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :);
                                            have q16 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Socket ρ.1.2) (fun ρ => Bool → Alphabet.Socket ρ.1.1.2) (fun ρ b =>
                                            if b = true then ρ.1.2 else ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Socket ρ.1.2) (sockets s) (Transfer.Prog.push
                                            ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) i) f) (Arr (fixed Bool)
                                            (sockets s)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q15 :); (Transfer.doneBase q7.stage _ q16 :) :); (Transfer.discharge _ _ (sockets s) _ _
                                            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q17 :) :); (Transfer.discharge _ _
                                            (sockets s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q19 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q21 :)
                                          exact Transfer.doneClose _ _ q23))
  obtain ⟨k,e⟩ := glue_channels F (by
    unfold F
    have := h.symm
    (suffices q0 : ∀ {s : Alphabet} {f i : Alphabet.Socket s}, (∀ ⦃i_1 : Alphabet.Store s⦄, i_1 ∈ Set.range (DFunLike.coe f) → i_1 ∈ (Set.range (DFunLike.coe i))ᶜ) → (∀ ⦃i_1 : Alphabet.Store s⦄, i_1 ∈ Set.range
       (DFunLike.coe i) → i_1 ∈ (Set.range (DFunLike.coe f))ᶜ) → ∀ (i_1 j : Bool), ¬i_1 = j → ∀ ⦃i_2 : Alphabet.Store s⦄, i_2 ∈ Set.range (DFunLike.coe ((fun b => if b = true then i else f) i_1)) → i_2 ∈ (Set.range (DFunLike.coe ((fun b =>
       if b = true then i else f) j)))ᶜ from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Alphabet
        let q8 := sockets s
        let q18 := stores s
        let q21 := regions s
        let q74 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Socket ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q8
          (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) i) f
        let q75 := Arr (fixed Bool) q8
        have q98 := fun (q76 : ShelfModel.Stage) => have q96 := (fun (q77 : ShelfModel.Sample → Alphabet) (q78 : Rep q76 s q77) => have q94 := (fun (q79 : Reidx q76) (q80 : (i : ShelfModel.Sample) → Alphabet.Socket (q77 (q79.run i)))
          (q81 : Rep q79.stage i q80) => have q92 := (fun (q82 : Reidx q79.stage) (q83 : (i : ShelfModel.Sample) → Alphabet.Socket (q77 (q79.run (q82.run i)))) (q84 : Rep q82.stage f q83) => have q85 := (Transfer.Prog.models_push _
          (fun ρ => Alphabet) q4 _ s _ (fun i => q77 (q79.run (q82.run i))) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx (Rep.reidx q78 q79) q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q8 _ i _
          (fun i => q80 (q82.run i)) q85 (Rep.reidx q81 q82) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.1.2) q8 _ f _ q83 q86 q84 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q82.stage) (@Transfer.tr_std q82.stage Type Bool) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
          (Type 1)) _ q8 _ (fun i => Alphabet.Socket (q77 (q79.run (q82.run i)))) q88 (@Transfer.Prog.rep_readType _ _ _ _ _ q85) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :);
          have q91 := (@Transfer.Prog.fits q82.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Socket ρ.1.2) (fun ρ => Bool → Alphabet.Socket ρ.1.1.2) (fun ρ b => if b = true then ρ.1.2 else ρ.2) q74 q75
          (fun i => ⟨⟨⟨PUnit.unit, q77 (q79.run (q82.run i))⟩, q80 (q82.run i)⟩, q83 i⟩) q87 q90 :); (Transfer.doneBase q82.stage _ q91 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q76 q4 _ s q77 q78 q79))) q92 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q76 _ _ _ _
          (@Transfer.Prog.models_push q76 (PUnit.{1}) _ q4 _ s _ q77 (@Transfer.Prog.models_empty q76) q78)) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 2) Alphabet) q96 :)
        have q99 := Transfer.doneClose _ _ q98
        let q100 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Socket ρ.1.2) (fun ρ => Bool → Alphabet.Socket ρ.1.1.2) (fun ρ b => if b = true then ρ.1.2 else ρ.2) q74 q75 q99
        have q144 := fun (q1 : ShelfModel.Stage) => have q142 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q140 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q5.run i)))
          (q7 : Rep q5.stage f q6) => have q138 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q5.run (q9.run i)))) (q11 : Rep q9.stage i q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
          Alphabet) q4 _ s _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q12 :); have q31 := (fun
          (q14 : Store s) (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q5.run (q9.run (q15.run i))))) (q17 : Rep q15.stage q14 q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _
          (fun i => q2 (q5.run (q9.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.range._proof_1 s f) _
          (@Transfer.Prog.models_push _ _ _ q8 _ f _ _ q19 (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q6 q7 q9) q15)) :); have q22 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set
          (Alphabet.Store ρ.2)) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) (Socket.range f) (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q15.run i)))⟩) (fun i => Set.range (DFunLike.coe (q6 (q9.run
          (q15.run i))))) q19 q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q18 _ q14 _ q16 q22 q17 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q23 :);
          have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.range._proof_1 s i) _ (@Transfer.Prog.models_push _ _ _ q8 _ i _ _ q19 (@Rep.reidx _ q8 _ i q10 q11 q15)) :); have q26 := (@Transfer.Prog.models_push q15.stage
          ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) (Socket.range i) (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q15.run i)))⟩) (fun i =>
          Set.range (DFunLike.coe (q10 (q15.run i)))) q19 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instComplRegion._proof_1 s (Socket.range i)) _ q26 :); have q28 := (@Transfer.Prog.models_push q15.stage
          ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) ((Socket.range i)ᶜ) (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q15.run i)))⟩)
          (fun i => (Set.range (DFunLike.coe (q10 (q15.run i))))ᶜ) q19 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q18 _ q14 _ q16 q28 q17 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2 ∈ ρ.1.2) _ _ q29 :); (Transfer.tr_arrow _ _ _ _ q24 q30 :) :); have q32 := (Transfer.tr_all q18 _ (fun ⦃i_1⦄ => i_1 ∈ Socket.range f → i_1 ∈ (Socket.range i)ᶜ) (fun i ⦃i_1⦄ => i_1 ∈ Set.range (DFunLike.coe (q6
          (q9.run i))) → i_1 ∈ (Set.range (DFunLike.coe (q10 i)))ᶜ) q13 q31 :); have q137 := (fun (q33 : Reidx q9.stage) (q34 : ∀ (i : ShelfModel.Sample) ⦃i_1 : Alphabet.Store (q2 (q5.run (q9.run (q33.run i))))⦄, i_1 ∈ Set.range
          (DFunLike.coe (q6 (q9.run (q33.run i)))) → i_1 ∈ (Set.range (DFunLike.coe (q10 (q33.run i))))ᶜ) => have q53 := (fun (q35 : Store s) (q36 : Reidx q33.stage) (q37 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q5.run (q9.run
          (q33.run (q36.run i)))))) (q38 : Rep q36.stage q35 q37) => have q39 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q33) q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run
          (q9.run (q33.run (q36.run i))))) (@Transfer.Prog.models_empty q36.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q8 _ i _ (fun i => q10 (q33.run (q36.run i))) q40 (Rep.reidx
          (Rep.reidx q11 q33) q36) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.range._proof_1 s i) _ q41 :); have q43 := (@Transfer.Prog.models_push q36.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set
          (Alphabet.Store ρ.2)) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) (Socket.range i) (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q33.run (q36.run i))))⟩) (fun i => Set.range (DFunLike.coe (q10
          (q33.run (q36.run i))))) q40 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q18 _ q35 _ q37 q43 q38 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q44 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q8 _ f _ (fun i => q6 (q9.run (q33.run (q36.run i)))) q40 (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q6 q7 q9) q33) q36) :);
          have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.range._proof_1 s f) _ q46 :); have q48 := (@Transfer.Prog.models_push q36.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) q21
          (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) (Socket.range f) (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q33.run (q36.run i))))⟩) (fun i => Set.range (DFunLike.coe (q6 (q9.run (q33.run
          (q36.run i)))))) q40 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@instComplRegion._proof_1 s (Socket.range f)) _ q48 :); have q50 := (@Transfer.Prog.models_push q36.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set
          (Alphabet.Store ρ.2)) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) ((Socket.range f)ᶜ) (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q33.run (q36.run i))))⟩) (fun i => (Set.range (DFunLike.coe (q6
          (q9.run (q33.run (q36.run i))))))ᶜ) q40 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q18 _ q35 _ q37 q50 q38 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q51 :);
          (Transfer.tr_arrow _ _ _ _ q45 q52 :) :); have q54 := (Transfer.tr_all q18 _ (fun ⦃i_1⦄ => i_1 ∈ Socket.range i → i_1 ∈ (Socket.range f)ᶜ) (fun i ⦃i_1⦄ => i_1 ∈ Set.range (DFunLike.coe (q10 (q33.run i))) → i_1 ∈ (Set.range
          (DFunLike.coe (q6 (q9.run (q33.run i)))))ᶜ) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ s _ (Rep.reidx
          (Rep.reidx q3 q5) q9) q33))) q53 :); have q136 := (fun (q55 : Reidx q33.stage) (q56 : ∀ (i : ShelfModel.Sample) ⦃i_1 : Alphabet.Store (q2 (q5.run (q9.run (q33.run (q55.run i)))))⦄, i_1 ∈ Set.range (DFunLike.coe (q10 (q33.run
          (q55.run i)))) → i_1 ∈ (Set.range (DFunLike.coe (q6 (q9.run (q33.run (q55.run i))))))ᶜ) =>
          have q131 : (∀ (q57 : Obj.El (fixed Bool)) (q58 : Reidx q55.stage) (q59 : ShelfModel.Sample → Bool), Rep q58.stage q57 q59 → Transfer.Tr q58.stage (∀ (x : Obj.El (fixed Bool)), q57 ≠ x → Socket.Apart (ieval q100 q57)
            (ieval q100 x)) fun i => ∀ (y : Bool), ¬q59 i = y → ∀ ⦃i_1 : Alphabet.Store (q2 (q5.run (q9.run (q33.run (q55.run (q58.run i))))))⦄, i_1 ∈ Set.range (DFunLike.coe (if q59 i = true then q10 (q33.run (q55.run (q58.run i))) else q6
            (q9.run (q33.run (q55.run (q58.run i)))))) → i_1 ∈ (Set.range (DFunLike.coe (if y = true then q10 (q33.run (q55.run (q58.run i))) else q6 (q9.run (q33.run (q55.run (q58.run i)))))))ᶜ) := (fun (q57 : Obj.El (fixed Bool))
          (q58 : Reidx q55.stage) (q59 : ShelfModel.Sample → Bool) (q60 : Rep q58.stage q57 q59) => let q101 := (ieval q100 q57 :); have q104 := (Rep.reidx (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _
          (@Rep.reidx _ q8 _ f q6 q7 q9) q33) q55) q58 :); have q129 : (∀ (q61 : Obj.El (fixed Bool)) (q62 : Reidx q58.stage) (q63 : ShelfModel.Sample → Bool), Rep q62.stage q61 q63 → Transfer.Tr q62.stage (¬q57 = q61 → Socket.Apart q101
                                                             (ieval q100 q61)) fun i => ¬q59 (q62.run i) = q63 i → ∀ y ∈ Set.range (DFunLike.coe (if q59 (q62.run i) = true then q10 (q33.run (q55.run (q58.run (q62.run i)))) else q6 (q9.run
                                                             (q33.run (q55.run (q58.run (q62.run i))))))), y ∈ (Set.range (DFunLike.coe (if q63 i = true then q10 (q33.run (q55.run (q58.run (q62.run i)))) else q6 (q9.run (q33.run (q55.run
                                                             (q58.run (q62.run i))))))))ᶜ) := (fun (q61 : Obj.El (fixed Bool)) (q62 : Reidx q58.stage) (q63 : ShelfModel.Sample → Bool) (q64 : Rep q62.stage q61 q63) =>
          have q65 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q60 q62) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q9.run (q33.run (q55.run (q58.run (q62.run i)))))))
          (@Transfer.Prog.models_empty q62.stage) (@Rep.reidx _ q4 _ s _ (@Rep.reidx _ q4 _ s _ (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q33) q55) q58) q62) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Alphabet.Store ρ.2) _ _ q66 :); let q116 := (ieval q100 q61 :); let q117 := (Socket.range q116 :); have q126 := (fun (q68 : Store s) (q69 : Reidx q62.stage) (q70 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q5.run (q9.run
          (q33.run (q55.run (q58.run (q62.run (q69.run i))))))))) (q71 : Rep q69.stage q68 q70) => have q72 := (Rep.reidx (@Rep.reidx _ q4 _ s _ (@Rep.reidx _ q4 _ s _ (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q9) q33) q55) q58) q62) q69 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q9.run (q33.run (q55.run (q58.run (q62.run (q69.run i))))))))
          (@Transfer.Prog.models_empty q69.stage) q72 :); have q102 := (Rep.reidx (@Rep.reidx _ q8 _ i _ (@Rep.reidx _ q8 _ i _ (@Rep.reidx _ q8 _ i _ (Rep.reidx q11 q33) q55) q58) q62) q69 :); have q103 := (Transfer.Prog.models_push _
          (fun ρ => Alphabet.Socket ρ.2) q8 _ i _ (fun i => q10 (q33.run (q55.run (q58.run (q62.run (q69.run i)))))) q73 q102 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.1.2) q8 _ f _ (fun i => q6 (q9.run
          (q33.run (q55.run (q58.run (q62.run (q69.run i))))))) q103 (Rep.reidx (Rep.reidx q104 q62) q69) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool)
          (@Transfer.Prog.models_empty q69.stage) (@Transfer.tr_std q69.stage Type Bool) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Socket (q2 (q5.run (q9.run
          (q33.run (q55.run (q58.run (q62.run (q69.run i))))))))) q106 (@Transfer.Prog.rep_readType _ _ _ _ _ q73) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q75 _ q100 _ (fun i b => if b = true then q10 (q33.run
          (q55.run (q58.run (q62.run (q69.run i))))) else q6 (q9.run (q33.run (q55.run (q58.run (q62.run (q69.run i))))))) q107 (Transfer.Prog.rep_read _ _ _ _ _ q99 _ q105) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
          (fixed Bool) _ q57 _ (fun i => q59 (q62.run (q69.run i))) q108 (Rep.reidx (Rep.reidx q60 q62) q69) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed Bool) q8 q100 q57) _ q109 :);
          have q111 := (@Transfer.Prog.models_push q69.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) q101 (fun i => ⟨PUnit.unit, q2 (q5.run
          (q9.run (q33.run (q55.run (q58.run (q62.run (q69.run i)))))))⟩) (fun i => if q59 (q62.run (q69.run i)) = true then q10 (q33.run (q55.run (q58.run (q62.run (q69.run i))))) else q6 (q9.run (q33.run (q55.run (q58.run (q62.run
          (q69.run i))))))) q73 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.range._proof_1 s q101) _ q111 :); have q113 := (@Transfer.Prog.models_push q69.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set
          (Alphabet.Store ρ.2)) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) (Socket.range q101) (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q33.run (q55.run (q58.run (q62.run (q69.run i)))))))⟩) (fun i =>
          Set.range (DFunLike.coe (if q59 (q62.run (q69.run i)) = true then q10 (q33.run (q55.run (q58.run (q62.run (q69.run i))))) else q6 (q9.run (q33.run (q55.run (q58.run (q62.run (q69.run i))))))))) q73 q112 :);
          have q114 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q18 _ q68 _ q70 q113 q71 :); have q115 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q114 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 (fixed Bool) q8 q100 q61) _ (@Transfer.Prog.models_push _ _ _ _ _ q61 _ _ q108 (@Rep.reidx _ _ _ q61 q63 q64 q69)) :); have q119 := (@Transfer.Prog.models_push q69.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
          Alphabet.Socket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) q116 (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q33.run (q55.run (q58.run (q62.run (q69.run i)))))))⟩) (fun i => if q63
          (q69.run i) = true then q10 (q33.run (q55.run (q58.run (q62.run (q69.run i))))) else q6 (q9.run (q33.run (q55.run (q58.run (q62.run (q69.run i))))))) q73 q118 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Socket.range._proof_1 s q116) _ q119 :); have q121 := (@Transfer.Prog.models_push q69.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) q21 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Alphabet) q4 Transfer.Prog.empty s) q117 (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q33.run (q55.run (q58.run (q62.run (q69.run i)))))))⟩) (fun i => Set.range (DFunLike.coe (if q63 (q69.run i) = true then q10 (q33.run (q55.run
          (q58.run (q62.run (q69.run i))))) else q6 (q9.run (q33.run (q55.run (q58.run (q62.run (q69.run i))))))))) q73 q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@instComplRegion._proof_1 s q117) _ q121 :);
          have q123 := (@Transfer.Prog.models_push q69.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) q117ᶜ (fun i => ⟨PUnit.unit, q2
          (q5.run (q9.run (q33.run (q55.run (q58.run (q62.run (q69.run i)))))))⟩) (fun i => (Set.range (DFunLike.coe (if q63 (q69.run i) = true then q10 (q33.run (q55.run (q58.run (q62.run (q69.run i))))) else q6 (q9.run (q33.run (q55.run
          (q58.run (q62.run (q69.run i)))))))))ᶜ) q73 q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q18 _ q68 _ q70 q123 q71 :); have q125 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2 ∈ ρ.1.2) _ _ q124 :); (Transfer.tr_arrow _ _ _ _ q115 q125 :) :); have q127 := (Transfer.tr_all q18 _ (fun ⦃i⦄ => i ∈ Socket.range q101 → i ∈ q117ᶜ) (fun i ⦃i_1⦄ => i_1 ∈ Set.range (DFunLike.coe (if q59
          (q62.run i) = true then q10 (q33.run (q55.run (q58.run (q62.run i)))) else q6 (q9.run (q33.run (q55.run (q58.run (q62.run i))))))) → i_1 ∈ (Set.range (DFunLike.coe (if q63 i = true then q10 (q33.run (q55.run (q58.run
          (q62.run i)))) else q6 (q9.run (q33.run (q55.run (q58.run (q62.run i))))))))ᶜ) q67 q126 :); (Transfer.tr_arrow _ (Socket.Apart q101 q116) _ _ (Transfer.tr_not _ _ q65) q127 :) :); (Transfer.tr_all _ _ (fun j =>
          q57 ≠ j → Socket.Apart q101 (ieval q100 j)) (fun i j => ¬q59 i = j → ∀ ⦃i_1 : Alphabet.Store (q2 (q5.run (q9.run (q33.run (q55.run (q58.run i))))))⦄, i_1 ∈ Set.range (DFunLike.coe (if q59 i = true then q10 (q33.run (q55.run
          (q58.run i))) else q6 (q9.run (q33.run (q55.run (q58.run i)))))) → i_1 ∈ (Set.range (DFunLike.coe (if j = true then q10 (q33.run (q55.run (q58.run i))) else q6 (q9.run (q33.run (q55.run (q58.run i)))))))ᶜ)
          (@Transfer.tr_std q58.stage Type Bool) q129 :) :); have q132 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El (fixed Bool)), i ≠ j → Socket.Apart (ieval q100 i) (ieval q100 j)) (fun i i_1 =>
          ∀ (j : Bool), ¬i_1 = j → ∀ ⦃i_2 : Alphabet.Store (q2 (q5.run (q9.run (q33.run (q55.run i)))))⦄, i_2 ∈ Set.range (DFunLike.coe (if i_1 = true then q10 (q33.run (q55.run i)) else q6 (q9.run (q33.run
          (q55.run i))))) → i_2 ∈ (Set.range (DFunLike.coe (if j = true then q10 (q33.run (q55.run i)) else q6 (q9.run (q33.run (q55.run i))))))ᶜ) (@Transfer.tr_std q55.stage Type Bool) q131 :); have q134 := (fun
          (q133 : ShelfModel.Sample) => q0 (q34 (q55.run q133)) (q56 q133) :); (Transfer.doneBase q55.stage _ (Transfer.finish _ _ q132 q134) :) :); (Transfer.dischargeProof _ _ _ this _ q54 q136 :) :);
          (Transfer.dischargeProof _ _ _ h _ q32 q137 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 q4 _ s q2 q3 q5))) q138 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q140 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q142 :)
        exact Transfer.doneClose _ _ q144); clear s from_pair f i h F this; intro s f i h this)
    rintro (_|_) (_|_) n
    · exact (n rfl).elim
    · exact h
    · exact this
    · exact (n rfl).elim)
  refine ⟨k,?_⟩
  unfold F at e
  (suffices q0 : ∀ {x9 : Alphabet}, ∀ (x10 : Alphabet.Socket x9), ∀ {x11 : Alphabet.Socket x9}, ∀ {x12 : Alphabet.Socket x9}, (∀ (x13 : Bool), @Eq (Alphabet.Socket x9) (Function.Embedding.trans (Alphabet.channel x9 Bool x13) x10) ((fun b =>
     if b = true then x11 else x12) x13)) → @And (@Eq (Alphabet.Socket x9) (Function.Embedding.trans (Alphabet.channel x9 Bool false) x10) x12) (@Eq (Alphabet.Socket x9) (Function.Embedding.trans
     (Alphabet.channel x9 Bool true) x10) x11) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := sockets s
      let q17 := fixed Bool
      let q48 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Socket ρ.1.2) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) i) f
      let q49 := Arr q17 q7
      have q72 := fun (q50 : ShelfModel.Stage) => have q70 := (fun (q51 : ShelfModel.Sample → Alphabet) (q52 : Rep q50 s q51) => have q68 := (fun (q53 : Reidx q50) (q54 : (i : ShelfModel.Sample) → Alphabet.Socket (q51 (q53.run i)))
        (q55 : Rep q53.stage i q54) => have q66 := (fun (q56 : Reidx q53.stage) (q57 : (i : ShelfModel.Sample) → Alphabet.Socket (q51 (q53.run (q56.run i)))) (q58 : Rep q56.stage f q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) (fixed Alphabet) _ s _ (fun i => q51 (q53.run (q56.run i))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx q52 q53) q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q7 _ i _
        (fun i => q54 (q56.run i)) q59 (Rep.reidx q55 q56) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.1.2) q7 _ f _ q57 q60 q58 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q17 _ (fun i => Bool) (@Transfer.Prog.models_empty q56.stage) (@Transfer.tr_std q56.stage Type Bool) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _
        (fun i => Alphabet.Socket (q51 (q53.run (q56.run i)))) q62 (@Transfer.Prog.rep_readType _ _ _ _ _ q59) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q65 := (@Transfer.Prog.fits q56.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Socket ρ.1.2) (fun ρ => Bool → Alphabet.Socket ρ.1.1.2) (fun ρ b => if b = true then ρ.1.2 else ρ.2) q48 q49 (fun i => ⟨⟨⟨PUnit.unit, q51 (q53.run
        (q56.run i))⟩, q54 (q56.run i)⟩, q57 i⟩) q61 q64 :); (Transfer.doneBase q56.stage _ q65 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q50 _ _ s q51 q52 q53))) q66 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q50 _ _ _ _ (@Transfer.Prog.models_push q50 (PUnit.{1}) _ _ _ s _ q51
        (@Transfer.Prog.models_empty q50) q52)) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 (Type 2) Alphabet) q70 :)
      have q73 := Transfer.doneClose _ _ q72
      let q74 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Socket ρ.1.2) (fun ρ => Bool → Alphabet.Socket ρ.1.1.2) (fun ρ b => if b = true then ρ.1.2 else ρ.2) q48 q49 q73
      have q105 := fun (q87 : ShelfModel.Stage) => have q103 := (fun (q88 : ShelfModel.Sample → Alphabet) (q89 : Rep q87 s q88) => have q101 := (fun (q90 : ShelfModel.Sample → Type) (q91 : Rep q87 q17 q90) => have q100 := (fun
        (q92 : Reidx q87) (q93 : (i : ShelfModel.Sample) → q90 (q92.run i)) (q94 : Rep q92.stage (std false) q93) => have q95 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q88 (q92.run i))
        (@Transfer.Prog.models_empty q92.stage) (Rep.reidx q89 q92) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => q90 (q92.run i)) q95 (Rep.reidx q91 q92) :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q17 _ (std false) _ q93 q96 q94 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q95 :); have q99 := (@Transfer.Prog.fits q92.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × Type) × ρ.2) (fun ρ => Alphabet.Socket ρ.1.1.2) (fun ρ => Alphabet.channel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × Type) (fun ρ => ρ.2) q17
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q17) (std false)) q7 (fun i => ⟨⟨⟨PUnit.unit, q88
        (q92.run i)⟩, q90 (q92.run i)⟩, q93 i⟩) q97 q98 :); (Transfer.doneBase q92.stage _ q99 :) :); (Transfer.discharge _ _ _ _ _ q91 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 1) Type) q101 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 2) Alphabet) q103 :)
      have q133 := fun (q115 : ShelfModel.Stage) => have q131 := (fun (q116 : ShelfModel.Sample → Alphabet) (q117 : Rep q115 s q116) => have q129 := (fun (q118 : ShelfModel.Sample → Type) (q119 : Rep q115 q17 q118) => have q128 := (fun
        (q120 : Reidx q115) (q121 : (i : ShelfModel.Sample) → q118 (q120.run i)) (q122 : Rep q120.stage (std true) q121) => have q123 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q116 (q120.run i))
        (@Transfer.Prog.models_empty q120.stage) (Rep.reidx q117 q120) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => q118 (q120.run i)) q123 (Rep.reidx q119 q120) :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q17 _ (std true) _ q121 q124 q122 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q123 :); have q127 := (@Transfer.Prog.fits q120.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × Type) × ρ.2) (fun ρ => Alphabet.Socket ρ.1.1.2) (fun ρ => Alphabet.channel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × Type) (fun ρ => ρ.2) q17
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q17) (std true)) q7 (fun i => ⟨⟨⟨PUnit.unit, q116
        (q120.run i)⟩, q118 (q120.run i)⟩, q121 i⟩) q125 q126 :); (Transfer.doneBase q120.stage _ q127 :) :); (Transfer.discharge _ _ _ _ _ q119 q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q115
        (Type 1) Type) q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q115 (Type 2) Alphabet) q131 :)
      have q150 := fun (q1 : ShelfModel.Stage) => have q148 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q146 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run i)))
        (q6 : Rep q4.stage k q5) => have q144 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q11 :);
        have q143 := (fun (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q8.run (q13.run i))))) (q15 : Rep q13.stage f q14) => have q83 := (fun (q16 : Obj.El q17) (q18 : Reidx q13.stage)
        (q19 : ShelfModel.Sample → Bool) (q20 : Rep q18.stage q16 q19) => have q39 := (fun (q21 : ShelfModel.Stage) => have q37 := (fun (q22 : ShelfModel.Sample → Alphabet) (q23 : Rep q21 s q22) => have q35 := (fun
        (q24 : ShelfModel.Sample → Type) (q25 : Rep q21 q17 q24) => have q34 := (fun (q26 : Reidx q21) (q27 : (i : ShelfModel.Sample) → q24 (q26.run i)) (q28 : Rep q26.stage q16 q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) (fixed Alphabet) _ s _ (fun i => q22 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q23 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => q24
        (q26.run i)) q29 (Rep.reidx q25 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q17 _ q16 _ q27 q30 q28 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q29 :);
        have q33 := (@Transfer.Prog.fits q26.stage ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × Type) × ρ.2) (fun ρ => Alphabet.Socket ρ.1.1.2) (fun ρ => Alphabet.channel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Alphabet) × Type) (fun ρ => ρ.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) q17) q16) q7 (fun i => ⟨⟨⟨PUnit.unit, q22 (q26.run i)⟩, q24 (q26.run i)⟩, q27 i⟩) q31 q32 :); (Transfer.doneBase q26.stage _ q33 :) :); (Transfer.discharge _ _ _ _ _ q25 q34 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) Type) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Alphabet) q37 :) :); have q40 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q8) q13) q18 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q13.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q40 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => Bool) q41 (@Transfer.tr_std q18.stage Type Bool) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2) q17 _ q16 _ q19 q42 q20 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q43 :); have q45 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (channel s q16) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q13.run (q18.run i))))⟩) (fun i => Alphabet.channel (q2 (q4.run (q8.run (q13.run
        (q18.run i))))) Bool (q19 i)) q41 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.1.2) q7 _ k _ (fun i => q5 (q8.run (q13.run (q18.run i)))) q45 (@Rep.reidx _ q7 _ k _ (@Rep.reidx _ q7 _ k _
        (@Rep.reidx _ q7 _ k q5 q6 q8) q13) q18) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.comp._proof_1 s k (channel s q16)) _ q46 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q7 _ i _
        (fun i => q9 (q13.run (q18.run i))) q41 (@Rep.reidx _ q7 _ i _ (@Rep.reidx _ q7 _ i q9 q10 q13) q18) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.1.2) q7 _ f _ (fun i => q14 (q18.run i)) q75
        (Rep.reidx q15 q18) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => Bool) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Type Bool) :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Alphabet.Socket (q2 (q4.run (q8.run (q13.run (q18.run i)))))) q77 (@Transfer.Prog.rep_readType _ _ _ _ _ q41) :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q49 _ q74 _ (fun i b => if b = true then q9 (q13.run (q18.run i)) else q14 (q18.run i)) q78 (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q76) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q17 _ q16 _ q19 q79 q20 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 q7 q74 q16) _ q80 :); (Transfer.tr_eq _ _ (Socket.comp k (channel s q16))
        (ieval q74 q16) _ _ q47 q81 :) :); have q84 := (@Transfer.tr_all q13.stage q17 (fun i => Bool) (fun i => Socket.comp k (channel s i) = ieval q74 i) (fun i i_1 => Function.Embedding.trans (Alphabet.channel (q2 (q4.run (q8.run
        (q13.run i)))) Bool i_1) (q5 (q8.run (q13.run i))) = if i_1 = true then q9 (q13.run i) else q14 i) (@Transfer.tr_std q13.stage Type Bool) q83 :); have q142 := (fun (q85 : Reidx q13.stage) (q86 : ∀ (i : ShelfModel.Sample)
        (i_1 : Bool), Function.Embedding.trans (Alphabet.channel (q2 (q4.run (q8.run (q13.run (q85.run i))))) Bool i_1) (q5 (q8.run (q13.run (q85.run i)))) = if i_1 = true then q9 (q13.run (q85.run i)) else q14 (q85.run i)) =>
        have q106 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q13) q85 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q13.run (q85.run i)))))
        (@Transfer.Prog.models_empty q85.stage) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => Bool) q107 (@Transfer.tr_std q85.stage Type Bool) :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q17 _ (std false) _ (fun i => false) q108 (@Transfer.tr_std q85.stage Bool false) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q105) _ q109 :);
        have q111 := (@Transfer.Prog.models_push q85.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (L s) (fun i =>
        ⟨PUnit.unit, q2 (q4.run (q8.run (q13.run (q85.run i))))⟩) (fun i => Alphabet.channel (q2 (q4.run (q8.run (q13.run (q85.run i))))) Bool false) q107 q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Socket ρ.1.2) q7 _ k _ (fun i => q5 (q8.run (q13.run (q85.run i)))) q111 (@Rep.reidx _ q7 _ k _ (@Rep.reidx _ q7 _ k _ (@Rep.reidx _ q7 _ k q5 q6 q8) q13) q85) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Socket.comp._proof_1 s k (L s)) _ q112 :); have q114 := (Transfer.tr_eq _ _ (Socket.comp k (L s)) _ _ _ q113 (@Rep.reidx _ q7 _ f q14 q15 q85) :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q133) _
        (@Transfer.Prog.models_push _ _ _ q17 _ _ _ _ q108 (@Transfer.tr_std _ Bool _)) :); have q135 := (@Transfer.Prog.models_push q85.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (R s) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q13.run (q85.run i))))⟩) (fun i => Alphabet.channel (q2 (q4.run (q8.run (q13.run
        (q85.run i))))) Bool true) q107 q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.1.2) q7 _ k _ (fun i => q5 (q8.run (q13.run (q85.run i)))) q135 (@Rep.reidx _ q7 _ k _ (@Rep.reidx _ q7 _ k _
        (@Rep.reidx _ q7 _ k q5 q6 q8) q13) q85) :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.comp._proof_1 s k (R s)) _ q136 :); have q138 := (Transfer.tr_eq _ _ (Socket.comp k (R s)) _ _ _ q137 (@Rep.reidx _ q7 _ i _
        (@Rep.reidx _ q7 _ i q9 q10 q13) q85) :); have q140 := (fun (q139 : ShelfModel.Sample) => q0 _ (q86 q139) :); have q141 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q114 q138) q140 :); (Transfer.doneBase q85.stage _ q141 :) :);
        (Transfer.dischargeProof _ _ _ e _ q84 q142 :) :); (Transfer.discharge _ _ q7 _ _ q12 q143 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q144 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
        (@Transfer.Prog.models_empty q1) q3)) q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q148 :)
      exact Transfer.doneClose _ _ q150); clear s from_pair f i h F k e; intro s k i f e); exact ⟨e false,e true⟩

/-- Repackage the contents of a socket and the remainder in the right
and left halves resp. -/
theorem socket_split (i : Socket s) :
    ∃ k : Socket s, k.comp i = R s ∧ ∀ j ∈ i.rangeᶜ, k j = L s j := by
  classical
  generalize hL : L s = l
  generalize hR : R s = r
  have : l.Apart r := hL ▸ hR ▸ LR
  (suffices q0 : ∀ {x8 : Alphabet}, ∀ (x9 : Alphabet.Socket x8), ∀ (x10 : Alphabet.Socket x8), (∀ ⦃i : Alphabet.Store x8⦄, i ∈ Set.range (DFunLike.coe x9) → i ∈ (Set.range (DFunLike.coe x10))ᶜ) → ∀ (x12 : Alphabet.Socket x8), @Exists
     (Alphabet.Socket x8) (fun (k : Alphabet.Socket x8) => @And (@Eq (Alphabet.Socket x8) (Function.Embedding.trans x12 k) x10) (∀ j ∈ (Set.range (DFunLike.coe x12))ᶜ, DFunLike.coe k j = DFunLike.coe x9 j)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := sockets s
      have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q79 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run i)))
        (q6 : Rep q4.stage l q5) => have q77 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage r q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q11 :);
        have q28 := (fun (q13 : Store s) (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q8.run (q14.run i))))) (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Socket.range._proof_1 s l) _ (@Transfer.Prog.models_push _ _ _ q7 _ l _ _ q17 (@Rep.reidx _ q7 _ l _ (@Rep.reidx _ q7 _ l q5 q6 q8) q14)) :); have q19 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
        Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Socket.range l) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q14.run i)))⟩) (fun i => Set.range
        (DFunLike.coe (q5 (q8.run (q14.run i))))) q17 q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q13 _ q15 q19 q16 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.range._proof_1 s r) _ (@Transfer.Prog.models_push _ _ _ q7 _ r _ _ q17 (@Rep.reidx _ q7 _ r q9 q10 q14)) :);
        have q23 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s)
        (Socket.range r) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q14.run i)))⟩) (fun i => Set.range (DFunLike.coe (q9 (q14.run i)))) q17 q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instComplRegion._proof_1 s
        (Socket.range r)) _ q23 :); have q25 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) ((Socket.range r)ᶜ) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q14.run i)))⟩) (fun i => (Set.range (DFunLike.coe (q9 (q14.run i))))ᶜ) q17 q24 :); have q26 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q13 _ q15 q25 q16 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q26 :); (Transfer.tr_arrow _ _ _ _ q21 q27 :) :); have q29 := (Transfer.tr_all (stores s) _
        (fun ⦃i⦄ => i ∈ Socket.range l → i ∈ (Socket.range r)ᶜ) (fun i ⦃i_1⦄ => i_1 ∈ Set.range (DFunLike.coe (q5 (q8.run i))) → i_1 ∈ (Set.range (DFunLike.coe (q9 i)))ᶜ) q12 q28 :); have q76 := (fun (q30 : Reidx q8.stage)
        (q31 : ∀ (i : ShelfModel.Sample) ⦃i_1 : Alphabet.Store (q2 (q4.run (q8.run (q30.run i))))⦄, i_1 ∈ Set.range (DFunLike.coe (q5 (q8.run (q30.run i)))) → i_1 ∈ (Set.range (DFunLike.coe (q9 (q30.run i))))ᶜ) => have q74 := (fun
        (q32 : Reidx q30.stage) (q33 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q8.run (q30.run (q32.run i)))))) (q34 : Rep q32.stage i q33) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q30) q32 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q30.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q35 :); have q37 := (Transfer.Prog.rep_readType _
        (fun ρ => Alphabet.Socket ρ.2) _ _ q36 :); have q69 := (fun (q38 : Socket s) (q39 : Reidx q32.stage) (q40 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q8.run (q30.run (q32.run (q39.run i)))))))
        (q41 : Rep q39.stage q38 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q30.run (q32.run (q39.run i)))))) (@Transfer.Prog.models_empty q39.stage)
        (@Rep.reidx _ _ _ s _ q35 q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q7 _ i _ (fun i => q33 (q39.run i)) q42 (Rep.reidx q34 q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Socket ρ.1.2) q7 _ q38 _ q40 q43 q41 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.comp._proof_1 s q38 i) _ q44 :); have q46 := (Transfer.tr_eq _ _ (Socket.comp q38 i) _ _ _ q45 (@Rep.reidx _ q7 _ r _
        (@Rep.reidx _ q7 _ r _ (@Rep.reidx _ q7 _ r q9 q10 q30) q32) q39) :); have q62 := (Rep.reidx (@Rep.reidx _ q7 _ l _ (@Rep.reidx _ q7 _ l _ (@Rep.reidx _ q7 _ l q5 q6 q8) q30) q32) q39 :); have q67 := (fun (q47 : Store s)
        (q48 : Reidx q39.stage) (q49 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q8.run (q30.run (q32.run (q39.run (q48.run i)))))))) (q50 : Rep q48.stage q47 q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q30.run (q32.run (q39.run (q48.run i))))))) (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ q35 q39) q48) :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q7 _ i _ (fun i => q33 (q39.run (q48.run i))) q51 (Rep.reidx (Rep.reidx q34 q39) q48) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Socket.range._proof_1 s i) _ q52 :); have q54 := (@Transfer.Prog.models_push q48.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) (Socket.range i) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q30.run (q32.run (q39.run (q48.run i))))))⟩) (fun i => Set.range (DFunLike.coe (q33 (q39.run (q48.run i))))) q51 q53 :);
        have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@instComplRegion._proof_1 s (Socket.range i)) _ q54 :); have q56 := (@Transfer.Prog.models_push q48.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) ((Socket.range i)ᶜ) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q30.run (q32.run (q39.run (q48.run i))))))⟩) (fun i => (Set.range (DFunLike.coe
        (q33 (q39.run (q48.run i)))))ᶜ) q51 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q47 _ q49 q56 q50 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q7 _ q38 _ (fun i => q40 (q48.run i)) q51 (@Rep.reidx _ q7 _ q38 q40 q41 q48) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2)
        (stores s) _ q47 _ q49 q59 q50 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.fn._proof_1 s q38 q47) _ q60 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q7 _ l _ (fun i => q5 (q8.run
        (q30.run (q32.run (q39.run (q48.run i)))))) q51 (Rep.reidx q62 q48) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q47 _ q49 q63 q50 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Socket.fn._proof_1 s l q47) _ q64 :); have q66 := (Transfer.tr_eq _ _ (Socket.fn q38 q47) (Socket.fn l q47) _ _ q61 q65 :); (Transfer.tr_arrow _ _ _ _ q58 q66 :) :); have q68 := (Transfer.tr_all (stores s) _ (fun j =>
        j ∈ (Socket.range i)ᶜ → Socket.fn q38 j = Socket.fn l j) (fun i j => j ∈ (Set.range (DFunLike.coe (q33 (q39.run i))))ᶜ → DFunLike.coe (q40 i) j = DFunLike.coe (q5 (q8.run (q30.run (q32.run (q39.run i))))) j)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q42) q67 :); (Transfer.tr_and _ _ _ _ q46 q68 :) :); have q70 := (Transfer.tr_ex q7 _ (fun k => Socket.comp k i = r ∧ ∀ j ∈ (Socket.range i)ᶜ, Socket.fn k j = Socket.fn l j) (fun i k =>
        Function.Embedding.trans (q33 i) k = q9 (q30.run (q32.run i)) ∧ ∀ j ∈ (Set.range (DFunLike.coe (q33 i)))ᶜ, DFunLike.coe k j = DFunLike.coe (q5 (q8.run (q30.run (q32.run i)))) j) q37 q69 :); have q72 := (fun
        (q71 : ShelfModel.Sample) => q0 _ _ (q31 (q32.run q71)) (q33 q71) :); (Transfer.doneBase q32.stage _ (Transfer.finish _ _ q70 q72) :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q4) q8) q30))) q74 :) :); (Transfer.dischargeProof _ _ _ this _ q29 q76 :) :);
        (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q77 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q81 :)
      exact Transfer.doneClose _ _ q83); clear s socket_split i l hL r hR this; intro s l r this i)
  let k (x) := if h : x ∈ Set.range i then r h.choose else l x
  have inj : Function.Injective k := by
    intro x y he; unfold k at he
    split at he <;> split at he
    · rename_i h g
      exact h.choose_spec.symm.trans ((congrArg i (r.injective he)).trans g.choose_spec)
    · exact (this (Set.mem_range_self y) ⟨_,he⟩).elim
    · exact (this (Set.mem_range_self x) ⟨_,he.symm⟩).elim
    · exact l.injective he
  refine ⟨⟨k,inj⟩, ?_, fun x m => dif_neg m⟩
  ext x
  have h := Set.mem_range_self (f := i) x
  change k (i x) = _
  unfold k; rw [dif_pos h]
  rw [i.injective h.choose_spec]
