-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Engine.Core

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

variable {s : AlphabetH} {a b : Target s}

def regions (s : AlphabetH) : NSA.Obj.{1} := Transfer.Prog.readType ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store (delta% ρ.2))) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s)
/-- A region of memory. -/
abbrev Region (s : AlphabetH) : Type 1 := regions s

instance : Membership (Store s) (Region s) := ⟨fun U j => Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Set (Alphabet.Store (delta% ρ.2))) × Alphabet.Store (delta% (delta% ρ.1).2)) (fun ρ =>
  (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Set (Alphabet.Store (delta% ρ.2))) (fun ρ => Alphabet.Store (delta% (delta% ρ.1).2)) (stores s) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store (delta% ρ.2))) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) U) j)⟩
instance : HasSubset (Region s) := ⟨fun U V => ∀ ⦃i⦄, i ∈ U → i ∈ V⟩
instance : Compl (Region s) := ⟨fun U => Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Set (Alphabet.Store (delta% ρ.2))) (fun ρ => Set (Alphabet.Store (delta% (delta% ρ.1).2))) (fun ρ => (delta% ρ.2)ᶜ) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store (delta% ρ.2))) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) U) (regions s) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Set
                                                (Alphabet.Store (q2 (q4.run i)))) (q6 : Rep q4.stage U q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i))
                                                (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) _ U _ q5 q7 q6 :);
                                                have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Set (Alphabet.Store ρ.2)) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Set (Alphabet.Store ρ.2))
                                                (fun ρ => Set (Alphabet.Store ρ.1.2)) (fun ρ => ρ.2ᶜ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                Alphabet) (fixed Alphabet) Transfer.Prog.empty s) U) (regions s) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _
                                                (regions s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q11 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q13 :)
                                              exact Transfer.doneClose _ _ q15))⟩

@[simp] theorem mem_compl {U : Region s} {i} : i ∈ Uᶜ ↔ i ∉ U := by (suffices q0 : ∀ {s : Alphabet} {U : Set (Alphabet.Store s)} {i : Alphabet.Store s}, i ∈ Uᶜ ↔ i ∉ U from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q25 := fun (q11 : ShelfModel.Stage) => have q23 := (fun (q12 : ShelfModel.Sample → Alphabet) (q13 : Rep q11 s q12) => have q21 := (fun (q14 : Reidx q11)
                                                                          (q15 : (i : ShelfModel.Sample) → Set (Alphabet.Store (q12 (q14.run i)))) (q16 : Rep q14.stage U q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                          (fixed Alphabet) _ s _ (fun i => q12 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q13 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Set (Alphabet.Store ρ.2)) (regions s) _ U _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Set (Alphabet.Store ρ.2)) _ _ q17 :);
                                                                          have q20 := (@Transfer.Prog.fits q14.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Set (Alphabet.Store ρ.2)) (fun ρ => Set (Alphabet.Store ρ.1.2)) (fun ρ => ρ.2ᶜ)
                                                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                          (fixed Alphabet) Transfer.Prog.empty s) U) (regions s) (fun i => ⟨⟨PUnit.unit, q12 (q14.run i)⟩, q15 i⟩) q18 q19 :); (Transfer.doneBase q14.stage _ q20 :) :);
                                                                          (Transfer.discharge _ _ (regions s) _ _ (@Transfer.Prog.rep_readType q11 _ _ _ _ (@Transfer.Prog.models_push q11 (PUnit.{1}) _ _ _ s _ q12
                                                                          (@Transfer.Prog.models_empty q11) q13)) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 2) Alphabet) q23 :)
                                                                        have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q40 := (fun (q4 : Reidx q1)
                                                                          (q5 : (i : ShelfModel.Sample) → Set (Alphabet.Store (q2 (q4.run i)))) (q6 : Rep q4.stage U q5) => have q38 := (fun (q7 : Reidx q4.stage)
                                                                          (q8 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                          (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                                                          have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ (@Transfer.Prog.models_push _ _ _ _ _ U _ _ q10 (@Rep.reidx _ _ _ U q5 q6 q7)) :);
                                                                          have q27 := (Transfer.Prog.models_push _ (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) _ Uᶜ _ (fun i => (q5 (q7.run i))ᶜ) q10 q26 :);
                                                                          have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ i _ q8 q27 q9 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                          ρ.2 ∈ ρ.1.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) _ U _ (fun i => q5 (q7.run i)) q10
                                                                          (Rep.reidx q6 q7) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ i _ q8 q30 q9 :); have q32 := (Transfer.Prog.tr_readProp _
                                                                          (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q31 :); have q33 := (Transfer.tr_iff _ _ _ _ q29 (Transfer.tr_not _ _ q32) :); have q36 := (fun (q34 : ShelfModel.Sample) => @q0 (q2
                                                                          (q4.run (q7.run q34))) (q5 (q7.run q34)) (q8 q34) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q33 q36) :) :); (Transfer.discharge _ _ (stores s) _ _
                                                                          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _)
                                                                          (@Rep.reidx q1 _ _ s q2 q3 q4))) q38 :) :); (Transfer.discharge _ _ (regions s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                          (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q42 :)
                                                                        exact Transfer.doneClose _ _ q44); clear s mem_compl U i; intro s U i); rfl

@[simp] theorem compl_compl_region (U : Region s) : Uᶜᶜ = U := by (suffices q0 : ∀ {s : Alphabet} (U : Set (Alphabet.Store s)), Uᶜᶜ = U from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      let q7 := regions s
                                                                      have q22 := fun (q8 : ShelfModel.Stage) => have q20 := (fun (q9 : ShelfModel.Sample → Alphabet) (q10 : Rep q8 s q9) => have q18 := (fun (q11 : Reidx q8)
                                                                        (q12 : (i : ShelfModel.Sample) → Set (Alphabet.Store (q9 (q11.run i)))) (q13 : Rep q11.stage Uᶜ q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                        (fixed Alphabet) _ s _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Set
                                                                        (Alphabet.Store ρ.2)) q7 _ Uᶜ _ q12 q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Set (Alphabet.Store ρ.2)) _ _ q14 :);
                                                                        have q17 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Set (Alphabet.Store ρ.2)) (fun ρ => Set (Alphabet.Store ρ.1.2)) (fun ρ => ρ.2ᶜ)
                                                                        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                        (fixed Alphabet) Transfer.Prog.empty s) Uᶜ) q7 (fun i => ⟨⟨PUnit.unit, q9 (q11.run i)⟩, q12 i⟩) q15 q16 :); (Transfer.doneBase q11.stage _ q17 :) :);
                                                                        (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ s _ q9
                                                                        (@Transfer.Prog.models_empty q8) q10)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 2) Alphabet) q20 :)
                                                                      have q38 := fun (q24 : ShelfModel.Stage) => have q36 := (fun (q25 : ShelfModel.Sample → Alphabet) (q26 : Rep q24 s q25) => have q34 := (fun (q27 : Reidx q24)
                                                                        (q28 : (i : ShelfModel.Sample) → Set (Alphabet.Store (q25 (q27.run i)))) (q29 : Rep q27.stage U q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                        (fixed Alphabet) _ s _ (fun i => q25 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q26 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Set
                                                                        (Alphabet.Store ρ.2)) q7 _ U _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Set (Alphabet.Store ρ.2)) _ _ q30 :);
                                                                        have q33 := (@Transfer.Prog.fits q27.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Set (Alphabet.Store ρ.2)) (fun ρ => Set (Alphabet.Store ρ.1.2)) (fun ρ => ρ.2ᶜ)
                                                                        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                        (fixed Alphabet) Transfer.Prog.empty s) U) q7 (fun i => ⟨⟨PUnit.unit, q25 (q27.run i)⟩, q28 i⟩) q31 q32 :); (Transfer.doneBase q27.stage _ q33 :) :);
                                                                        (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q24 _ _ _ _ (@Transfer.Prog.models_push q24 (PUnit.{1}) _ _ _ s _ q25
                                                                        (@Transfer.Prog.models_empty q24) q26)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 2) Alphabet) q36 :)
                                                                      have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q46 := (fun (q4 : Reidx q1)
                                                                        (q5 : (i : ShelfModel.Sample) → Set (Alphabet.Store (q2 (q4.run i)))) (q6 : Rep q4.stage U q5) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                        (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Set
                                                                        (Alphabet.Store ρ.2)) q7 _ U _ q5 q23 q6 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q39 :);
                                                                        have q41 := (Transfer.Prog.models_push _ (fun ρ => Set (Alphabet.Store ρ.2)) q7 _ Uᶜ _ (fun i => (q5 i)ᶜ) q23 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                        (Transfer.doneClose _ _ q22) _ q41 :); have q44 := (fun (q43 : ShelfModel.Sample) => @q0 (q2 (q4.run q43)) (q5 q43) :); have q45 := (Transfer.finish _ _
                                                                        (Transfer.tr_eq _ _ _ _ _ _ q42 q6) q44 :); (Transfer.doneBase q4.stage _ q45 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                                        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q46 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q48 :)
                                                                      exact Transfer.doneClose _ _ q50); clear s compl_compl_region U; intro s U); simp

theorem flip_compl {U V : Region s} (h : U ⊆ Vᶜ) : V ⊆ Uᶜ :=
  fun _ v => mem_compl.mpr (fun u => mem_compl.mp (h u) v)

def Socket.fn (f : Socket s) (j : Store s) : Store s := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket (delta% ρ.2)) × Alphabet.Store (delta% (delta% ρ.1).2)) (fun ρ => Alphabet.Store
  (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => DFunLike.coe (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket (delta% ρ.2)) (fun ρ => Alphabet.Store (delta% (delta% ρ.1).2))
  (stores s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket (delta% ρ.2)) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) f) j) (stores s) (by
                                                            (set_option backward.isDefEq.respectTransparency false in
                                                             have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q17 := (fun (q4 : Reidx q1)
                                                               (q5 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q15 := (fun (q7 : Reidx q4.stage)
                                                               (q8 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage j q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                               (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _
                                                               (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2)
                                                               (stores s) _ j _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q10 :); have q14 := (@Transfer.Prog.fits q7.stage
                                                               ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Store ρ.1.2) (fun ρ => Alphabet.Store ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push
                                                               ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Store ρ.1.2) (stores s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                               Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) f) j) (stores s) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
                                                               (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (stores s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                               (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (sockets s) _ _
                                                               (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q19 :)
                                                             exact Transfer.doneClose _ _ q21))
instance : CoeFun (Socket s) (fun _ => Store s → Store s) := ⟨Socket.fn⟩

namespace Socket
variable (f g : Socket s)

def range : Region s := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket (delta% ρ.2)) (fun ρ => Set (Alphabet.Store (delta% (delta% ρ.1).2))) (fun ρ => Set.range (DFunLike.coe (delta% ρ.2))) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket (delta% ρ.2)) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) f) (regions s) (by
                            (set_option backward.isDefEq.respectTransparency false in
                             have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Socket (q2
                               (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                               have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Set (Alphabet.Store ρ.2)) _ _ q7 :);
                               have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Set (Alphabet.Store ρ.1.2)) (fun ρ => Set.range (DFunLike.coe ρ.2)) (Transfer.Prog.push
                               ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) f) (regions s) (fun i => ⟨⟨PUnit.unit, q2
                               (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                               (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q13 :)
                             exact Transfer.doneClose _ _ q15))
theorem mem_range {j} : j ∈ f.range ↔ ∃ i, f i = j := by (suffices q0 : ∀ {s : Alphabet} (f : Alphabet.Socket s) {j : Alphabet.Store s}, j ∈ Set.range (DFunLike.coe f) ↔ ∃ i, DFunLike.coe f i = j from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             let q10 := stores s
                                                             have q26 := fun (q12 : ShelfModel.Stage) => have q24 := (fun (q13 : ShelfModel.Sample → Alphabet) (q14 : Rep q12 s q13) => have q22 := (fun (q15 : Reidx q12)
                                                               (q16 : (i : ShelfModel.Sample) → Alphabet.Socket (q13 (q15.run i))) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                               (fixed Alphabet) _ s _ (fun i => q13 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q14 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Alphabet.Socket ρ.2) (sockets s) _ f _ q16 q18 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Set (Alphabet.Store ρ.2)) _ _ q18 :);
                                                               have q21 := (@Transfer.Prog.fits q15.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Set (Alphabet.Store ρ.1.2)) (fun ρ => Set.range (DFunLike.coe ρ.2))
                                                               (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                               (fixed Alphabet) Transfer.Prog.empty s) f) (regions s) (fun i => ⟨⟨PUnit.unit, q13 (q15.run i)⟩, q16 i⟩) q19 q20 :); (Transfer.doneBase q15.stage _ q21 :) :);
                                                               (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ s _ q13
                                                               (@Transfer.Prog.models_empty q12) q14)) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 2) Alphabet) q24 :)
                                                             have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q69 := (fun (q4 : Reidx q1)
                                                               (q5 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q67 := (fun (q7 : Reidx q4.stage)
                                                               (q8 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage j q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                               (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                                               have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q11 (@Rep.reidx _ _ _ f q5 q6 q7)) :);
                                                               have q28 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                               (fixed Alphabet) Transfer.Prog.empty s) (range f) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run i))⟩) (fun i => Set.range (DFunLike.coe (q5 (q7.run i)))) q11 q27 :);
                                                               have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q10 _ j _ q8 q28 q9 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q29 :);
                                                               have q61 := (fun (q31 : Store s) (q32 : Reidx q7.stage) (q33 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q7.run (q32.run i))))) (q34 : Rep q32.stage q31 q33) =>
                                                               have q55 := (fun (q35 : ShelfModel.Stage) => have q53 := (fun (q36 : ShelfModel.Sample → Alphabet) (q37 : Rep q35 s q36) => have q51 := (fun (q38 : Reidx q35)
                                                               (q39 : (i : ShelfModel.Sample) → Alphabet.Socket (q36 (q38.run i))) (q40 : Rep q38.stage f q39) => have q49 := (fun (q41 : Reidx q38.stage)
                                                               (q42 : (i : ShelfModel.Sample) → Alphabet.Store (q36 (q38.run (q41.run i)))) (q43 : Rep q41.stage q31 q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                               (fixed Alphabet) _ s _ (fun i => q36 (q38.run (q41.run i))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q37 q38) q41) :);
                                                               have q45 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ (fun i => q39 (q41.run i)) q44 (Rep.reidx q40 q41) :);
                                                               have q46 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q10 _ q31 _ q42 q45 q43 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               Alphabet.Store ρ.2) _ _ q44 :); have q48 := (@Transfer.Prog.fits q41.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Store ρ.1.2) (fun ρ =>
                                                               Alphabet.Store ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Store ρ.1.2) q10
                                                               (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                               (fixed Alphabet) Transfer.Prog.empty s) f) q31) q10 (fun i => ⟨⟨⟨PUnit.unit, q36 (q38.run (q41.run i))⟩, q39 (q41.run i)⟩, q42 i⟩) q46 q47 :);
                                                               (Transfer.doneBase q41.stage _ q48 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
                                                               (@Transfer.Prog.models_empty _) (@Rep.reidx q35 _ _ s q36 q37 q38))) q49 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType q35 _ _ _ _
                                                               (@Transfer.Prog.models_push q35 (PUnit.{1}) _ _ _ s _ q36 (@Transfer.Prog.models_empty q35) q37)) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35
                                                               (Type 2) Alphabet) q53 :) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q7.run (q32.run i))))
                                                               (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q32) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2)
                                                               (sockets s) _ f _ (fun i => q5 (q7.run (q32.run i))) q56 (Rep.reidx (Rep.reidx q6 q7) q32) :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Alphabet.Store ρ.1.2) q10 _ q31 _ q33 q57 q34 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ q58 :); (Transfer.tr_eq _ _ (fn f q31) _ _ _ q59
                                                               (Rep.reidx q9 q32) :) :); have q62 := (Transfer.tr_ex q10 _ (fun i => fn f i = j) (fun i i_1 => DFunLike.coe (q5 (q7.run i)) i_1 = q8 i)
                                                               (@Transfer.Prog.rep_readType _ _ _ _ _ q11) q61 :); have q65 := (fun (q63 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q63))) (q5 (q7.run q63)) (q8 q63) :);
                                                               have q66 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q30 q62) q65 :); (Transfer.doneBase q7.stage _ q66 :) :); (Transfer.discharge _ _ q10 _ _
                                                               (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q67 :) :);
                                                               (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                                               (@Transfer.Prog.models_empty q1) q3)) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q71 :)
                                                             exact Transfer.doneClose _ _ q73); clear s f mem_range j; intro s f j); rfl
@[simp] theorem mem (i) : f i ∈ f.range := f.mem_range.mpr ⟨_,rfl⟩

def comp : Socket s := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket (delta% ρ.2)) × Alphabet.Socket (delta% (delta% ρ.1).2)) (fun ρ => Alphabet.Store (delta% (delta% (delta% ρ.1).1).2) ↪ Alphabet.Store
  (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Function.Embedding.trans (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket (delta% ρ.2)) (fun ρ => Alphabet.Socket
  (delta% (delta% ρ.1).2)) (sockets s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket (delta% ρ.2)) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) g) f)
  (sockets s) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Socket (q2
                              (q4.run i))) (q6 : Rep q4.stage g q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage f q8) =>
                              have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                              have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ g _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                              Alphabet.Socket ρ.1.2) (sockets s) _ f _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q10 :); have q14 := (@Transfer.Prog.fits q7.stage
                              ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Socket ρ.1.2) (fun ρ => Alphabet.Store ρ.1.1.2 ↪ Alphabet.Store ρ.1.1.2) (fun ρ => Function.Embedding.trans ρ.1.2 ρ.2)
                              (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Socket ρ.1.2) (sockets s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2)
                              (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) g) f) (sockets s) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :);
                              (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _)
                              (@Rep.reidx q1 _ _ s q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                              (@Transfer.Prog.models_empty q1) q3)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q19 :)
                            exact Transfer.doneClose _ _ q21))
@[simp] theorem comp_apply (i) : f.comp g i = f (g i) := by (suffices q0 : ∀ {s : Alphabet} (g f : Alphabet.Socket s) (i : Alphabet.Store s), DFunLike.coe (Function.Embedding.trans g f) i = DFunLike.coe f (DFunLike.coe g i) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q4 := fixed Alphabet
                                                                let q8 := sockets s
                                                                let q17 := stores s
                                                                have q38 := fun (q18 : ShelfModel.Stage) => have q36 := (fun (q19 : ShelfModel.Sample → Alphabet) (q20 : Rep q18 s q19) => have q34 := (fun (q21 : Reidx q18)
                                                                  (q22 : (i : ShelfModel.Sample) → Alphabet.Socket (q19 (q21.run i))) (q23 : Rep q21.stage (comp f g) q22) => have q32 := (fun (q24 : Reidx q21.stage)
                                                                  (q25 : (i : ShelfModel.Sample) → Alphabet.Store (q19 (q21.run (q24.run i)))) (q26 : Rep q24.stage i q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Alphabet) q4 _ s _ (fun i => q19 (q21.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q20 q21) q24) :);
                                                                  have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q8 _ (comp f g) _ (fun i => q22 (q24.run i)) q27 (Rep.reidx q23 q24) :);
                                                                  have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q17 _ i _ q25 q28 q26 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  Alphabet.Store ρ.2) _ _ q27 :); have q31 := (@Transfer.Prog.fits q24.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Store ρ.1.2) (fun ρ =>
                                                                  Alphabet.Store ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Store ρ.1.2) q17
                                                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s)
                                                                  (comp f g)) i) q17 (fun i => ⟨⟨⟨PUnit.unit, q19 (q21.run (q24.run i))⟩, q22 (q24.run i)⟩, q25 i⟩) q29 q30 :); (Transfer.doneBase q24.stage _ q31 :) :);
                                                                  (Transfer.discharge _ _ q17 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _)
                                                                  (@Rep.reidx q18 q4 _ s q19 q20 q21))) q32 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q18 _ _ _ _ (@Transfer.Prog.models_push q18
                                                                  (PUnit.{1}) _ q4 _ s _ q19 (@Transfer.Prog.models_empty q18) q20)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 2) Alphabet) q36 :)
                                                                have q60 := fun (q40 : ShelfModel.Stage) => have q58 := (fun (q41 : ShelfModel.Sample → Alphabet) (q42 : Rep q40 s q41) => have q56 := (fun (q43 : Reidx q40)
                                                                  (q44 : (i : ShelfModel.Sample) → Alphabet.Socket (q41 (q43.run i))) (q45 : Rep q43.stage g q44) => have q54 := (fun (q46 : Reidx q43.stage)
                                                                  (q47 : (i : ShelfModel.Sample) → Alphabet.Socket (q41 (q43.run (q46.run i)))) (q48 : Rep q46.stage f q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Alphabet) q4 _ s _ (fun i => q41 (q43.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q42 q43) q46) :);
                                                                  have q50 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q8 _ g _ (fun i => q44 (q46.run i)) q49 (Rep.reidx q45 q46) :);
                                                                  have q51 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.1.2) q8 _ f _ q47 q50 q48 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  Alphabet.Socket ρ.2) _ _ q49 :); have q53 := (@Transfer.Prog.fits q46.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Socket ρ.1.2) (fun ρ =>
                                                                  Alphabet.Store ρ.1.1.2 ↪ Alphabet.Store ρ.1.1.2) (fun ρ => Function.Embedding.trans ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2)
                                                                  (fun ρ => Alphabet.Socket ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                  Alphabet) q4 Transfer.Prog.empty s) g) f) q8 (fun i => ⟨⟨⟨PUnit.unit, q41 (q43.run (q46.run i))⟩, q44 (q46.run i)⟩, q47 i⟩) q51 q52 :);
                                                                  (Transfer.doneBase q46.stage _ q53 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _
                                                                  (@Transfer.Prog.models_empty _) (@Rep.reidx q40 q4 _ s q41 q42 q43))) q54 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q40 _ _ _ _
                                                                  (@Transfer.Prog.models_push q40 (PUnit.{1}) _ q4 _ s _ q41 (@Transfer.Prog.models_empty q40) q42)) q56 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 (Type 2) Alphabet) q58 :)
                                                                have q87 := fun (q67 : ShelfModel.Stage) => have q85 := (fun (q68 : ShelfModel.Sample → Alphabet) (q69 : Rep q67 s q68) => have q83 := (fun (q70 : Reidx q67)
                                                                  (q71 : (i : ShelfModel.Sample) → Alphabet.Socket (q68 (q70.run i))) (q72 : Rep q70.stage f q71) => have q81 := (fun (q73 : Reidx q70.stage)
                                                                  (q74 : (i : ShelfModel.Sample) → Alphabet.Store (q68 (q70.run (q73.run i)))) (q75 : Rep q73.stage (fn g i) q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Alphabet) q4 _ s _ (fun i => q68 (q70.run (q73.run i))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx (Rep.reidx q69 q70) q73) :);
                                                                  have q77 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q8 _ f _ (fun i => q71 (q73.run i)) q76 (Rep.reidx q72 q73) :);
                                                                  have q78 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q17 _ (fn g i) _ q74 q77 q75 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  Alphabet.Store ρ.2) _ _ q76 :); have q80 := (@Transfer.Prog.fits q73.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Store ρ.1.2) (fun ρ =>
                                                                  Alphabet.Store ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Store ρ.1.2) q17
                                                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) f)
                                                                  (fn g i)) q17 (fun i => ⟨⟨⟨PUnit.unit, q68 (q70.run (q73.run i))⟩, q71 (q73.run i)⟩, q74 i⟩) q78 q79 :); (Transfer.doneBase q73.stage _ q80 :) :);
                                                                  (Transfer.discharge _ _ q17 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _)
                                                                  (@Rep.reidx q67 q4 _ s q68 q69 q70))) q81 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q67 _ _ _ _ (@Transfer.Prog.models_push q67
                                                                  (PUnit.{1}) _ q4 _ s _ q68 (@Transfer.Prog.models_empty q67) q69)) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type 2) Alphabet) q85 :)
                                                                have q108 := fun (q88 : ShelfModel.Stage) => have q106 := (fun (q89 : ShelfModel.Sample → Alphabet) (q90 : Rep q88 s q89) => have q104 := (fun (q91 : Reidx q88)
                                                                  (q92 : (i : ShelfModel.Sample) → Alphabet.Socket (q89 (q91.run i))) (q93 : Rep q91.stage g q92) => have q102 := (fun (q94 : Reidx q91.stage)
                                                                  (q95 : (i : ShelfModel.Sample) → Alphabet.Store (q89 (q91.run (q94.run i)))) (q96 : Rep q94.stage i q95) => have q97 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Alphabet) q4 _ s _ (fun i => q89 (q91.run (q94.run i))) (@Transfer.Prog.models_empty q94.stage) (Rep.reidx (Rep.reidx q90 q91) q94) :);
                                                                  have q98 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q8 _ g _ (fun i => q92 (q94.run i)) q97 (Rep.reidx q93 q94) :);
                                                                  have q99 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q17 _ i _ q95 q98 q96 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  Alphabet.Store ρ.2) _ _ q97 :); have q101 := (@Transfer.Prog.fits q94.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Store ρ.1.2) (fun ρ =>
                                                                  Alphabet.Store ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Store ρ.1.2) q17
                                                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) g) i) q17
                                                                  (fun i => ⟨⟨⟨PUnit.unit, q89 (q91.run (q94.run i))⟩, q92 (q94.run i)⟩, q95 i⟩) q99 q100 :); (Transfer.doneBase q94.stage _ q101 :) :); (Transfer.discharge _ _ q17 _ _
                                                                  (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _)
                                                                  (@Rep.reidx q88 q4 _ s q89 q90 q91))) q102 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q88 _ _ _ _ (@Transfer.Prog.models_push q88
                                                                  (PUnit.{1}) _ q4 _ s _ q89 (@Transfer.Prog.models_empty q88) q90)) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q88 (Type 2) Alphabet) q106 :)
                                                                have q126 := fun (q1 : ShelfModel.Stage) => have q124 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q122 := (fun (q5 : Reidx q1)
                                                                  (q6 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q5.run i))) (q7 : Rep q5.stage g q6) => have q120 := (fun (q9 : Reidx q5.stage)
                                                                  (q10 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q5.run (q9.run i)))) (q11 : Rep q9.stage f q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _
                                                                  (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  Alphabet.Store ρ.2) _ _ q12 :); have q119 := (fun (q14 : Reidx q9.stage) (q15 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q5.run (q9.run (q14.run i)))))
                                                                  (q16 : Rep q14.stage i q15) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q9.run (q14.run i))))
                                                                  (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q8 _ g _
                                                                  (fun i => q6 (q9.run (q14.run i))) q39 (Rep.reidx (Rep.reidx q7 q9) q14) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.1.2) q8 _ f _ (fun i => q10
                                                                  (q14.run i)) q61 (Rep.reidx q11 q14) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q62 :);
                                                                  have q64 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                  Alphabet) q4 Transfer.Prog.empty s) (comp f g) (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q14.run i)))⟩) (fun i => Function.Embedding.trans (q6 (q9.run (q14.run i))) (q10
                                                                  (q14.run i))) q39 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q17 _ i _ q15 q64 q16 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (Transfer.doneClose _ _ q38) _ q65 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q17 _ i _ q15 q61 q16 :);
                                                                  have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q108) _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q8 _ f _
                                                                  (fun i => q10 (q14.run i)) q39 (Rep.reidx q11 q14) :); have q112 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ =>
                                                                  Alphabet.Store ρ.1.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                  Alphabet) q4 Transfer.Prog.empty s) f) (fn g i) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run i)))⟩, q10 (q14.run i)⟩) (fun i => DFunLike.coe (q6 (q9.run (q14.run i)))
                                                                  (q15 i)) q111 q110 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q87) _ q112 :); have q114 := (Transfer.tr_eq _ _ (fn (comp f g) i) (fn f
                                                                  (fn g i)) _ _ q66 q113 :); have q117 := (fun (q115 : ShelfModel.Sample) => @q0 (q2 (q5.run (q9.run (q14.run q115)))) (q6 (q9.run (q14.run q115))) (q10 (q14.run q115))
                                                                  (q15 q115) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q114 q117) :) :); (Transfer.discharge _ _ q17 _ _ q13 q119 :) :); (Transfer.discharge _ _ q8 _ _
                                                                  (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ s q2 q3 q5))) q120 :) :);
                                                                  (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2
                                                                  (@Transfer.Prog.models_empty q1) q3)) q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q124 :)
                                                                exact Transfer.doneClose _ _ q126); clear s f g comp_apply i; intro s g f i); rfl

def id (s : AlphabetH) : Socket s := Transfer.Prog.read ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Store (delta% ρ.2) ↪ Alphabet.Store (delta% ρ.2)) (fun ρ => Function.Embedding.refl (Alphabet.Store (delta% ρ.2)))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (sockets s) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                            (fixed Alphabet) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1
                                            ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Store ρ.2 ↪ Alphabet.Store ρ.2) (fun ρ => Function.Embedding.refl (Alphabet.Store ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                            (fixed Alphabet) Transfer.Prog.empty s) (sockets s) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q7 :)
                                          exact Transfer.doneClose _ _ q9))
@[simp] theorem id_apply (i) : id s i = i := by (suffices q0 : ∀ {s : Alphabet} (i : Alphabet.Store s), DFunLike.coe (Function.Embedding.refl (Alphabet.Store s)) i = i from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q27 := fun (q7 : ShelfModel.Stage) => have q25 := (fun (q8 : ShelfModel.Sample → Alphabet) (q9 : Rep q7 s q8) => have q23 := (fun (q10 : Reidx q7)
                                                      (q11 : (i : ShelfModel.Sample) → Alphabet.Socket (q8 (q10.run i))) (q12 : Rep q10.stage (id s) q11) => have q21 := (fun (q13 : Reidx q10.stage)
                                                      (q14 : (i : ShelfModel.Sample) → Alphabet.Store (q8 (q10.run (q13.run i)))) (q15 : Rep q13.stage i q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                      (fixed Alphabet) _ s _ (fun i => q8 (q10.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q9 q10) q13) :); have q17 := (Transfer.Prog.models_push _
                                                      (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ (id s) _ (fun i => q11 (q13.run i)) q16 (Rep.reidx q12 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2)
                                                      (stores s) _ i _ q14 q17 q15 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q16 :); have q20 := (@Transfer.Prog.fits q13.stage
                                                      ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Store ρ.1.2) (fun ρ => Alphabet.Store ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push
                                                      ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Store ρ.1.2) (stores s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2)
                                                      (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (id s)) i) (stores s) (fun i => ⟨⟨⟨PUnit.unit, q8 (q10.run (q13.run i))⟩, q11
                                                      (q13.run i)⟩, q14 i⟩) q18 q19 :); (Transfer.doneBase q13.stage _ q20 :) :); (Transfer.discharge _ _ (stores s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                      (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q7 _ _ s q8 q9 q10))) q21 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _
                                                      (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ s _ q8 (@Transfer.Prog.models_empty q7) q9)) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Alphabet) q25 :)
                                                    have q37 := fun (q29 : ShelfModel.Stage) => have q35 := (fun (q30 : ShelfModel.Sample → Alphabet) (q31 : Rep q29 s q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                      (fixed Alphabet) _ s _ q30 (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q32 :);
                                                      have q34 := (@Transfer.Prog.fits q29 ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Store ρ.2 ↪ Alphabet.Store ρ.2) (fun ρ => Function.Embedding.refl (Alphabet.Store ρ.2))
                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (sockets s) (fun i => ⟨PUnit.unit, q30 i⟩) q32 q33 :); (Transfer.doneBase q29 _ q34 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Alphabet) q35 :)
                                                    have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q45 := (fun (q4 : Reidx q1)
                                                      (q5 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run i))) (q6 : Rep q4.stage i q5) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i =>
                                                      q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q28 :);
                                                      have q39 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                      (fixed Alphabet) Transfer.Prog.empty s) (id s) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Function.Embedding.refl (Alphabet.Store (q2 (q4.run i)))) q28 q38 :);
                                                      have q40 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ i _ q5 q39 q6 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (Transfer.doneClose _ _ q27) _ q40 :); have q43 := (fun (q42 : ShelfModel.Sample) => @q0 (q2 (q4.run q42)) (q5 q42) :); have q44 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (fn
                                                      (id s) i) _ _ _ q41 q6) q43 :); (Transfer.doneBase q4.stage _ q44 :) :); (Transfer.discharge _ _ (stores s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                      (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q47 :)
                                                    exact Transfer.doneClose _ _ q49); clear s id_apply i; intro s i); rfl

theorem injective : Function.Injective f := by
  intro x y h
  (suffices q0 : ∀ {s : Alphabet} (f : Alphabet.Socket s) ⦃x y : Alphabet.Store s⦄, DFunLike.coe f x = DFunLike.coe f y → x = y from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := stores s
      have q36 := fun (q16 : ShelfModel.Stage) => have q34 := (fun (q17 : ShelfModel.Sample → Alphabet) (q18 : Rep q16 s q17) => have q32 := (fun (q19 : Reidx q16) (q20 : (i : ShelfModel.Sample) → Alphabet.Socket (q17 (q19.run i)))
        (q21 : Rep q19.stage f q20) => have q30 := (fun (q22 : Reidx q19.stage) (q23 : (i : ShelfModel.Sample) → Alphabet.Store (q17 (q19.run (q22.run i)))) (q24 : Rep q22.stage x q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) (fixed Alphabet) _ s _ (fun i => q17 (q19.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q18 q19) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2)
        (sockets s) _ f _ (fun i => q20 (q22.run i)) q25 (Rep.reidx q21 q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q10 _ x _ q23 q26 q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Store ρ.2) _ _ q25 :); have q29 := (@Transfer.Prog.fits q22.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Store ρ.1.2) (fun ρ => Alphabet.Store ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Store ρ.1.2) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) f) x) q10 (fun i => ⟨⟨⟨PUnit.unit, q17 (q19.run (q22.run i))⟩, q20 (q22.run i)⟩, q23 i⟩) q27 q28 :); (Transfer.doneBase q22.stage _ q29 :) :);
        (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q16 _ _ s q17 q18 q19))) q30 :) :); (Transfer.discharge _ _
        (sockets s) _ _ (@Transfer.Prog.rep_readType q16 _ _ _ _ (@Transfer.Prog.models_push q16 (PUnit.{1}) _ _ _ s _ q17 (@Transfer.Prog.models_empty q16) q18)) q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 2) Alphabet) q34 :)
      have q61 := fun (q41 : ShelfModel.Stage) => have q59 := (fun (q42 : ShelfModel.Sample → Alphabet) (q43 : Rep q41 s q42) => have q57 := (fun (q44 : Reidx q41) (q45 : (i : ShelfModel.Sample) → Alphabet.Socket (q42 (q44.run i)))
        (q46 : Rep q44.stage f q45) => have q55 := (fun (q47 : Reidx q44.stage) (q48 : (i : ShelfModel.Sample) → Alphabet.Store (q42 (q44.run (q47.run i)))) (q49 : Rep q47.stage y q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) (fixed Alphabet) _ s _ (fun i => q42 (q44.run (q47.run i))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q43 q44) q47) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2)
        (sockets s) _ f _ (fun i => q45 (q47.run i)) q50 (Rep.reidx q46 q47) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q10 _ y _ q48 q51 q49 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Store ρ.2) _ _ q50 :); have q54 := (@Transfer.Prog.fits q47.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Store ρ.1.2) (fun ρ => Alphabet.Store ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Store ρ.1.2) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) f) y) q10 (fun i => ⟨⟨⟨PUnit.unit, q42 (q44.run (q47.run i))⟩, q45 (q47.run i)⟩, q48 i⟩) q52 q53 :); (Transfer.doneBase q47.stage _ q54 :) :);
        (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q41 _ _ s q42 q43 q44))) q55 :) :); (Transfer.discharge _ _
        (sockets s) _ _ (@Transfer.Prog.rep_readType q41 _ _ _ _ (@Transfer.Prog.models_push q41 (PUnit.{1}) _ _ _ s _ q42 (@Transfer.Prog.models_empty q41) q43)) q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type 2) Alphabet) q59 :)
      have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q74 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run i)))
        (q6 : Rep q4.stage f q5) => have q72 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage x q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q11 :);
        have q71 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q7.run (q13.run i))))) (q15 : Rep q13.stage y q14) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2)
        (sockets s) _ f _ (fun i => q5 (q7.run (q13.run i))) q37 (Rep.reidx (Rep.reidx q6 q7) q13) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q10 _ x _ (fun i => q8 (q13.run i)) q38 (Rep.reidx q9 q13) :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q39 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q10 _ y _ q14 q38 q15 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q61) _ q62 :); have q69 := (fun (q64 : Reidx q13.stage) (q65 : ∀ (i : ShelfModel.Sample), DFunLike.coe (q5 (q7.run (q13.run (q64.run i)))) (q8 (q13.run (q64.run i))) = DFunLike.coe (q5 (q7.run (q13.run
        (q64.run i)))) (q14 (q64.run i))) => have q67 := (fun (q66 : ShelfModel.Sample) => @q0 _ _ _ _ (q65 q66) :); have q68 := (Transfer.finish _ _ (@Transfer.tr_eq _ q10 _ x y _ _ (@Rep.reidx _ q10 _ x _ (Rep.reidx q9 q13) q64)
        (@Rep.reidx _ q10 _ y q14 q15 q64)) q67 :); (Transfer.doneBase q64.stage _ q68 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_eq _ _ (fn f x) (fn f y) _ _ q40 q63) q69 :) :); (Transfer.discharge _ _ q10 _ _ q12 q71 :) :);
        (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q72 :) :); (Transfer.discharge _ _
        (sockets s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q74 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q76 :)
      exact Transfer.doneClose _ _ q78); clear s f injective x y h; intro s f x y h)
  exact f.injective h

@[ext] theorem ext (h : ∀ i, f i = g i) : f = g := by
  (suffices q0 : ∀ {s : Alphabet} (f g : Alphabet.Socket s), (∀ (i : Alphabet.Store s), DFunLike.coe f i = DFunLike.coe g i) → f = g from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := sockets s
      let q17 := stores s
      have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q78 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run i)))
        (q6 : Rep q4.stage f q5) => have q76 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage g q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q11 :);
        have q68 := (fun (q13 : Store s) (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q8.run (q14.run i))))) (q16 : Rep q14.stage q13 q15) => have q38 := (fun (q18 : ShelfModel.Stage) =>
        have q36 := (fun (q19 : ShelfModel.Sample → Alphabet) (q20 : Rep q18 s q19) => have q34 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → Alphabet.Socket (q19 (q21.run i))) (q23 : Rep q21.stage f q22) => have q32 := (fun
        (q24 : Reidx q21.stage) (q25 : (i : ShelfModel.Sample) → Alphabet.Store (q19 (q21.run (q24.run i)))) (q26 : Rep q24.stage q13 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q19
        (q21.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q20 q21) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q7 _ f _ (fun i => q22 (q24.run i)) q27
        (Rep.reidx q23 q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q17 _ q13 _ q25 q28 q26 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q27 :);
        have q31 := (@Transfer.Prog.fits q24.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Store ρ.1.2) (fun ρ => Alphabet.Store ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Store ρ.1.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) f) q13) q17 (fun i => ⟨⟨⟨PUnit.unit, q19 (q21.run (q24.run i))⟩, q22 (q24.run i)⟩, q25 i⟩) q29 q30 :); (Transfer.doneBase q24.stage _ q31 :) :); (Transfer.discharge _ _ q17 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q18 _ _ s q19 q20 q21))) q32 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q18 _ _ _ _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ s _ q19 (@Transfer.Prog.models_empty q18) q20)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18
        (Type 2) Alphabet) q36 :) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q8) q14) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q7 _ f _ (fun i => q5 (q8.run (q14.run i))) q39 (Rep.reidx (Rep.reidx q6 q8) q14) :); have q41 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet.Store ρ.1.2) q17 _ q13 _ q15 q40 q16 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q41 :); have q63 := (fun (q43 : ShelfModel.Stage) => have q61 := (fun
        (q44 : ShelfModel.Sample → Alphabet) (q45 : Rep q43 s q44) => have q59 := (fun (q46 : Reidx q43) (q47 : (i : ShelfModel.Sample) → Alphabet.Socket (q44 (q46.run i))) (q48 : Rep q46.stage g q47) => have q57 := (fun
        (q49 : Reidx q46.stage) (q50 : (i : ShelfModel.Sample) → Alphabet.Store (q44 (q46.run (q49.run i)))) (q51 : Rep q49.stage q13 q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q44
        (q46.run (q49.run i))) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx (Rep.reidx q45 q46) q49) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q7 _ g _ (fun i => q47 (q49.run i)) q52
        (Rep.reidx q48 q49) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) q17 _ q13 _ q50 q53 q51 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q52 :);
        have q56 := (@Transfer.Prog.fits q49.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Store ρ.1.2) (fun ρ => Alphabet.Store ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Store ρ.1.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) g) q13) q17 (fun i => ⟨⟨⟨PUnit.unit, q44 (q46.run (q49.run i))⟩, q47 (q49.run i)⟩, q50 i⟩) q54 q55 :); (Transfer.doneBase q49.stage _ q56 :) :); (Transfer.discharge _ _ q17 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q43 _ _ s q44 q45 q46))) q57 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q43 _ _ _ _ (@Transfer.Prog.models_push q43 (PUnit.{1}) _ _ _ s _ q44 (@Transfer.Prog.models_empty q43) q45)) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43
        (Type 2) Alphabet) q61 :) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) q7 _ g _ (fun i => q9 (q14.run i)) q39 (Rep.reidx q10 q14) :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Store ρ.1.2) q17 _ q13 _ q15 q64 q16 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q65 :); (Transfer.tr_eq _ _ (fn f q13) (fn g q13) _ _ q42 q66 :) :);
        have q69 := (@Transfer.tr_all q8.stage q17 (fun i => Alphabet.Store (q2 (q4.run (q8.run i)))) (fun i => fn f i = fn g i) (fun i i_1 => DFunLike.coe (q5 (q8.run i)) i_1 = DFunLike.coe (q9 i) i_1) q12 q68 :); have q75 := (fun
        (q70 : Reidx q8.stage) (q71 : ∀ (i : ShelfModel.Sample) (i_1 : Alphabet.Store (q2 (q4.run (q8.run (q70.run i))))), DFunLike.coe (q5 (q8.run (q70.run i))) i_1 = DFunLike.coe (q9 (q70.run i)) i_1) => have q73 := (fun
        (q72 : ShelfModel.Sample) => q0 _ _ (q71 q72) :); have q74 := (Transfer.finish _ _ (@Transfer.tr_eq _ q7 _ f g _ _ (@Rep.reidx _ q7 _ f _ (Rep.reidx q6 q8) q70) (@Rep.reidx _ q7 _ g q9 q10 q70)) q73 :);
        (Transfer.doneBase q70.stage _ q74 :) :); (Transfer.dischargeProof _ _ _ h _ q69 q75 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q76 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
        (@Transfer.Prog.models_empty q1) q3)) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q80 :)
      exact Transfer.doneClose _ _ q82); clear s f g ext h; intro s f g h); exact Function.Embedding.ext h

def Apart : Prop := f.range ⊆ g.rangeᶜ
theorem Apart.symm {f g : Socket s} (h : f.Apart g) : g.Apart f := flip_compl h

end Socket

namespace Key

def tag (k : Key s) : Tag s := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2).Tag) (fun ρ => (delta% ρ.2).tag) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
  Alphabet.Key (delta% ρ.2)) (keys s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) k) (tags s) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Key (q2
                                      (q4.run i))) (q6 : Rep q4.stage k q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                      (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.2) (keys s) _ k _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Tag) _ _ q7 :);
                                      have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key ρ.2) (fun ρ => ρ.1.2.Tag) (fun ρ => ρ.2.tag) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                      Alphabet.Key ρ.2) (keys s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) k) (tags s) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :);
                                      (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (keys s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                      (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q13 :)
                                    exact Transfer.doneClose _ _ q15))
def time (k : Key s) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).time) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key (delta% ρ.2))
  (keys s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) k) (fixed ℝ) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Key (q2
                                    (q4.run i))) (q6 : Rep q4.stage k q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                    (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.2) (keys s) _ k _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.time) _ (fixed ℝ) _ q8
                                    (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (keys s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                    (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q12 :)
                                  exact Transfer.doneClose _ _ q14))
def store (k : Key s) : Store s := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key (delta% ρ.2)) (fun ρ => Alphabet.Store (delta% (delta% ρ.1).2)) (fun ρ => (delta% ρ.2).store) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key (delta% ρ.2)) (keys s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) k) (stores s) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Key (q2
                                          (q4.run i))) (q6 : Rep q4.stage k q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                          (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.2) (keys s) _ k _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                          Alphabet.Store ρ.2) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key ρ.2) (fun ρ => Alphabet.Store ρ.1.2) (fun ρ => ρ.2.store)
                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) (keys s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) k) (stores s)
                                          (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (keys s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q13 :)
                                        exact Transfer.doneClose _ _ q15))
def rename (f : Socket s) (d : ℝˢ) (k : Key s) : Key s := Transfer.Prog.read ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket (delta% ρ.2)) × ℝ) × Alphabet.Key (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Alphabet.Key
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Alphabet.Key.rename (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket
  (delta% ρ.2)) × ℝ) (fun ρ => Alphabet.Key (delta% (delta% (delta% ρ.1).1).2)) (keys s) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket (delta% ρ.2)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket (delta% ρ.2)) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) f) d) k) (keys s) (by
                                                              (set_option backward.isDefEq.respectTransparency false in
                                                               have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q22 := (fun (q4 : Reidx q1)
                                                                 (q5 : (i : ShelfModel.Sample) → Alphabet.Key (q2 (q4.run i))) (q6 : Rep q4.stage k q5) => have q20 := (fun (q7 : Reidx q4.stage)
                                                                 (q8 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage f q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                 (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q13 := (Transfer.Prog.models_push _
                                                                 (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ q8 q12 q9 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q12 :); have q18 := (fun
                                                                 (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage d q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q10 q13 q11 :);
                                                                 have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.1.1.2) (keys s) _ k _ (fun i => q5 (q7.run i)) q14 (Rep.reidx q6 q7) :);
                                                                 have q17 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) × Alphabet.Key ρ.1.1.2) (fun ρ => Alphabet.Key ρ.1.1.1.2)
                                                                 (fun ρ => Alphabet.Key.rename ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun ρ => Alphabet.Key ρ.1.1.2)
                                                                 (keys s) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                                 Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) f) d) k) (keys s) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
                                                                 (q4.run (q7.run i))⟩, q8 i⟩, q10 i⟩, q5 (q7.run i)⟩) q15 q16 :); (Transfer.doneBase q7.stage _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                 (@Transfer.tr_std q7.stage Type ℝ) q18 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                 (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q20 :) :); (Transfer.discharge _ _ (keys s) _ _
                                                                 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q22 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q24 :)
                                                               exact Transfer.doneClose _ _ q26))

variable (f g : Socket s) (d e : ℝˢ) (k : Key s)

@[simp] theorem tag_rename : (k.rename f d).tag = k.tag := by (suffices q0 : ∀ {s : Alphabet} (f : Alphabet.Socket s) (d : ℝ) (k : Alphabet.Key s), (Alphabet.Key.rename f d k).tag = k.tag from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  let q12 := keys s
                                                                  have q27 := fun (q13 : ShelfModel.Stage) => have q25 := (fun (q14 : ShelfModel.Sample → Alphabet) (q15 : Rep q13 s q14) => have q23 := (fun (q16 : Reidx q13)
                                                                    (q17 : (i : ShelfModel.Sample) → Alphabet.Key (q14 (q16.run i))) (q18 : Rep q16.stage (rename f d k) q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                    (fixed Alphabet) _ s _ (fun i => q14 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q15 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Alphabet.Key ρ.2) q12 _ (rename f d k) _ q17 q19 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Tag) _ _ q19 :); have q22 := (@Transfer.Prog.fits q16.stage
                                                                    ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key ρ.2) (fun ρ => ρ.1.2.Tag) (fun ρ => ρ.2.tag) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                                    Alphabet.Key ρ.2) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (rename f d k)) (tags s) (fun i => ⟨⟨PUnit.unit, q14
                                                                    (q16.run i)⟩, q17 i⟩) q20 q21 :); (Transfer.doneBase q16.stage _ q22 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q13 _ _ _ _
                                                                    (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ s _ q14 (@Transfer.Prog.models_empty q13) q15)) q23 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 2) Alphabet) q25 :)
                                                                  have q54 := fun (q29 : ShelfModel.Stage) => have q52 := (fun (q30 : ShelfModel.Sample → Alphabet) (q31 : Rep q29 s q30) => have q50 := (fun (q32 : Reidx q29)
                                                                    (q33 : (i : ShelfModel.Sample) → Alphabet.Key (q30 (q32.run i))) (q34 : Rep q32.stage k q33) => have q48 := (fun (q35 : Reidx q32.stage)
                                                                    (q36 : (i : ShelfModel.Sample) → Alphabet.Socket (q30 (q32.run (q35.run i)))) (q37 : Rep q35.stage f q36) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                    (fixed Alphabet) _ s _ (fun i => q30 (q32.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q31 q32) q35) :);
                                                                    have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ q36 q40 q37 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                    Alphabet.Key ρ.2) _ _ q40 :); have q46 := (fun (q38 : ShelfModel.Sample → ℝ) (q39 : Rep q35.stage d q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                    (fixed ℝ) _ d _ q38 q41 q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.1.1.2) q12 _ k _ (fun i => q33 (q35.run i)) q42 (Rep.reidx q34 q35) :);
                                                                    have q45 := (@Transfer.Prog.fits q35.stage ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) × Alphabet.Key ρ.1.1.2) (fun ρ => Alphabet.Key ρ.1.1.1.2)
                                                                    (fun ρ => Alphabet.Key.rename ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun ρ => Alphabet.Key ρ.1.1.2) q12
                                                                    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                                    Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) f) d) k) q12 (fun i => ⟨⟨⟨⟨PUnit.unit, q30
                                                                    (q32.run (q35.run i))⟩, q36 i⟩, q38 i⟩, q33 (q35.run i)⟩) q43 q44 :); (Transfer.doneBase q35.stage _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                    (@Transfer.tr_std q35.stage Type ℝ) q46 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                    (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q29 _ _ s q30 q31 q32))) q48 :) :); (Transfer.discharge _ _ q12 _ _
                                                                    (@Transfer.Prog.rep_readType q29 _ _ _ _ (@Transfer.Prog.models_push q29 (PUnit.{1}) _ _ _ s _ q30 (@Transfer.Prog.models_empty q29) q31)) q50 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Alphabet) q52 :)
                                                                  have q75 := fun (q61 : ShelfModel.Stage) => have q73 := (fun (q62 : ShelfModel.Sample → Alphabet) (q63 : Rep q61 s q62) => have q71 := (fun (q64 : Reidx q61)
                                                                    (q65 : (i : ShelfModel.Sample) → Alphabet.Key (q62 (q64.run i))) (q66 : Rep q64.stage k q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                    (fixed Alphabet) _ s _ (fun i => q62 (q64.run i)) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx q63 q64) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Alphabet.Key ρ.2) q12 _ k _ q65 q67 q66 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Tag) _ _ q67 :); have q70 := (@Transfer.Prog.fits q64.stage
                                                                    ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key ρ.2) (fun ρ => ρ.1.2.Tag) (fun ρ => ρ.2.tag) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                                    Alphabet.Key ρ.2) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) k) (tags s) (fun i => ⟨⟨PUnit.unit, q62
                                                                    (q64.run i)⟩, q65 i⟩) q68 q69 :); (Transfer.doneBase q64.stage _ q70 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q61 _ _ _ _
                                                                    (@Transfer.Prog.models_push q61 (PUnit.{1}) _ _ _ s _ q62 (@Transfer.Prog.models_empty q61) q63)) q71 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type 2) Alphabet) q73 :)
                                                                  have q91 := fun (q1 : ShelfModel.Stage) => have q89 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q87 := (fun (q4 : Reidx q1)
                                                                    (q5 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q85 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage d q7) =>
                                                                    have q83 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → Alphabet.Key (q2 (q4.run (q9.run i)))) (q11 : Rep q9.stage k q10) =>
                                                                    have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx
                                                                    (Rep.reidx q3 q4) q9) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ (fun i => q5 (q9.run i)) q28 (Rep.reidx q6 q9) :);
                                                                    have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q7 (q9.run i)) q55 (Rep.reidx q8 q9) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Alphabet.Key ρ.1.1.2) q12 _ k _ q10 q56 q11 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q57 :);
                                                                    have q59 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                    (fixed Alphabet) Transfer.Prog.empty s) (rename f d k) (fun i => ⟨PUnit.unit, q2 (q4.run (q9.run i))⟩) (fun i => Alphabet.Key.rename (q5 (q9.run i)) (q7 (q9.run i))
                                                                    (q10 i)) q28 q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q59 :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Alphabet.Key ρ.2) q12 _ k _ q10 q28 q11 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q75) _ q76 :); have q78 := (Transfer.tr_eq _ _ (tag
                                                                    (rename f d k)) (tag k) _ _ q60 q77 :); have q81 := (fun (q79 : ShelfModel.Sample) => @q0 (q2 (q4.run (q9.run q79))) (q5 (q9.run q79)) (q7 (q9.run q79)) (q10 q79) :);
                                                                    (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q78 q81) :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                    (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                    (@Transfer.tr_std q4.stage Type ℝ) q85 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                    (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q89 :)
                                                                  exact Transfer.doneClose _ _ q91); clear s f d k tag_rename; intro s f d k); rfl
@[simp] theorem time_rename : (k.rename f d).time = k.time + d := by (suffices q0 : ∀ {s : Alphabet} (f : Alphabet.Socket s) (d : ℝ) (k : Alphabet.Key s), (Alphabet.Key.rename f d k).time = k.time + d from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         let q12 := keys s
                                                                         have q26 := fun (q13 : ShelfModel.Stage) => have q24 := (fun (q14 : ShelfModel.Sample → Alphabet) (q15 : Rep q13 s q14) => have q22 := (fun (q16 : Reidx q13)
                                                                           (q17 : (i : ShelfModel.Sample) → Alphabet.Key (q14 (q16.run i))) (q18 : Rep q16.stage (rename f d k) q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Alphabet) (fixed Alphabet) _ s _ (fun i => q14 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q15 q16) :); have q20 := (Transfer.Prog.models_push _
                                                                           (fun ρ => Alphabet.Key ρ.2) q12 _ (rename f d k) _ q17 q19 q18 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.time) _ (fixed ℝ) _ q20
                                                                           (@Transfer.tr_std q16.stage Type ℝ) :); (Transfer.doneBase q16.stage _ q21 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q13 _ _ _ _
                                                                           (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ s _ q14 (@Transfer.Prog.models_empty q13) q15)) q22 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 2) Alphabet) q24 :)
                                                                         have q53 := fun (q28 : ShelfModel.Stage) => have q51 := (fun (q29 : ShelfModel.Sample → Alphabet) (q30 : Rep q28 s q29) => have q49 := (fun (q31 : Reidx q28)
                                                                           (q32 : (i : ShelfModel.Sample) → Alphabet.Key (q29 (q31.run i))) (q33 : Rep q31.stage k q32) => have q47 := (fun (q34 : Reidx q31.stage)
                                                                           (q35 : (i : ShelfModel.Sample) → Alphabet.Socket (q29 (q31.run (q34.run i)))) (q36 : Rep q34.stage f q35) => have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Alphabet) (fixed Alphabet) _ s _ (fun i => q29 (q31.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q30 q31) q34) :);
                                                                           have q40 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ q35 q39 q36 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                           Alphabet.Key ρ.2) _ _ q39 :); have q45 := (fun (q37 : ShelfModel.Sample → ℝ) (q38 : Rep q34.stage d q37) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                           (fixed ℝ) _ d _ q37 q40 q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.1.1.2) q12 _ k _ (fun i => q32 (q34.run i)) q41
                                                                           (Rep.reidx q33 q34) :); have q44 := (@Transfer.Prog.fits q34.stage ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) × Alphabet.Key ρ.1.1.2)
                                                                           (fun ρ => Alphabet.Key ρ.1.1.1.2) (fun ρ => Alphabet.Key.rename ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                           ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun ρ => Alphabet.Key ρ.1.1.2) q12 (Transfer.Prog.push
                                                                           ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2)
                                                                           (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) f) d) k) q12 (fun i => ⟨⟨⟨⟨PUnit.unit, q29 (q31.run
                                                                           (q34.run i))⟩, q35 i⟩, q37 i⟩, q32 (q34.run i)⟩) q42 q43 :); (Transfer.doneBase q34.stage _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                           (@Transfer.tr_std q34.stage Type ℝ) q45 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                           (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q28 _ _ s q29 q30 q31))) q47 :) :); (Transfer.discharge _ _ q12 _ _
                                                                           (@Transfer.Prog.rep_readType q28 _ _ _ _ (@Transfer.Prog.models_push q28 (PUnit.{1}) _ _ _ s _ q29 (@Transfer.Prog.models_empty q28) q30)) q49 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 2) Alphabet) q51 :)
                                                                         have q73 := fun (q60 : ShelfModel.Stage) => have q71 := (fun (q61 : ShelfModel.Sample → Alphabet) (q62 : Rep q60 s q61) => have q69 := (fun (q63 : Reidx q60)
                                                                           (q64 : (i : ShelfModel.Sample) → Alphabet.Key (q61 (q63.run i))) (q65 : Rep q63.stage k q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                           (fixed Alphabet) _ s _ (fun i => q61 (q63.run i)) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx q62 q63) :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Alphabet.Key ρ.2) q12 _ k _ q64 q66 q65 :); have q68 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.time) _ (fixed ℝ) _ q67
                                                                           (@Transfer.tr_std q63.stage Type ℝ) :); (Transfer.doneBase q63.stage _ q68 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q60 _ _ _ _
                                                                           (@Transfer.Prog.models_push q60 (PUnit.{1}) _ _ _ s _ q61 (@Transfer.Prog.models_empty q60) q62)) q69 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 (Type 2) Alphabet) q71 :)
                                                                         have q92 := fun (q1 : ShelfModel.Stage) => have q90 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q88 := (fun (q4 : Reidx q1)
                                                                           (q5 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q86 := (fun (q7 : ShelfModel.Sample → ℝ)
                                                                           (q8 : Rep q4.stage d q7) => have q84 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → Alphabet.Key (q2 (q4.run (q9.run i))))
                                                                           (q11 : Rep q9.stage k q10) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q9.run i)))
                                                                           (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q4) q9) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _
                                                                           (fun i => q5 (q9.run i)) q27 (Rep.reidx q6 q9) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q7 (q9.run i)) q54
                                                                           (Rep.reidx q8 q9) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.1.1.2) q12 _ k _ q10 q55 q11 :);
                                                                           have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q56 :); have q58 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Alphabet)
                                                                           (fun ρ => Alphabet.Key ρ.2) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (rename f d k) (fun i => ⟨PUnit.unit, q2
                                                                           (q4.run (q9.run i))⟩) (fun i => Alphabet.Key.rename (q5 (q9.run i)) (q7 (q9.run i)) (q10 i)) q27 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                           (Transfer.doneClose _ _ q26) _ q58 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.2) q12 _ k _ q10 q27 q11 :);
                                                                           have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (time k) _
                                                                           (fun i => (q10 i).time) (@Transfer.Prog.models_empty q9.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q7
                                                                           (q9.run i)) q76 (Rep.reidx q8 q9) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (time k) d) _ q77 :);
                                                                           have q79 := (Transfer.tr_eq _ _ (time (rename f d k)) _ _ _ q59 q78 :); have q82 := (fun (q80 : ShelfModel.Sample) => @q0 (q2 (q4.run (q9.run q80))) (q5
                                                                           (q9.run q80)) (q7 (q9.run q80)) (q10 q80) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q79 q82) :) :); (Transfer.discharge _ _ q12 _ _
                                                                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _)
                                                                           (@Rep.reidx q1 _ _ s q2 q3 q4))) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q86 :) :); (Transfer.discharge _ _ (sockets s) _ _
                                                                           (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q88 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q90 :)
                                                                         exact Transfer.doneClose _ _ q92); clear s f d k time_rename; intro s f d k); rfl
@[simp] theorem store_rename : (k.rename f d).store = f k.store := by (suffices q0 : ∀ {s : Alphabet} (f : Alphabet.Socket s) (d : ℝ) (k : Alphabet.Key s), (Alphabet.Key.rename f d k).store = DFunLike.coe f k.store from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          let q12 := keys s
                                                                          have q27 := fun (q13 : ShelfModel.Stage) => have q25 := (fun (q14 : ShelfModel.Sample → Alphabet) (q15 : Rep q13 s q14) => have q23 := (fun (q16 : Reidx q13)
                                                                            (q17 : (i : ShelfModel.Sample) → Alphabet.Key (q14 (q16.run i))) (q18 : Rep q16.stage (rename f d k) q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            Alphabet) (fixed Alphabet) _ s _ (fun i => q14 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q15 q16) :); have q20 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Alphabet.Key ρ.2) q12 _ (rename f d k) _ q17 q19 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q19 :);
                                                                            have q22 := (@Transfer.Prog.fits q16.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key ρ.2) (fun ρ => Alphabet.Store ρ.1.2) (fun ρ => ρ.2.store)
                                                                            (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                            (fixed Alphabet) Transfer.Prog.empty s) (rename f d k)) (stores s) (fun i => ⟨⟨PUnit.unit, q14 (q16.run i)⟩, q17 i⟩) q20 q21 :);
                                                                            (Transfer.doneBase q16.stage _ q22 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q13 _ _ _ _ (@Transfer.Prog.models_push q13
                                                                            (PUnit.{1}) _ _ _ s _ q14 (@Transfer.Prog.models_empty q13) q15)) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 2) Alphabet) q25 :)
                                                                          have q54 := fun (q29 : ShelfModel.Stage) => have q52 := (fun (q30 : ShelfModel.Sample → Alphabet) (q31 : Rep q29 s q30) => have q50 := (fun (q32 : Reidx q29)
                                                                            (q33 : (i : ShelfModel.Sample) → Alphabet.Key (q30 (q32.run i))) (q34 : Rep q32.stage k q33) => have q48 := (fun (q35 : Reidx q32.stage)
                                                                            (q36 : (i : ShelfModel.Sample) → Alphabet.Socket (q30 (q32.run (q35.run i)))) (q37 : Rep q35.stage f q36) => have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            Alphabet) (fixed Alphabet) _ s _ (fun i => q30 (q32.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q31 q32) q35) :);
                                                                            have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ q36 q40 q37 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                            Alphabet.Key ρ.2) _ _ q40 :); have q46 := (fun (q38 : ShelfModel.Sample → ℝ) (q39 : Rep q35.stage d q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                            (fixed ℝ) _ d _ q38 q41 q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.1.1.2) q12 _ k _ (fun i => q33 (q35.run i)) q42
                                                                            (Rep.reidx q34 q35) :); have q45 := (@Transfer.Prog.fits q35.stage ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) × Alphabet.Key ρ.1.1.2)
                                                                            (fun ρ => Alphabet.Key ρ.1.1.1.2) (fun ρ => Alphabet.Key.rename ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                            ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun ρ => Alphabet.Key ρ.1.1.2) q12 (Transfer.Prog.push
                                                                            ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2)
                                                                            (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) f) d) k) q12 (fun i => ⟨⟨⟨⟨PUnit.unit, q30 (q32.run
                                                                            (q35.run i))⟩, q36 i⟩, q38 i⟩, q33 (q35.run i)⟩) q43 q44 :); (Transfer.doneBase q35.stage _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                            (@Transfer.tr_std q35.stage Type ℝ) q46 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                            (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q29 _ _ s q30 q31 q32))) q48 :) :); (Transfer.discharge _ _ q12 _ _
                                                                            (@Transfer.Prog.rep_readType q29 _ _ _ _ (@Transfer.Prog.models_push q29 (PUnit.{1}) _ _ _ s _ q30 (@Transfer.Prog.models_empty q29) q31)) q50 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Alphabet) q52 :)
                                                                          have q81 := fun (q61 : ShelfModel.Stage) => have q79 := (fun (q62 : ShelfModel.Sample → Alphabet) (q63 : Rep q61 s q62) => have q77 := (fun (q64 : Reidx q61)
                                                                            (q65 : (i : ShelfModel.Sample) → Alphabet.Socket (q62 (q64.run i))) (q66 : Rep q64.stage f q65) => have q75 := (fun (q67 : Reidx q64.stage)
                                                                            (q68 : (i : ShelfModel.Sample) → Alphabet.Store (q62 (q64.run (q67.run i)))) (q69 : Rep q67.stage (store k) q68) => have q70 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q62 (q64.run (q67.run i))) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx (Rep.reidx q63 q64) q67) :);
                                                                            have q71 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets s) _ f _ (fun i => q65 (q67.run i)) q70 (Rep.reidx q66 q67) :);
                                                                            have q72 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ (store k) _ q68 q71 q69 :); have q73 := (Transfer.Prog.rep_readType _
                                                                            (fun ρ => Alphabet.Store ρ.2) _ _ q70 :); have q74 := (@Transfer.Prog.fits q67.stage
                                                                            ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × Alphabet.Store ρ.1.2) (fun ρ => Alphabet.Store ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2)
                                                                            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Store ρ.1.2) (stores s) (Transfer.Prog.push
                                                                            ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) f)
                                                                            (store k)) (stores s) (fun i => ⟨⟨⟨PUnit.unit, q62 (q64.run (q67.run i))⟩, q65 (q67.run i)⟩, q68 i⟩) q72 q73 :); (Transfer.doneBase q67.stage _ q74 :) :);
                                                                            (Transfer.discharge _ _ (stores s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _)
                                                                            (@Rep.reidx q61 _ _ s q62 q63 q64))) q75 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType q61 _ _ _ _ (@Transfer.Prog.models_push q61
                                                                            (PUnit.{1}) _ _ _ s _ q62 (@Transfer.Prog.models_empty q61) q63)) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type 2) Alphabet) q79 :)
                                                                          have q96 := fun (q82 : ShelfModel.Stage) => have q94 := (fun (q83 : ShelfModel.Sample → Alphabet) (q84 : Rep q82 s q83) => have q92 := (fun (q85 : Reidx q82)
                                                                            (q86 : (i : ShelfModel.Sample) → Alphabet.Key (q83 (q85.run i))) (q87 : Rep q85.stage k q86) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                            (fixed Alphabet) _ s _ (fun i => q83 (q85.run i)) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q84 q85) :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            Alphabet.Key ρ.2) q12 _ k _ q86 q88 q87 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q88 :);
                                                                            have q91 := (@Transfer.Prog.fits q85.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key ρ.2) (fun ρ => Alphabet.Store ρ.1.2) (fun ρ => ρ.2.store)
                                                                            (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                            (fixed Alphabet) Transfer.Prog.empty s) k) (stores s) (fun i => ⟨⟨PUnit.unit, q83 (q85.run i)⟩, q86 i⟩) q89 q90 :); (Transfer.doneBase q85.stage _ q91 :) :);
                                                                            (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q82 _ _ _ _ (@Transfer.Prog.models_push q82 (PUnit.{1}) _ _ _ s _ q83
                                                                            (@Transfer.Prog.models_empty q82) q84)) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q82 (Type 2) Alphabet) q94 :)
                                                                          have q114 := fun (q1 : ShelfModel.Stage) => have q112 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q110 := (fun (q4 : Reidx q1)
                                                                            (q5 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q108 := (fun (q7 : ShelfModel.Sample → ℝ)
                                                                            (q8 : Rep q4.stage d q7) => have q106 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → Alphabet.Key (q2 (q4.run (q9.run i))))
                                                                            (q11 : Rep q9.stage k q10) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q9.run i)))
                                                                            (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q4) q9) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2)
                                                                            (sockets s) _ f _ (fun i => q5 (q9.run i)) q28 (Rep.reidx q6 q9) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q7
                                                                            (q9.run i)) q55 (Rep.reidx q8 q9) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.1.1.2) q12 _ k _ q10 q56 q11 :);
                                                                            have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q57 :); have q59 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Alphabet)
                                                                            (fun ρ => Alphabet.Key ρ.2) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (rename f d k) (fun i => ⟨PUnit.unit, q2
                                                                            (q4.run (q9.run i))⟩) (fun i => Alphabet.Key.rename (q5 (q9.run i)) (q7 (q9.run i)) (q10 i)) q28 q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                            (Transfer.doneClose _ _ q27) _ q59 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key ρ.2) q12 _ k _ q10 q28 q11 :);
                                                                            have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ q97 :); have q99 := (@Transfer.Prog.models_push q9.stage
                                                                            ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Store ρ.1.2) (stores s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                                            Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) f) (store k) (fun i => ⟨⟨PUnit.unit, q2
                                                                            (q4.run (q9.run i))⟩, q5 (q9.run i)⟩) (fun i => (q10 i).store) q55 q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q81) _ q99 :);
                                                                            have q101 := (Transfer.tr_eq _ _ (store (rename f d k)) (Socket.fn f (store k)) _ _ q60 q100 :); have q104 := (fun (q102 : ShelfModel.Sample) => @q0 (q2 (q4.run
                                                                            (q9.run q102))) (q5 (q9.run q102)) (q7 (q9.run q102)) (q10 q102) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q101 q104) :) :);
                                                                            (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _)
                                                                            (@Rep.reidx q1 _ _ s q2 q3 q4))) q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q108 :) :); (Transfer.discharge _ _
                                                                            (sockets s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q110 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q112 :)
                                                                          exact Transfer.doneClose _ _ q114); clear s f d k store_rename; intro s f d k); rfl

end Key
