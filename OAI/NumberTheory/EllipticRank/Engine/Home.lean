-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Validity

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

variable {U : Region s}

open Classical

def Region.must (U : Region s) : IPred (owners s) :=
  opack fun j => truthData (∀ D : Board s, D.Closed → U ⊆ D.area → j ∈ D)

theorem Region.mem_must :
    j ∈ U.must ↔ ∀ D : Board s, D.Closed → U ⊆ D.area → j ∈ D := by
  (suffices q0 : ∀ {s : Alphabet} {U : Set (Alphabet.Store s)} {j : Alphabet.Owner s}, (fun j => ∀ (D : Finset (Alphabet.Owner s)), (∀ j ∈ D, ∀ ⦃i : Alphabet.Owner s⦄, i ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time)
     (Function.invFun (DFunLike.coe (Alphabet.messageCode s)) j.handle).parents → i ∈ D) → (∀ ⦃i : Alphabet.Store s⦄, i ∈ U → i ∈ {x | x.owner ∈ D}) → j ∈ D) j ↔ ∀ (D : Finset
     (Alphabet.Owner s)), (∀ j ∈ D, ∀ ⦃i : Alphabet.Owner s⦄, i ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun (DFunLike.coe
     (Alphabet.messageCode s)) j.handle).parents → i ∈ D) → (∀ ⦃i : Alphabet.Store s⦄, i ∈ U → i ∈ {x | x.owner ∈ D}) → j ∈ D from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q11 := owners s
      let q26 := HFinset q11
      have q167 := fun (q1 : ShelfModel.Stage) => have q165 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q163 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Set (Alphabet.Store (q2 (q5.run i))))
        (q7 : Rep q5.stage U q6) => have q161 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q5.run (q8.run i)))) (q10 : Rep q8.stage j q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q12 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q11 _ (fun i => Alphabet.Owner (q2 (q5.run (q8.run i)))) (@Transfer.Prog.models_empty q8.stage) q13 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q14 (@Transfer.tr_std q8.stage Type Prop) :); have q85 := (fun (q16 : Obj.El q11) (q17 : Reidx q8.stage)
        (q18 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q5.run (q8.run (q17.run i))))) (q19 : Rep q17.stage q16 q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q11 _ (fun i =>
        Alphabet.Owner (q2 (q5.run (q8.run (q17.run i))))) (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q17.stage)
        (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx q3 q5) q8) q17))) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q20 :); have q83 := (fun (q22 : Board s) (q23 : Reidx q17.stage)
        (q24 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q5.run (q8.run (q17.run (q23.run i))))))) (q25 : Rep q23.stage q22 q24) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q17) q23 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run (q17.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Owner ρ.2) _ _ q28 :); have q60 := (fun (q30 : Owner s) (q31 : Reidx q23.stage) (q32 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q5.run (q8.run (q17.run (q23.run (q31.run i))))))) (q33 : Rep q31.stage q30 q32) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q11 _ (fun i => Alphabet.Owner (q2 (q5.run (q8.run (q17.run (q23.run (q31.run i))))))) (@Transfer.Prog.models_empty q31.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ s _ q27 q31))) :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) q26 _ q22 _ (fun i => q24 (q31.run i)) q34 (@Rep.reidx _ q26 _ q22 q24 q25 q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q11 _ q30 _ q32 q35 q33 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q36 :); have q45 := (@Board.tick._proof_1 s (Message.parents (Owner.readout q30)) (Owner.time q30) :); have q58 := (fun (q38 : Obj.El q11) (q39 : Reidx q31.stage) (q40 : (i : ShelfModel.Sample) → Alphabet.Owner (q2
        (q5.run (q8.run (q17.run (q23.run (q31.run (q39.run i)))))))) (q41 : Rep q39.stage q38 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run (q17.run (q23.run (q31.run
        (q39.run i))))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ s _ (@Rep.reidx _ q4 _ s _ q27 q31) q39) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q11 _ (fun i => Alphabet.Owner (q2 (q5.run (q8.run (q17.run (q23.run (q31.run (q39.run i))))))))
        (@Transfer.Prog.models_empty q39.stage) q43 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.time._proof_1 s q30) _ (@Transfer.Prog.models_push _ _ _ q11 _ q30 _ _ q42 (@Rep.reidx _ q11 _ q30 q32 q33 q39)) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Owner.time q30) _ (fun i => (q32 (q39.run i)).time) q42 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.readout._proof_2 s q30) _
        (@Transfer.Prog.models_push _ _ _ q11 _ q30 _ _ q42 (@Rep.reidx _ q11 _ q30 q32 q33 q39)) :); have q49 := (@Transfer.Prog.models_push q39.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) (Owner.readout q30) (fun i => ⟨PUnit.unit, q2 (q5.run (q8.run (q17.run (q23.run (q31.run (q39.run i))))))⟩) (fun i => Function.invFun (DFunLike.coe
        (Alphabet.messageCode (q2 (q5.run (q8.run (q17.run (q23.run (q31.run (q39.run i))))))))) (q32 (q39.run i)).handle) q42 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@Message.parents._proof_1 s (Owner.readout q30)) _ q49 :);
        have q51 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) (Owner.time q30)) (Message.parents (Owner.readout q30)) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q17.run (q23.run (q31.run (q39.run i))))))⟩, (q32
        (q39.run i)).time⟩) (fun i => (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q5.run (q8.run (q17.run (q23.run (q31.run (q39.run i))))))))) (q32 (q39.run i)).handle).parents) q47 q50 :);
        have q52 := (@Transfer.Prog.models_push q39.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q11) (Owner.parents q30)
        (fun i => ⟨PUnit.unit, Alphabet.Owner (q2 (q5.run (q8.run (q17.run (q23.run (q31.run (q39.run i)))))))⟩) (fun i => Finset.image (fun j => Alphabet.Owner.tick j (q32 (q39.run i)).time) (Function.invFun (DFunLike.coe
        (Alphabet.messageCode (q2 (q5.run (q8.run (q17.run (q23.run (q31.run (q39.run i))))))))) (q32 (q39.run i)).handle).parents) q44 (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q51) :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) q11 _ q38 _ q40 q52 q41 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q26 _ q22 _ (fun i => q24 (q31.run (q39.run i))) q44
        (@Rep.reidx _ q26 _ q22 _ (@Rep.reidx _ q26 _ q22 q24 q25 q31) q39) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q11 _ q38 _ q40 q55 q41 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q56 :); (Transfer.tr_arrow _ _ _ _ q54 q57 :) :); have q59 := (Transfer.tr_all q11 _ (fun ⦃i⦄ => i ∈ Owner.parents q30 → i ∈ q22) (fun i ⦃i_1⦄ => i_1 ∈ Finset.image (fun j => Alphabet.Owner.tick j (q32 i).time)
        (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q5.run (q8.run (q17.run (q23.run (q31.run i)))))))) (q32 i).handle).parents → i_1 ∈ q24 (q31.run i)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ s _ q27 q31))) q58 :); (Transfer.tr_arrow _ _ _ _ q37 q59 :) :); have q61 := (Transfer.tr_all q11 _ (fun j => j ∈ q22 → Owner.parents j ≤ q22)
        (fun i j => j ∈ q24 i → ∀ ⦃i_1 : Alphabet.Owner (q2 (q5.run (q8.run (q17.run (q23.run i)))))⦄, i_1 ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q5.run (q8.run
        (q17.run (q23.run i))))))) j.handle).parents → i_1 ∈ q24 i) q29 q60 :); have q75 := (fun (q62 : Store s) (q63 : Reidx q23.stage) (q64 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q5.run (q8.run (q17.run (q23.run (q63.run i)))))))
        (q65 : Rep q63.stage q62 q64) => have q66 := (Rep.reidx (@Rep.reidx _ _ _ U _ (@Rep.reidx _ _ _ U _ (@Rep.reidx _ _ _ U q6 q7 q8) q17) q23) q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2
        (q5.run (q8.run (q17.run (q23.run (q63.run i)))))) (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ q4 _ s _ q27 q63) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) _ U _ (fun i =>
        q6 (q8.run (q17.run (q23.run (q63.run i))))) q67 q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q62 _ q64 q68 q65 :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@Board.area._proof_1 s q22) _ (@Transfer.Prog.models_push _ _ _ q26 _ q22 _ _ q67 (@Rep.reidx _ q26 _ q22 q24 q25 q63)) :);
        have q72 := (@Transfer.Prog.models_push q63.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) (Board.area q22) (fun i =>
        ⟨PUnit.unit, q2 (q5.run (q8.run (q17.run (q23.run (q63.run i)))))⟩) (fun i => {x | x.owner ∈ q24 (q63.run i)}) q67 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q62 _ q64 q72 q65 :);
        have q74 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q73 :); (Transfer.tr_arrow _ _ _ _ q70 q74 :) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q28 :); have q77 := (@Transfer.tr_all
        ((q23.stage : ShelfModel.Stage) :) (((stores s) : Obj) :) (((fun i => Alphabet.Store (q2 (q5.run (q8.run (q17.run (q23.run i)))))) : (ShelfModel.Sample → Type 1)) :) (((fun ⦃i⦄ =>
        i ∈ U → i ∈ Board.area q22) : (⦃i : Store s⦄ → Prop)) :) (((fun i ⦃i_1⦄ => i_1 ∈ q6 (q8.run (q17.run (q23.run i))) → i_1 ∈ {x | x.owner ∈ q24 i}) : ((i : ShelfModel.Sample) → ⦃i : Alphabet.Store (q2 (q5.run (q8.run (q17.run
        (q23.run i)))))⦄ → Prop)) :) q76 q75 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q11 _ (fun i => Alphabet.Owner (q2 (q5.run (q8.run (q17.run (q23.run i))))))
        (@Transfer.Prog.models_empty q23.stage) q29 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q26 _ q22 _ q24 q78 q25 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q11 _ q16 _ (fun i => q18
        (q23.run i)) q79 (Rep.reidx q19 q23) :); have q81 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q80 :); (Transfer.tr_arrow (Board.Closed q22) _ _ _ q61 (Transfer.tr_arrow _ _ _ _ q77 q81) :) :);
        have q84 := (@Transfer.tr_all ((q17.stage : ShelfModel.Stage) :) ((q26 : Obj) :) (((fun i => Finset (Alphabet.Owner (q2 (q5.run (q8.run (q17.run i)))))) : (ShelfModel.Sample → Type 1)) :) (((fun D =>
        Board.Closed D → U ⊆ Board.area D → q16 ∈ D) : (Board s → Prop)) :) (((fun i D => (∀ j ∈ D, ∀ ⦃i_1 : Alphabet.Owner (q2 (q5.run (q8.run (q17.run i))))⦄, i_1 ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun
        (DFunLike.coe (Alphabet.messageCode (q2 (q5.run (q8.run (q17.run i)))))) j.handle).parents → i_1 ∈ D) → (∀ ⦃i_1 : Alphabet.Store (q2 (q5.run (q8.run (q17.run i))))⦄, i_1 ∈ q6 (q8.run
        (q17.run i)) → i_1 ∈ {x | x.owner ∈ D}) → q18 i ∈ D) : ((i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q5.run (q8.run (q17.run i))))) → Prop)) :) q21 q83 :); (Transfer.rep_truthData _ _ q84 :) :); have q86 := (opack_rep q11 _
        (fun j => truthData (∀ (D : Board s), Board.Closed D → U ⊆ Board.area D → j ∈ D)) _ _ (fun i j => ∀ (D : Finset (Alphabet.Owner (q2 (q5.run (q8.run i))))), (∀ j ∈ D, ∀ ⦃i_1 : Alphabet.Owner (q2 (q5.run
        (q8.run i)))⦄, i_1 ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q5.run (q8.run i))))) j.handle).parents → i_1 ∈ D) → (∀ ⦃i_1 : Alphabet.Store (q2 (q5.run
        (q8.run i)))⦄, i_1 ∈ q6 (q8.run i) → i_1 ∈ {x | x.owner ∈ D}) → j ∈ D) q13 (@Transfer.tr_std q8.stage Type Prop) q85 :); have q87 := (@Transfer.Prog.models_push ((q8.stage : ShelfModel.Stage) :)
        ((_ : (_ : PUnit.{1}) × Type 1) × Type) (((fun ρ => ρ.1.2 → ρ.2) : ((_ : (_ : PUnit.{1}) × Type 1) × Type → Type 1)) :) (((Arr q11 (fixed Prop)) : Obj) :) (((Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q11) (fixed Prop)) : (Transfer.Prog.Env ((_ : (_ : PUnit.{1}) × Type 1) × Type))) :) (((must U) : (Obj.El
        (IPred q11))) :) (((fun i => ⟨⟨PUnit.unit, Alphabet.Owner (q2 (q5.run (q8.run i)))⟩, Prop⟩) : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type 1) × Type)) :) (((fun i j => ∀ (D : Finset (Alphabet.Owner (q2 (q5.run
        (q8.run i))))), (∀ j ∈ D, ∀ ⦃i_1 : Alphabet.Owner (q2 (q5.run (q8.run i)))⦄, i_1 ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q5.run
        (q8.run i))))) j.handle).parents → i_1 ∈ D) → (∀ ⦃i_1 : Alphabet.Store (q2 (q5.run (q8.run i)))⦄, i_1 ∈ q6 (q8.run i) → i_1 ∈ {x | x.owner ∈ D}) → j ∈ D) : ((i : ShelfModel.Sample) → Alphabet.Owner (q2 (q5.run
        (q8.run i))) → Prop)) :) q15 q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q11 _ j _ q9 q87 q10 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q11 (fixed Prop) (must U) j) _ q88 :);
        have q90 := (@Transfer.Prog.models_empty q8.stage :); have q91 := (@Transfer.Prog.models_push ((q8.stage : ShelfModel.Stage) :) (PUnit.{1}) (((fun ρ => Prop) : (PUnit.{1} → Type)) :) (((fixed Prop) : Obj) :)
        ((Transfer.Prog.empty : (Transfer.Prog.Env Unit)) :) (((ieval (must U) j) : (Obj.El (fixed Prop))) :) (((fun i => PUnit.unit) : (ShelfModel.Sample → PUnit.{1})) :) (((fun i => ∀ (D : Finset (Alphabet.Owner (q2 (q5.run
        (q8.run i))))), (∀ j ∈ D, ∀ ⦃i_1 : Alphabet.Owner (q2 (q5.run (q8.run i)))⦄, i_1 ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q5.run
        (q8.run i))))) j.handle).parents → i_1 ∈ D) → (∀ ⦃i_1 : Alphabet.Store (q2 (q5.run (q8.run i)))⦄, i_1 ∈ q6 (q8.run i) → i_1 ∈ {x | x.owner ∈ D}) → q9 i ∈ D) : (ShelfModel.Sample → Prop)) :) q90 q89 :);
        have q92 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q91 :); have q154 := (fun (q93 : Board s) (q94 : Reidx q8.stage) (q95 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q5.run (q8.run (q94.run i))))))
        (q96 : Rep q94.stage q93 q95) => have q129 := (fun (q97 : Owner s) (q98 : Reidx q94.stage) (q99 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q5.run (q8.run (q94.run (q98.run i)))))) (q100 : Rep q98.stage q97 q99) =>
        have q101 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q94) q98 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run (q94.run (q98.run i)))))
        (@Transfer.Prog.models_empty q98.stage) q101 :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q11 _
        (fun i => Alphabet.Owner (q2 (q5.run (q8.run (q94.run (q98.run i)))))) (@Transfer.Prog.models_empty q98.stage) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q26 _ q93 _ (fun i => q95 (q98.run i)) q104
        (@Rep.reidx _ q26 _ q93 q95 q96 q98) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q11 _ q97 _ q99 q105 q100 :); have q107 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q106 :);
        have q113 := (@Board.tick._proof_1 s (Message.parents (Owner.readout q97)) (Owner.time q97) :); have q127 := (fun (q108 : Obj.El q11) (q109 : Reidx q98.stage) (q110 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q5.run (q8.run
        (q94.run (q98.run (q109.run i))))))) (q111 : Rep q109.stage q108 q110) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q11 _ (fun i => Alphabet.Owner (q2 (q5.run (q8.run (q94.run
        (q98.run (q109.run i))))))) (@Transfer.Prog.models_empty q109.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q109.stage)
        (@Rep.reidx _ q4 _ s _ q101 q109))) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.time._proof_1 s q97) _ (@Transfer.Prog.models_push _ _ _ q11 _ q97 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _
        (@Transfer.Prog.models_empty q109.stage) (@Rep.reidx _ q4 _ s _ q101 q109)) (@Rep.reidx _ q11 _ q97 q99 q100 q109)) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run (q94.run
        (q98.run (q109.run i)))))) (@Transfer.Prog.models_empty q109.stage) (@Rep.reidx _ q4 _ s _ q101 q109) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Owner.time q97) _ (fun i => (q99
        (q109.run i)).time) q115 q114 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.readout._proof_2 s q97) _ (@Transfer.Prog.models_push _ _ _ q11 _ q97 _ _ q115 (@Rep.reidx _ q11 _ q97 q99 q100 q109)) :);
        have q118 := (@Transfer.Prog.models_push q109.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) (Owner.readout q97) (fun i =>
        ⟨PUnit.unit, q2 (q5.run (q8.run (q94.run (q98.run (q109.run i)))))⟩) (fun i => Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q5.run (q8.run (q94.run (q98.run (q109.run i)))))))) (q99 (q109.run i)).handle) q115 q117 :);
        have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@Message.parents._proof_1 s (Owner.readout q97)) _ q118 :); have q120 := (@Transfer.Prog.models_push q109.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset
        (Alphabet.Owner ρ.1.2)) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) (Owner.time q97)) (Message.parents (Owner.readout q97))
        (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q94.run (q98.run (q109.run i)))))⟩, (q99 (q109.run i)).time⟩) (fun i => (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q5.run (q8.run (q94.run (q98.run (q109.run i)))))))) (q99
        (q109.run i)).handle).parents) q116 q119 :); have q121 := (@Transfer.Prog.models_push q109.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) Transfer.Prog.empty q11) (Owner.parents q97) (fun i => ⟨PUnit.unit, Alphabet.Owner (q2 (q5.run (q8.run (q94.run (q98.run (q109.run i))))))⟩) (fun i => Finset.image (fun j => Alphabet.Owner.tick j (q99 (q109.run i)).time)
        (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q5.run (q8.run (q94.run (q98.run (q109.run i)))))))) (q99 (q109.run i)).handle).parents) q112 (Transfer.Prog.rep_read _ _ _ _ _ q113 _ q120) :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q11 _ q108 _ q110 q121 q111 :); have q123 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) q26 _ q93 _ (fun i => q95 (q98.run (q109.run i))) q112 (@Rep.reidx _ q26 _ q93 _ (@Rep.reidx _ q26 _ q93 q95 q96 q98) q109) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q11 _ q108 _ q110 q124 q111 :);
        have q126 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q125 :); (Transfer.tr_arrow _ _ _ _ q123 q126 :) :); have q128 := (Transfer.tr_all q11 _ (fun ⦃i⦄ => i ∈ Owner.parents q97 → i ∈ q93) (fun i ⦃i_1⦄ =>
        i_1 ∈ Finset.image (fun j => Alphabet.Owner.tick j (q99 i).time) (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q5.run (q8.run (q94.run (q98.run i))))))) (q99 i).handle).parents → i_1 ∈ q95 (q98.run i)) q103 q127 :);
        (Transfer.tr_arrow _ _ _ _ q107 q128 :) :); have q130 := (Transfer.tr_all q11 _ (fun j => j ∈ q93 → Owner.parents j ≤ q93) (fun i j => j ∈ q95 i → ∀ ⦃i_1 : Alphabet.Owner (q2 (q5.run (q8.run (q94.run i))))⦄, i_1 ∈ Finset.image
        (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q5.run (q8.run (q94.run i)))))) j.handle).parents → i_1 ∈ q95 i) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx q3 q5) q8) q94))) q129 :); have q145 := (fun (q131 : Store s) (q132 : Reidx q94.stage)
        (q133 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q5.run (q8.run (q94.run (q132.run i)))))) (q134 : Rep q132.stage q131 q133) => have q135 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q94) q132 :);
        have q136 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run (q94.run (q132.run i))))) (@Transfer.Prog.models_empty q132.stage) q135 :); have q137 := (Rep.reidx (@Rep.reidx _ _ _ U _
        (@Rep.reidx _ _ _ U q6 q7 q8) q94) q132 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) _ U _ (fun i => q6 (q8.run (q94.run (q132.run i)))) q136 q137 :);
        have q139 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q131 _ q133 q138 q134 :); have q140 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q139 :);
        have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@Board.area._proof_1 s q93) _ (@Transfer.Prog.models_push _ _ _ q26 _ q93 _ _ q136 (@Rep.reidx _ q26 _ q93 q95 q96 q132)) :); have q142 := (@Transfer.Prog.models_push q132.stage
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) (Board.area q93) (fun i => ⟨PUnit.unit, q2 (q5.run (q8.run (q94.run
        (q132.run i))))⟩) (fun i => {x | x.owner ∈ q95 (q132.run i)}) q136 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q131 _ q133 q142 q134 :); have q144 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q143 :); (Transfer.tr_arrow _ _ _ _ q140 q144 :) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run (q94.run i))))
        (@Transfer.Prog.models_empty q94.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q94) :); have q147 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q146 :); have q148 := (@Transfer.tr_all
        ((q94.stage : ShelfModel.Stage) :) (((stores s) : Obj) :) (((fun i => Alphabet.Store (q2 (q5.run (q8.run (q94.run i))))) : (ShelfModel.Sample → Type 1)) :) (((fun ⦃i⦄ => i ∈ U → i ∈ Board.area q93) : (⦃i : Store s⦄ → Prop)) :)
        (((fun i ⦃i_1⦄ => i_1 ∈ q6 (q8.run (q94.run i)) → i_1 ∈ {x | x.owner ∈ q95 i}) : ((i : ShelfModel.Sample) → ⦃i : Alphabet.Store (q2 (q5.run (q8.run (q94.run i))))⦄ → Prop)) :) q147 q145 :); have q149 := (Transfer.Prog.models_push _
        (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q11 _ (fun i => Alphabet.Owner (q2 (q5.run (q8.run (q94.run i))))) (@Transfer.Prog.models_empty q94.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q146) :);
        have q150 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q26 _ q93 _ q95 q149 q96 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q11 _ j _ (fun i => q9 (q94.run i)) q150 (Rep.reidx q10 q94) :);
        have q152 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q151 :); (Transfer.tr_arrow (Board.Closed q93) _ _ _ q130 (Transfer.tr_arrow _ _ _ _ q148 q152) :) :); have q155 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q14 :); have q156 := (@Transfer.tr_all ((q8.stage : ShelfModel.Stage) :) ((q26 : Obj) :) (((fun i => Finset (Alphabet.Owner (q2 (q5.run (q8.run i))))) : (ShelfModel.Sample → Type 1)) :) (((fun D =>
        Board.Closed D → U ⊆ Board.area D → j ∈ D) : (Board s → Prop)) :) (((fun i D => (∀ j ∈ D, ∀ ⦃i_1 : Alphabet.Owner (q2 (q5.run (q8.run i)))⦄, i_1 ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun
        (DFunLike.coe (Alphabet.messageCode (q2 (q5.run (q8.run i))))) j.handle).parents → i_1 ∈ D) → (∀ ⦃i_1 : Alphabet.Store (q2 (q5.run (q8.run i)))⦄, i_1 ∈ q6
        (q8.run i) → i_1 ∈ {x | x.owner ∈ D}) → q9 i ∈ D) : ((i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q5.run (q8.run i)))) → Prop)) :) q155 q154 :); have q159 := (fun (q157 : ShelfModel.Sample) => @q0 (q2 (q5.run
        (q8.run q157))) (q6 (q8.run q157)) (q9 q157) :); have q160 := (Transfer.finish _ _ (Transfer.tr_iff (j ∈ must U) _ _ _ q92 q156) q159 :); (Transfer.doneBase q8.stage _ q160 :) :); (Transfer.discharge _ _ q11 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ s q2 q3 q5))) q161 :) :); (Transfer.discharge _ _ (regions s) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q165 :)
      exact Transfer.doneClose _ _ q167); clear s j U mem_must; intro s U j); rfl

def Owner.collect (p : IPred (owners s)) : Board s :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × (Alphabet.Owner (delta% ρ.2) → Prop)) (fun ρ => Finset (Alphabet.Owner (delta% (delta% ρ.1).2))) (fun ρ => if h : Set.Finite {j | (delta% ρ.2) j} then Set.Finite.toFinset h else ∅)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner (delta% ρ.2) → Prop) (IPred (owners s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) p) (HFinset (owners s)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (owners s) _
         (fun i => Alphabet.Owner (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6 (@Transfer.tr_std q1 Type Prop) :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q17 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q9.run i)) → Prop) (q11 : Rep q9.stage p q10) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (owners s) _ (fun i => Alphabet.Owner (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ s q2 q3 q9))) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12 :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
         Alphabet.Owner ρ.2 → Prop) (IPred (owners s)) _ p _ q10 q14 q11 :); have q16 := (@Transfer.Prog.fits q9.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × (Alphabet.Owner ρ.2 → Prop)) (fun ρ => Finset (Alphabet.Owner ρ.1.2)) (fun ρ =>
         if h : Set.Finite {j | ρ.2 j} then Set.Finite.toFinset h else ∅) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2 → Prop) (IPred (owners s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
         (fixed Alphabet) Transfer.Prog.empty s) p) (HFinset (owners s)) (fun i => ⟨⟨PUnit.unit, q2 (q9.run i)⟩, q10 i⟩) q15 q13 :); (Transfer.doneBase q9.stage _ q16 :) :); (Transfer.discharge _ _ (IPred (owners s)) _ _ q8 q17 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q19 :)
       exact Transfer.doneClose _ _ q21))

/-- Smallest closed board covering the region (for regions covered by valid boards).
In particular recovery of a valid board can be internal! -/
def Region.home (U : Region s) := Owner.collect U.must

theorem Region.spec (p : M.Valid o D) (h : U ⊆ D.area) :
    M.Valid o U.home ∧ U ⊆ U.home.area := by
  have l (j) (v : j ∈ U.must) := Region.mem_must.mp v D p.closed h
  have m (j : Owner s) : j ∈ U.home ↔ j ∈ U.must := by
    generalize e : U.must = P at l
    unfold home
    rw [e]
    (suffices q0 : ∀ {s : Alphabet} (P : Alphabet.Owner s → Prop) {D : Finset (Alphabet.Owner s)}, (∀ (j : Alphabet.Owner s), P j → j ∈ D) → ∀ (j : Alphabet.Owner s), (j ∈ if h : Set.Finite {j | P j} then Set.Finite.toFinset h else ∅) ↔ P j from
       (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := owners s
        let q8 := fixed Prop
        have q65 := fun (q46 : ShelfModel.Stage) => have q63 := (fun (q47 : ShelfModel.Sample → Alphabet) (q48 : Rep q46 s q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q47
          (@Transfer.Prog.models_empty q46) q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _
          (fun i => Alphabet.Owner (q47 i)) (@Transfer.Prog.models_empty q46) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Prop) q51 (@Transfer.tr_std q46 Type Prop) :);
          have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q62 := (fun (q54 : Reidx q46) (q55 : (i : ShelfModel.Sample) → Alphabet.Owner (q47 (q54.run i)) → Prop) (q56 : Rep q54.stage P q55) =>
          have q57 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i => Alphabet.Owner (q47 (q54.run i))) (@Transfer.Prog.models_empty q54.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx q46 _ _ s q47 q48 q54))) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q57 :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q47 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q48 q54) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
          Alphabet.Owner ρ.2 → Prop) (IPred q4) _ P _ q55 q59 q56 :); have q61 := (@Transfer.Prog.fits q54.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × (Alphabet.Owner ρ.2 → Prop)) (fun ρ => Finset (Alphabet.Owner ρ.1.2)) (fun ρ =>
          if h : Set.Finite {j | ρ.2 j} then Set.Finite.toFinset h else ∅) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2 → Prop) (IPred q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
          (fixed Alphabet) Transfer.Prog.empty s) P) (HFinset q4) (fun i => ⟨⟨PUnit.unit, q47 (q54.run i)⟩, q55 i⟩) q60 q58 :); (Transfer.doneBase q54.stage _ q61 :) :); (Transfer.discharge _ _ (IPred q4) _ _ q53 q62 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 2) Alphabet) q63 :)
        have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i =>
          Alphabet.Owner (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Prop) q7 (@Transfer.tr_std q1 Type Prop) :);
          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q85 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q11.run i)) → Prop) (q13 : Rep q11.stage P q12) =>
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i => Alphabet.Owner (q2 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ s q2 q3 q11))) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q14 :); have q84 := (fun
          (q16 : Reidx q11.stage) (q17 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q11.run (q16.run i))))) (q18 : Rep q16.stage D q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
          (fun i => q2 (q11.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q11) q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q19 :); have q35 := (fun
          (q21 : Obj.El q4) (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q11.run (q16.run (q22.run i))))) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
          (GermKit.U.standard (Type 1)) _ q4 _ (fun i => Alphabet.Owner (q2 (q11.run (q16.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q11) q16) q22))) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _
          (fun i => Prop) q25 (@Transfer.tr_std q22.stage Type Prop) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q4 q8) _ P _ (fun i => q12 (q16.run (q22.run i))) q26 (@Rep.reidx _ _ _ P _
          (@Rep.reidx _ _ _ P q12 q13 q16) q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ q21 _ q23 q27 q24 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 q8 P q21) _ q28 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Prop) q8 _ (ieval P q21) _ (fun i => q12 (q16.run (q22.run i)) (q23 i)) (@Transfer.Prog.models_empty q22.stage) q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q4) _ D _ (fun i => q17 (q22.run i)) q25 (@Rep.reidx _ _ _ D q17 q18 q22) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) q4 _ q21 _ q23 q32 q24 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q33 :); (Transfer.tr_arrow (q21 ∈ P) _ _ _ q31 q34 :) :); have q36 := (Transfer.tr_all q4 _ (fun j => j ∈ P → j ∈ D) (fun i j =>
          q12 (q16.run i) j → j ∈ q17 i) q20 q35 :); have q83 := (fun (q37 : Reidx q16.stage) (q38 : ∀ (i : ShelfModel.Sample) (j : Alphabet.Owner (q2 (q11.run (q16.run (q37.run i))))), q12 (q16.run (q37.run i)) j → j ∈ q17 (q37.run i)) =>
          have q81 := (fun (q39 : Reidx q37.stage) (q40 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q11.run (q16.run (q37.run (q39.run i)))))) (q41 : Rep q39.stage j q40) => have q42 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q11) q16) q37) q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q11.run (q16.run (q37.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage) q42 :);
          have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i => Alphabet.Owner (q2 (q11.run (q16.run
          (q37.run (q39.run i)))))) (@Transfer.Prog.models_empty q39.stage) q44 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2 → Prop) (IPred q4) _ P _ (fun i => q12 (q16.run (q37.run (q39.run i)))) q43
          (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P q12 q13 q16) q37) q39) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ q66 :); have q68 := (@Transfer.Prog.models_push q39.stage
          ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q4) (Owner.collect P) (fun i => ⟨PUnit.unit, Alphabet.Owner (q2
          (q11.run (q16.run (q37.run (q39.run i)))))⟩) (fun i => if h : Set.Finite {j | q12 (q16.run (q37.run (q39.run i))) j} then Set.Finite.toFinset h else ∅) q45 q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) q4 _ j _ q40 q68 q41 :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Prop) q45
          (@Transfer.tr_std q39.stage Type Prop) :); have q72 := (Rep.reidx (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P q12 q13 q16) q37) q39 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q4 q8) _ P _ (fun i => q12
          (q16.run (q37.run (q39.run i)))) q71 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ j _ q40 q73 q41 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 q8 P j) _ q74 :);
          have q76 := (Transfer.Prog.models_push _ (fun ρ => Prop) q8 _ (ieval P j) _ (fun i => q12 (q16.run (q37.run (q39.run i))) (q40 i)) (@Transfer.Prog.models_empty q39.stage) q75 :); have q77 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2) _ _ q76 :); have q79 := (fun (q78 : ShelfModel.Sample) => q0 _ (q38 (q39.run q78)) (q40 q78) :); have q80 := (Transfer.finish _ _ (Transfer.tr_iff _ (j ∈ P) _ _ q70 q77) q79 :); (Transfer.doneBase q39.stage _ q80 :) :);
          (Transfer.discharge _ _ q4 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q11) q16) q37))) q81 :) :);
          (Transfer.dischargeProof _ _ _ l _ q36 q83 :) :); (Transfer.discharge _ _ (HFinset q4) _ _ q15 q84 :) :); (Transfer.discharge _ _ (IPred q4) _ _ q10 q85 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q86 :)
        exact Transfer.doneClose _ _ q88); clear s B M D U spec p h j P e l; intro s P D l j)
    have : Set.Finite {j | P j} := D.finite_toSet.subset (fun _ v => l _ v)
    rw [dif_pos this,Set.Finite.mem_toFinset]
    rfl
  refine ⟨p.down ?_ (fun j v => l j ((m j).mp v)), ?_⟩
  · intro j hj i hi
    refine (m i).mpr (Region.mem_must.mpr (fun E c e => ?_))
    exact c j (Region.mem_must.mp ((m j).mp hj) E c e) hi
  · exact fun x v => mem_board.mpr ((m _).mpr (Region.mem_must.mpr
      fun _ _ a => mem_board.mp (a v)))

def Expr.footprint (x : Expr a) : Region s :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × (delta% ρ.2).Target) × Alphabet.Expr (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Set (Alphabet.Store (delta% (delta% (delta% ρ.1).1).2))) (fun ρ =>
    {i | ∃ k t, DFunLike.coe (delta% ρ.2) {
     tag := k, time := t, store := i } ≠ 0}) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × (delta% ρ.2).Target) (fun ρ => Alphabet.Expr (delta% (delta% ρ.1).2) (delta% ρ.2)) (exprs a) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => (delta% ρ.2).Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) x) (regions s) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Target)
         (q6 : Rep q4.stage a q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q8 :); have q18 := (fun (q10 : Reidx q4.stage)
         (q11 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q4.run (q10.run i))) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run
         (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ x _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Set (Alphabet.Store ρ.2)) _ _ q13 :);
         have q17 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Set (Alphabet.Store ρ.1.1.2)) (fun ρ =>
         {i | ∃ k t, DFunLike.coe ρ.2 { tag := k, time := t, store := i } ≠ 0}) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) x) (regions s) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5
         (q10.run i)⟩, q11 i⟩) q15 q16 :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _ (exprs a) _ _ q9 q18 :) :); (Transfer.discharge _ _ (targets s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q21 :)
       exact Transfer.doneClose _ _ q23))

theorem Expr.footprint_sub {x : Expr a} : x.footprint ⊆ U ↔ x.On U := by
  (suffices q0 : ∀ {s : Alphabet} {a : s.Target} {x : Alphabet.Expr s a} {U : Set (Alphabet.Store s)}, (∀ ⦃i : Alphabet.Store s⦄, i ∈ {i | ∃ k t, DFunLike.coe x { tag := k, time := t, store := i } ≠ 0} → i ∈ U) ↔ ∀ (k : s.Tag)
     (t : ℝ), ∀ i ∉ U, DFunLike.coe x { tag := k, time := t, store := i } = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := targets s
      have q45 := fun (q23 : ShelfModel.Stage) => have q43 := (fun (q24 : ShelfModel.Sample → Alphabet) (q25 : Rep q23 s q24) => have q41 := (fun (q26 : Reidx q23) (q27 : (i : ShelfModel.Sample) → (q24 (q26.run i)).Target)
        (q28 : Rep q26.stage a q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q24 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q25 q26) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q27 q29 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q30 :); have q40 := (fun (q32 : Reidx q26.stage)
        (q33 : (i : ShelfModel.Sample) → Alphabet.Expr (q24 (q26.run (q32.run i))) (q27 (q32.run i))) (q34 : Rep q32.stage x q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q24 (q26.run
        (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q25 q26) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q27 (q32.run i)) q35 (Rep.reidx q28 q32) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ x _ q33 q36 q34 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Set (Alphabet.Store ρ.2)) _ _ q35 :);
        have q39 := (@Transfer.Prog.fits q32.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Set (Alphabet.Store ρ.1.1.2)) (fun ρ =>
        {i | ∃ k t, DFunLike.coe ρ.2 { tag := k, time := t, store := i } ≠ 0}) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet)
        (fun ρ => ρ.2.Target) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) x) (regions s) (fun i => ⟨⟨⟨PUnit.unit, q24 (q26.run (q32.run i))⟩, q27 (q32.run i)⟩, q33 i⟩) q37 q38 :);
        (Transfer.doneBase q32.stage _ q39 :) :); (Transfer.discharge _ _ (exprs a) _ _ q31 q40 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q23 _ _ _ _ (@Transfer.Prog.models_push q23 (PUnit.{1}) _ _ _ s _ q24
        (@Transfer.Prog.models_empty q23) q25)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 2) Alphabet) q43 :)
      have q107 := fun (q1 : ShelfModel.Stage) => have q105 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q103 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Target)
        (q6 : Rep q4.stage a q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q9 :); have q102 := (fun (q11 : Reidx q4.stage)
        (q12 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q4.run (q11.run i))) (q5 (q11.run i))) (q13 : Rep q11.stage x q12) => have q100 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → Set (Alphabet.Store (q2 (q4.run
        (q11.run (q14.run i)))))) (q16 : Rep q14.stage U q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q17 :); have q57 := (fun (q19 : Store s) (q20 : Reidx q14.stage)
        (q21 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q11.run (q14.run (q20.run i)))))) (q22 : Rep q20.stage q19 q21) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q20 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q11.run (q14.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q46 :); have q48 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5 (q11.run (q14.run (q20.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q6 q11) q14) q20) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ x _
        (fun i => q12 (q14.run (q20.run i))) q48 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q12 q13 q14) q20) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q49 :);
        have q51 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (footprint x)
        (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run i))))⟩) (fun i => {i_1 | ∃ k t, DFunLike.coe (q12 (q14.run (q20.run i))) { tag := k, time := t, store := i_1 } ≠ 0}) q47 q50 :); have q52 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q19 _ q21 q51 q22 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Set (Alphabet.Store ρ.2))
        (regions s) _ U _ (fun i => q15 (q20.run i)) q47 (@Rep.reidx _ _ _ U q15 q16 q20) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q19 _ q21 q54 q22 :);
        have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q55 :); (Transfer.tr_arrow _ _ _ _ q53 q56 :) :); have q58 := (Transfer.tr_all (stores s) _ (fun ⦃i⦄ => i ∈ footprint x → i ∈ U) (fun i ⦃i_1⦄ =>
        i_1 ∈ {i_2 | ∃ k t, DFunLike.coe (q12 (q14.run i)) { tag := k, time := t, store := i_2 } ≠ 0} → i_1 ∈ q15 i) q18 q57 :); have q94 := (fun (q59 : Tag s) (q60 : Reidx q14.stage) (q61 : (i : ShelfModel.Sample) → (q2 (q4.run (q11.run
        (q14.run (q60.run i))))).Tag) (q62 : Rep q60.stage q59 q61) => have q92 := (fun (q63 : Obj.El (fixed ℝ)) (q64 : Reidx q60.stage) (q65 : ShelfModel.Sample → ℝ) (q66 : Rep q64.stage q63 q65) => have q67 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q11.run (q14.run (q60.run (q64.run i)))))) (@Transfer.Prog.models_empty q64.stage) (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q11) q14) q60) q64) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q67 :); have q90 := (fun (q69 : Store s) (q70 : Reidx q64.stage) (q71 : (i : ShelfModel.Sample) → Alphabet.Store
        (q2 (q4.run (q11.run (q14.run (q60.run (q64.run (q70.run i)))))))) (q72 : Rep q70.stage q69 q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q11.run (q14.run (q60.run
        (q64.run (q70.run i))))))) (@Transfer.Prog.models_empty q70.stage) (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q60) q64) q70) :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) _ U _ (fun i => q15 (q60.run (q64.run (q70.run i)))) q73 (@Rep.reidx _ _ _ U _ (@Rep.reidx _ _ _ U _
        (@Rep.reidx _ _ _ U q15 q16 q60) q64) q70) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q69 _ q71 q74 q72 :); have q76 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q7 _ a _ (fun i => q5 (q11.run (q14.run (q60.run (q64.run (q70.run i)))))) q73 (@Rep.reidx _ q7 _ a _ (@Rep.reidx _ q7 _ a _ (@Rep.reidx _ q7 _ a _ (Rep.reidx
        (Rep.reidx q6 q11) q14) q60) q64) q70) :); have q78 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q12 q13 q14) q60) q64) q70 :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ x _ (fun i => q12 (q14.run (q60.run (q64.run (q70.run i))))) q77 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Tag) (tags s) _ q59 _ (fun i => q61 (q64.run (q70.run i))) q79
        (@Rep.reidx _ _ _ q59 _ (@Rep.reidx _ _ _ q59 q61 q62 q64) q70) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q63 _ (fun i => q65 (q70.run i)) q80 (Rep.reidx q66 q70) :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.1.1.1.2) (stores s) _ q69 _ q71 q81 q72 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@row._proof_1 s a x q59 q63 q69) _ q82 :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags s) _ q59 _ (fun i => q61 (q64.run (q70.run i))) q73 (@Rep.reidx _ _ _ q59 _ (@Rep.reidx _ _ _ q59 q61 q62 q64) q70) :); have q85 := (Rep.reidx (@Rep.reidx _ q7 _ a _
        (@Rep.reidx _ q7 _ a _ (Rep.reidx (Rep.reidx q6 q11) q14) q60) q64) q70 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Target) q7 _ a _ (fun i => q5 (q11.run (q14.run (q60.run (q64.run (q70.run i)))))) q84 q85 :);
        have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@instZeroCoef._proof_1 s q59 a) _ q86 :); have q88 := (Transfer.tr_eq _ _ (row x q59 q63 q69) _ _ _ q83 q87 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q76) q88 :) :);
        (Transfer.tr_all (stores s) _ (fun i => i ∉ U → row x q59 q63 i = 0) (fun i i_1 => i_1 ∉ q15 (q60.run (q64.run i)) → DFunLike.coe (q12 (q14.run (q60.run
        (q64.run i)))) { tag := q61 (q64.run i), time := q65 i, store := i_1 } = 0) q68 q90 :) :); (Transfer.tr_all _ _ (fun t => ∀ i ∉ U, row x q59 t i = 0) (fun i t => ∀ i_1 ∉ q15 (q60.run i), DFunLike.coe (q12 (q14.run
        (q60.run i))) { tag := q61 i, time := t, store := i_1 } = 0) (@Transfer.tr_std q60.stage Type ℝ) q92 :) :); have q95 := (Transfer.tr_all (tags s) _ (fun k => ∀ (t : Obj.El (fixed ℝ)), ∀ i ∉ U, row x k t i = 0) (fun i k =>
        ∀ (t : ℝ), ∀ i_1 ∉ q15 i, DFunLike.coe (q12 (q14.run i)) { tag := k, time := t, store := i_1 } = 0) (@Transfer.Prog.rep_readType _ _ _ _ _ q17) q94 :); have q98 := (fun (q96 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run
        (q14.run q96)))) (q5 (q11.run (q14.run q96))) (q12 (q14.run q96)) (q15 q96) :); have q99 := (Transfer.finish _ _ (Transfer.tr_iff _ (On x U) _ _ q58 q95) q98 :); (Transfer.doneBase q14.stage _ q99 :) :); (Transfer.discharge _ _
        (regions s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s _ (Rep.reidx q3 q4) q11))) q100 :) :); (Transfer.discharge _ _
        (exprs a) _ _ q10 q102 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q103 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q105 :)
      exact Transfer.doneClose _ _ q107); clear s a U footprint_sub x; intro s a x U)
  constructor
  · intro h k t i n
    by_contra v; exact n (h ⟨k,t,v⟩)
  · rintro h i ⟨k,t,v⟩
    by_contra n; exact v (h k t i n)

def Guard.footprint (g : Guard s) : Region s :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Claim (delta% ρ.2))) (fun ρ => Set (Alphabet.Store (delta% (delta% ρ.1).2))) (fun ρ => {i | ∃ c ∈ (delta% ρ.2), ∃ k t, DFunLike.coe c.expr {
     tag := k, time := t, store := i } ≠ 0}) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Claim (delta% ρ.2))) (HFinset (claims s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) g) (regions s) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _
         (fun i => Alphabet.Claim (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q15 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset
         (Alphabet.Claim (q2 (q8.run i)))) (q10 : Rep q8.stage g q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
         (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.2)) (HFinset (claims s)) _ g _ q9 q11 q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Set
         (Alphabet.Store ρ.2)) _ _ q11 :); have q14 := (@Transfer.Prog.fits q8.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Claim ρ.2)) (fun ρ => Set (Alphabet.Store ρ.1.2)) (fun ρ =>
         {i | ∃ c ∈ ρ.2, ∃ k t, DFunLike.coe c.expr { tag := k, time := t, store := i } ≠ 0}) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Claim ρ.2)) (HFinset (claims s))
         (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) g) (regions s) (fun i => ⟨⟨PUnit.unit, q2 (q8.run i)⟩, q9 i⟩) q12 q13 :); (Transfer.doneBase q8.stage _ q14 :) :); (Transfer.discharge _ _
         (HFinset (claims s)) _ _ q7 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q17 :)
       exact Transfer.doneClose _ _ q19))

theorem Guard.footprint_sub : g.footprint ⊆ U ↔ g.On U := by
  (suffices q0 : ∀ {s : Alphabet} {g : Finset (Alphabet.Claim s)} {U : Set (Alphabet.Store s)}, (∀ ⦃i : Alphabet.Store s⦄, i ∈ {i | ∃ c ∈ g, ∃ k t, DFunLike.coe c.expr { tag := k, time := t, store := i } ≠ 0} → i ∈ U) ↔ ∀ c ∈ g, ∀ (k : s.Tag)
     (t : ℝ), ∀ i ∉ U, DFunLike.coe c.expr { tag := k, time := t, store := i } = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := claims s
      have q39 := fun (q22 : ShelfModel.Stage) => have q37 := (fun (q23 : ShelfModel.Sample → Alphabet) (q24 : Rep q22 s q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q23
        (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i =>
        Alphabet.Claim (q23 i)) (@Transfer.Prog.models_empty q22) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q27 :); have q36 := (fun (q29 : Reidx q22) (q30 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim
        (q23 (q29.run i)))) (q31 : Rep q29.stage g q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q23 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q24 q29) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.2)) (HFinset q4) _ g _ q30 q32 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Set (Alphabet.Store ρ.2)) _ _ q32 :);
        have q35 := (@Transfer.Prog.fits q29.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Claim ρ.2)) (fun ρ => Set (Alphabet.Store ρ.1.2)) (fun ρ =>
        {i | ∃ c ∈ ρ.2, ∃ k t, DFunLike.coe c.expr { tag := k, time := t, store := i } ≠ 0}) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Claim ρ.2)) (HFinset q4) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Alphabet) (fixed Alphabet) Transfer.Prog.empty s) g) (regions s) (fun i => ⟨⟨PUnit.unit, q23 (q29.run i)⟩, q30 i⟩) q33 q34 :); (Transfer.doneBase q29.stage _ q35 :) :); (Transfer.discharge _ _ (HFinset q4) _ _ q28 q36 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Alphabet) q37 :)
      have q109 := fun (q1 : ShelfModel.Stage) => have q107 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i =>
        Alphabet.Claim (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q106 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2
        (q9.run i)))) (q11 : Rep q9.stage g q10) => have q104 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → Set (Alphabet.Store (q2 (q9.run (q12.run i))))) (q14 : Rep q12.stage U q13) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q15 :); have q47 := (fun (q17 : Store s) (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q9.run (q12.run (q18.run i)))))
        (q20 : Rep q18.stage q17 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q9.run (q12.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q9) q12) q18) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ (@Transfer.Prog.models_push _ _ _ _ _ g _ _ q21 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q10 q11 q12) q18)) :);
        have q41 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (footprint g)
        (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q18.run i)))⟩) (fun i => {i_1 | ∃ c ∈ q10 (q12.run (q18.run i)), ∃ k t, DFunLike.coe c.expr { tag := k, time := t, store := i_1 } ≠ 0}) q21 q40 :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q17 _ q19 q41 q20 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Set (Alphabet.Store ρ.2))
        (regions s) _ U _ (fun i => q13 (q18.run i)) q21 (@Rep.reidx _ _ _ U q13 q14 q18) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q17 _ q19 q44 q20 :);
        have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q45 :); (Transfer.tr_arrow _ _ _ _ q43 q46 :) :); have q48 := (Transfer.tr_all (stores s) _ (fun ⦃i⦄ => i ∈ footprint g → i ∈ U) (fun i ⦃i_1⦄ =>
        i_1 ∈ {i_2 | ∃ c ∈ q10 (q12.run i), ∃ k t, DFunLike.coe c.expr { tag := k, time := t, store := i_2 } ≠ 0} → i_1 ∈ q13 i) q16 q47 :); have q98 := (fun (q49 : Claim s) (q50 : Reidx q12.stage)
        (q51 : (i : ShelfModel.Sample) → Alphabet.Claim (q2 (q9.run (q12.run (q50.run i))))) (q52 : Rep q50.stage q49 q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i =>
        Alphabet.Claim (q2 (q9.run (q12.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q50.stage)
        (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q9) q12) q50))) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q4) _ g _ (fun i => q10 (q12.run (q50.run i))) q53 (@Rep.reidx _ _ _ g _
        (@Rep.reidx _ _ _ g q10 q11 q12) q50) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ q49 _ q51 q54 q52 :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q55 :); have q95 := (fun
        (q57 : Tag s) (q58 : Reidx q50.stage) (q59 : (i : ShelfModel.Sample) → (q2 (q9.run (q12.run (q50.run (q58.run i))))).Tag) (q60 : Rep q58.stage q57 q59) => have q93 := (fun (q61 : Obj.El (fixed ℝ)) (q62 : Reidx q58.stage)
        (q63 : ShelfModel.Sample → ℝ) (q64 : Rep q62.stage q61 q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q9.run (q12.run (q50.run (q58.run (q62.run i))))))
        (@Transfer.Prog.models_empty q62.stage) (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q9) q12) q50) q58) q62) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Store ρ.2) _ _ q65 :); have q91 := (fun (q67 : Store s) (q68 : Reidx q62.stage) (q69 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q9.run (q12.run (q50.run (q58.run (q62.run (q68.run i))))))))
        (q70 : Rep q68.stage q67 q69) => have q71 := (Rep.reidx (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q9) q12) q50) q58) q62) q68 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q9.run (q12.run (q50.run (q58.run (q62.run (q68.run i))))))) (@Transfer.Prog.models_empty q68.stage) q71 :); have q73 := (Rep.reidx (@Rep.reidx _ _ _ U _ (@Rep.reidx _ _ _ U _
        (@Rep.reidx _ _ _ U q13 q14 q50) q58) q62) q68 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Set (Alphabet.Store ρ.2)) (regions s) _ U _ (fun i => q13 (q50.run (q58.run (q62.run (q68.run i))))) q72 q73 :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q67 _ q69 q74 q70 :); have q76 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q75 :); have q77 := (@Expr.row._proof_1 s
        (Claim.target q49) (Claim.expr q49) q57 q61 q67 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) q4 _ q49 _ (fun i => q51 (q58.run (q62.run (q68.run i)))) q72 (@Rep.reidx _ q4 _ q49 _
        (@Rep.reidx _ q4 _ q49 _ (@Rep.reidx _ q4 _ q49 q51 q52 q58) q62) q68) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.target._proof_1 s q49) _ q78 :); have q80 := (@Transfer.Prog.models_push q68.stage
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Claim.target q49) (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q50.run (q58.run
        (q62.run (q68.run i))))))⟩) (fun i => (q51 (q58.run (q62.run (q68.run i)))).target) q72 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.expr._proof_1 s q49) _ q78 :); have q82 := (@Transfer.Prog.models_push q68.stage
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs (Claim.target q49)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Claim.target q49)) (Claim.expr q49) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q50.run (q58.run (q62.run (q68.run i))))))⟩, (q51 (q58.run (q62.run (q68.run i)))).target⟩)
        (fun i => (q51 (q58.run (q62.run (q68.run i)))).expr) q80 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Tag) (tags s) _ q57 _ (fun i => q59 (q62.run (q68.run i))) q82 (@Rep.reidx _ _ _ q57 _
        (@Rep.reidx _ _ _ q57 q59 q60 q62) q68) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q61 _ (fun i => q63 (q68.run i)) q83 (Rep.reidx q64 q68) :); have q85 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Store ρ.1.1.1.1.2) (stores s) _ q67 _ q69 q84 q70 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Tag) (tags s) _ q57 _ (fun i => q59 (q62.run (q68.run i))) q72 (@Rep.reidx _ _ _ q57 _
        (@Rep.reidx _ _ _ q57 q59 q60 q62) q68) :); have q87 := (@Transfer.Prog.models_push q68.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Tag) (fun ρ => ρ.1.2.Target) (targets s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet)
        (fun ρ => ρ.2.Tag) (tags s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q57) (Claim.target q49) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q50.run (q58.run (q62.run
        (q68.run i))))))⟩, q59 (q62.run (q68.run i))⟩) (fun i => (q51 (q58.run (q62.run (q68.run i)))).target) q86 q79 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@instZeroCoef._proof_1 s q57 (Claim.target q49)) _ q87 :);
        have q89 := (Transfer.tr_eq _ _ (Expr.row (Claim.expr q49) q57 q61 q67) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q85) q88 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q76) q89 :) :); (Transfer.tr_all (stores s) _
        (fun i => i ∉ U → Expr.row (Claim.expr q49) q57 q61 i = 0) (fun i i_1 => i_1 ∉ q13 (q50.run (q58.run (q62.run i))) → DFunLike.coe (q51 (q58.run
        (q62.run i))).expr { tag := q59 (q62.run i), time := q63 i, store := i_1 } = 0) q66 q91 :) :); (Transfer.tr_all _ _ (fun t => ∀ i ∉ U, Expr.row (Claim.expr q49) q57 t i = 0) (fun i t => ∀ i_1 ∉ q13 (q50.run
        (q58.run i)), DFunLike.coe (q51 (q58.run i)).expr { tag := q59 i, time := t, store := i_1 } = 0) (@Transfer.tr_std q58.stage Type ℝ) q93 :) :); have q96 := (Transfer.tr_all (tags s) _ (fun k => ∀ (t : Obj.El
        (fixed ℝ)), ∀ i ∉ U, Expr.row (Claim.expr q49) k t i = 0) (fun i k => ∀ (t : ℝ), ∀ i_1 ∉ q13 (q50.run i), DFunLike.coe (q51 i).expr { tag := k, time := t, store := i_1 } = 0) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q9) q12) q50))) q95 :); (Transfer.tr_arrow _ (Expr.On
        (Claim.expr q49) U) _ _ q56 q96 :) :); have q99 := (Transfer.tr_all q4 _ (fun c => c ∈ g → Expr.On (Claim.expr c) U) (fun i c => c ∈ q10 (q12.run i) → ∀ (k : (q2 (q9.run (q12.run i))).Tag)
        (t : ℝ), ∀ i_1 ∉ q13 i, DFunLike.coe c.expr { tag := k, time := t, store := i_1 } = 0) (@Transfer.Prog.rep_readType _ _ _ _ _ q15) q98 :); have q102 := (fun (q100 : ShelfModel.Sample) => @q0 (q2 (q9.run (q12.run q100))) (q10
        (q12.run q100)) (q13 q100) :); have q103 := (Transfer.finish _ _ (Transfer.tr_iff _ (On g U) _ _ q48 q99) q102 :); (Transfer.doneBase q12.stage _ q103 :) :); (Transfer.discharge _ _ (regions s) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q9))) q104 :) :); (Transfer.discharge _ _ (HFinset q4) _ _ q8 q106 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q107 :)
      exact Transfer.doneClose _ _ q109); clear s g U footprint_sub; intro s g U)
  constructor
  · intro h c m k t i n
    by_contra v; exact n (h ⟨c,m,k,t,v⟩)
  · rintro h i ⟨c,m,k,t,v⟩
    by_contra n; exact v (h c m k t i n)

def Expr.home (x : Expr a) := x.footprint.home
def Guard.home (g : Guard s) := g.footprint.home

theorem legal_must : Legal (@Region.must s) := by
  have e : @Region.must s = fun U => opack Region.must U := by funext U; (suffices q0 : ∀ {s : Alphabet} (U : Set (Alphabet.Store s)), (fun j => ∀ (D : Finset (Alphabet.Owner s)), (∀ j ∈ D, ∀ ⦃i : Alphabet.Owner s⦄, i ∈ Finset.image
                                                                            (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun (DFunLike.coe
                                                                            (Alphabet.messageCode s)) j.handle).parents → i ∈ D) → (∀ ⦃i : Alphabet.Store s⦄, i ∈ U → i ∈ {x | x.owner ∈ D}) → j ∈ D) = (fun x j => ∀ (D : Finset
                                                                            (Alphabet.Owner s)), (∀ j ∈ D, ∀ ⦃i : Alphabet.Owner s⦄, i ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun (DFunLike.coe
                                                                            (Alphabet.messageCode s)) j.handle).parents → i ∈ D) → (∀ ⦃i : Alphabet.Store s⦄, i ∈ x → i ∈ {x | x.owner ∈ D}) → j ∈ D) U from (by
                                                                             set_option backward.isDefEq.respectTransparency false in
                                                                             let q7 := regions s
                                                                             let q9 := owners s
                                                                             let q15 := GermKit.U.standard (Type 1)
                                                                             let q22 := HFinset q9
                                                                             let q84 := IPred q9
                                                                             have q182 := fun (q1 : ShelfModel.Stage) => have q180 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q178 := (fun (q4 : Reidx q1)
                                                                               (q5 : (i : ShelfModel.Sample) → Set (Alphabet.Store (q2 (q4.run i)))) (q6 : Rep q4.stage U q5) => have q82 := (fun (q8 : Obj.El q9) (q10 : Reidx q4.stage)
                                                                               (q11 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run (q10.run i)))) (q12 : Rep q10.stage q8 q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                                                               have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q15 _ q9 _
                                                                               (fun i => Alphabet.Owner (q2 (q4.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                               Finset ρ.2) _ _ q16 :); have q80 := (fun (q18 : Board s) (q19 : Reidx q10.stage) (q20 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q4.run (q10.run
                                                                               (q19.run i)))))) (q21 : Rep q19.stage q18 q20) => have q55 := (fun (q23 : Owner s) (q24 : Reidx q19.stage) (q25 : (i : ShelfModel.Sample) → Alphabet.Owner (q2
                                                                               (q4.run (q10.run (q19.run (q24.run i)))))) (q26 : Rep q24.stage q23 q25) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q19) q24 :);
                                                                               have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q10.run (q19.run (q24.run i)))))
                                                                               (@Transfer.Prog.models_empty q24.stage) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q28 :);
                                                                               have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q15 _ q9 _ (fun i => Alphabet.Owner (q2 (q4.run (q10.run (q19.run (q24.run i))))))
                                                                               (@Transfer.Prog.models_empty q24.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q22 _ q18 _ (fun i => q20 (q24.run i)) q30
                                                                               (@Rep.reidx _ q22 _ q18 q20 q21 q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ q23 _ q25 q31 q26 :);
                                                                               have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q32 :); have q39 := (@Board.tick._proof_1 s (Message.parents (Owner.readout q23))
                                                                               (Owner.time q23) :); have q53 := (fun (q34 : Obj.El q9) (q35 : Reidx q24.stage) (q36 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run (q10.run (q19.run
                                                                               (q24.run (q35.run i))))))) (q37 : Rep q35.stage q34 q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q15 _ q9 _ (fun i => Alphabet.Owner (q2
                                                                               (q4.run (q10.run (q19.run (q24.run (q35.run i))))))) (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                               (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ s _ q27 q35))) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                               (@Owner.time._proof_1 s q23) _ (@Transfer.Prog.models_push _ _ _ q9 _ q23 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
                                                                               (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ s _ q27 q35)) (@Rep.reidx _ q9 _ q23 q25 q26 q35)) :); have q41 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q10.run (q19.run (q24.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage)
                                                                               (@Rep.reidx _ _ _ s _ q27 q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Owner.time q23) _ (fun i => (q25
                                                                               (q35.run i)).time) q41 q40 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.readout._proof_2 s q23) _ (@Transfer.Prog.models_push _ _ _ q9 _ q23 _ _ q41
                                                                               (@Rep.reidx _ q9 _ q23 q25 q26 q35)) :); have q44 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2)
                                                                               (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Owner.readout q23) (fun i => ⟨PUnit.unit, q2 (q4.run
                                                                               (q10.run (q19.run (q24.run (q35.run i)))))⟩) (fun i => Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run (q10.run (q19.run (q24.run
                                                                               (q35.run i)))))))) (q25 (q35.run i)).handle) q41 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@Message.parents._proof_1 s
                                                                               (Owner.readout q23)) _ q44 :); have q46 := (@Transfer.Prog.models_push q35.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset
                                                                               (Alphabet.Owner ρ.1.2)) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                               (fixed Alphabet) Transfer.Prog.empty s) (Owner.time q23)) (Message.parents (Owner.readout q23)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q19.run (q24.run
                                                                               (q35.run i)))))⟩, (q25 (q35.run i)).time⟩) (fun i => (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run (q10.run (q19.run (q24.run
                                                                               (q35.run i)))))))) (q25 (q35.run i)).handle).parents) q42 q45 :); have q47 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Type 1) (fun ρ =>
                                                                               Finset ρ.2) q22 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q15 Transfer.Prog.empty q9) (Owner.parents q23) (fun i => ⟨PUnit.unit, Alphabet.Owner (q2 (q4.run
                                                                               (q10.run (q19.run (q24.run (q35.run i))))))⟩) (fun i => Finset.image (fun j => Alphabet.Owner.tick j (q25 (q35.run i)).time) (Function.invFun (DFunLike.coe
                                                                               (Alphabet.messageCode (q2 (q4.run (q10.run (q19.run (q24.run (q35.run i)))))))) (q25 (q35.run i)).handle).parents) q38
                                                                               (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q46) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ q34 _ q36 q47 q37 :);
                                                                               have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q22 _ q18 _ (fun i =>
                                                                               q20 (q24.run (q35.run i))) q38 (@Rep.reidx _ q22 _ q18 _ (@Rep.reidx _ q22 _ q18 q20 q21 q24) q35) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               ρ.1.2) q9 _ q34 _ q36 q50 q37 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q51 :); (Transfer.tr_arrow _ _ _ _ q49 q52 :) :);
                                                                               have q54 := (Transfer.tr_all q9 _ (fun ⦃i⦄ => i ∈ Owner.parents q23 → i ∈ q18) (fun i ⦃i_1⦄ => i_1 ∈ Finset.image (fun j => Alphabet.Owner.tick j (q25 i).time)
                                                                               (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run (q10.run (q19.run (q24.run i))))))) (q25 i).handle).parents → i_1 ∈ q20 (q24.run i)) q29 q53 :);
                                                                               (Transfer.tr_arrow _ _ _ _ q33 q54 :) :); have q56 := (Transfer.tr_all q9 _ (fun j => j ∈ q18 → Owner.parents j ≤ q18) (fun i j =>
                                                                               j ∈ q20 i → ∀ ⦃i_1 : Alphabet.Owner (q2 (q4.run (q10.run (q19.run i))))⦄, i_1 ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun
                                                                               (DFunLike.coe (Alphabet.messageCode (q2 (q4.run (q10.run (q19.run i)))))) j.handle).parents → i_1 ∈ q20 i) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                               (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q4) q10) q19))) q55 :);
                                                                               have q71 := (fun (q57 : Store s) (q58 : Reidx q19.stage) (q59 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q10.run (q19.run (q58.run i))))))
                                                                               (q60 : Rep q58.stage q57 q59) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q19) q58 :); have q62 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q10.run (q19.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q61 :);
                                                                               have q63 := (Rep.reidx (@Rep.reidx _ q7 _ U _ (@Rep.reidx _ q7 _ U q5 q6 q10) q19) q58 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Set
                                                                               (Alphabet.Store ρ.2)) q7 _ U _ (fun i => q5 (q10.run (q19.run (q58.run i)))) q62 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2)
                                                                               (stores s) _ q57 _ q59 q64 q60 :); have q66 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                               (@Board.area._proof_1 s q18) _ (@Transfer.Prog.models_push _ _ _ q22 _ q18 _ _ q62 (@Rep.reidx _ q22 _ q18 q20 q21 q58)) :);
                                                                               have q68 := (@Transfer.Prog.models_push q58.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                               Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Board.area q18) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q19.run (q58.run i))))⟩) (fun i =>
                                                                               {x | x.owner ∈ q20 (q58.run i)}) q62 q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q57 _ q59 q68 q60 :);
                                                                               have q70 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q69 :); (Transfer.tr_arrow _ _ _ _ q66 q70 :) :); have q72 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q10.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
                                                                               (Rep.reidx q3 q4) q10) q19) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q72 :); have q74 := (@Transfer.tr_all
                                                                               ((q19.stage : ShelfModel.Stage) :) (((stores s) : Obj) :) (((fun i => Alphabet.Store (q2 (q4.run (q10.run (q19.run i))))) : (ShelfModel.Sample → Type 1)) :)
                                                                               (((fun ⦃i⦄ => i ∈ U → i ∈ Board.area q18) : (⦃i : Store s⦄ → Prop)) :) (((fun i ⦃i_1⦄ => i_1 ∈ q5 (q10.run
                                                                               (q19.run i)) → i_1 ∈ {x | x.owner ∈ q20 i}) : ((i : ShelfModel.Sample) → ⦃i : Alphabet.Store (q2 (q4.run (q10.run (q19.run i))))⦄ → Prop)) :) q73 q71 :);
                                                                               have q75 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q15 _ q9 _ (fun i => Alphabet.Owner (q2 (q4.run (q10.run (q19.run i)))))
                                                                               (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q72) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               Finset ρ.2) q22 _ q18 _ q20 q75 q21 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ q8 _ (fun i => q11 (q19.run i)) q76
                                                                               (Rep.reidx q12 q19) :); have q78 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q77 :); (Transfer.tr_arrow (Board.Closed q18) _ _ _ q56
                                                                               (Transfer.tr_arrow _ _ _ _ q74 q78) :) :); have q81 := (@Transfer.tr_all ((q10.stage : ShelfModel.Stage) :) ((q22 : Obj) :) (((fun i => Finset (Alphabet.Owner
                                                                               (q2 (q4.run (q10.run i))))) : (ShelfModel.Sample → Type 1)) :) (((fun D => Board.Closed D → U ⊆ Board.area D → q8 ∈ D) : (Board s → Prop)) :) (((fun i D =>
                                                                               (∀ j ∈ D, ∀ ⦃i_1 : Alphabet.Owner (q2 (q4.run (q10.run i)))⦄, i_1 ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun (DFunLike.coe
                                                                               (Alphabet.messageCode (q2 (q4.run (q10.run i))))) j.handle).parents → i_1 ∈ D) → (∀ ⦃i_1 : Alphabet.Store (q2 (q4.run (q10.run i)))⦄, i_1 ∈ q5
                                                                               (q10.run i) → i_1 ∈ {x | x.owner ∈ D}) → q11 i ∈ D) : ((i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q4.run (q10.run i)))) → Prop)) :) q17 q80 :);
                                                                               (Transfer.rep_truthData _ _ q81 :) :); have q83 := (opack_rep q9 _ (fun j => truthData (∀ (D : Board s), Board.Closed D → U ⊆ Board.area D → j ∈ D)) _ _
                                                                               (fun i j => ∀ (D : Finset (Alphabet.Owner (q2 (q4.run i)))), (∀ j ∈ D, ∀ ⦃i_1 : Alphabet.Owner (q2 (q4.run i))⦄, i_1 ∈ Finset.image (fun j_1 =>
                                                                               Alphabet.Owner.tick j_1 j.time) (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run i)))) j.handle).parents → i_1 ∈ D) → (∀ ⦃i_1 : Alphabet.Store
                                                                               (q2 (q4.run i))⦄, i_1 ∈ q5 i → i_1 ∈ {x | x.owner ∈ D}) → j ∈ D) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
                                                                               (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) (@Transfer.tr_std q4.stage Type Prop) q82 :); have q85 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               Type 1) q15 _ q7 _ (fun i => Set (Alphabet.Store (q2 (q4.run i)))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                               (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4))) :); have q86 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Type 1) q15 _ q9 _ (fun i => Alphabet.Owner (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                               (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4))) :); have q87 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q86 (@Transfer.tr_std q4.stage Type Prop) :);
                                                                               have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q15 _ q84 _ (fun i =>
                                                                               Alphabet.Owner (q2 (q4.run i)) → Prop) q85 q88 :); have q167 := (fun (q90 : Obj.El q7) (q91 : Reidx q4.stage) (q92 : (i : ShelfModel.Sample) → Set
                                                                               (Alphabet.Store (q2 (q4.run (q91.run i))))) (q93 : Rep q91.stage q90 q92) => have q165 := (fun (q94 : Obj.El q9) (q95 : Reidx q91.stage)
                                                                               (q96 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run (q91.run (q95.run i))))) (q97 : Rep q95.stage q94 q96) => have q98 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q91.run (q95.run i)))) (@Transfer.Prog.models_empty q95.stage) (Rep.reidx (Rep.reidx
                                                                               (Rep.reidx q3 q4) q91) q95) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Type 1) q15 _ q9 _ (fun i => Alphabet.Owner (q2 (q4.run (q91.run (q95.run i))))) (@Transfer.Prog.models_empty q95.stage) q99 :);
                                                                               have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q100 :); have q163 := (fun (q102 : Board s) (q103 : Reidx q95.stage)
                                                                               (q104 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q4.run (q91.run (q95.run (q103.run i))))))) (q105 : Rep q103.stage q102 q104) => have q138 := (fun
                                                                               (q106 : Owner s) (q107 : Reidx q103.stage) (q108 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run (q91.run (q95.run (q103.run (q107.run i)))))))
                                                                               (q109 : Rep q107.stage q106 q108) => have q110 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q91.run (q95.run
                                                                               (q103.run (q107.run i)))))) (@Transfer.Prog.models_empty q107.stage) (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx
                                                                               (Rep.reidx q3 q4) q91) q95) q103) q107) :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q110 :);
                                                                               have q112 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q15 _ q9 _ (fun i => Alphabet.Owner (q2 (q4.run (q91.run (q95.run (q103.run (q107.run i)))))))
                                                                               (@Transfer.Prog.models_empty q107.stage) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q22 _ q102 _ (fun i => q104 (q107.run i)) q112
                                                                               (@Rep.reidx _ q22 _ q102 q104 q105 q107) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ q106 _ q108 q113 q109 :);
                                                                               have q115 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q114 :); have q123 := (@Board.tick._proof_1 s (Message.parents (Owner.readout q106))
                                                                               (Owner.time q106) :); have q136 := (fun (q116 : Obj.El q9) (q117 : Reidx q107.stage) (q118 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run (q91.run
                                                                               (q95.run (q103.run (q107.run (q117.run i)))))))) (q119 : Rep q117.stage q116 q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                               (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q91.run (q95.run (q103.run (q107.run (q117.run i))))))) (@Transfer.Prog.models_empty q117.stage)
                                                                               (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q91) q95) q103) q107) q117) :);
                                                                               have q121 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q15 _ q9 _
                                                                               (fun i => Alphabet.Owner (q2 (q4.run (q91.run (q95.run (q103.run (q107.run (q117.run i)))))))) (@Transfer.Prog.models_empty q117.stage) q121 :);
                                                                               have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.time._proof_1 s q106) _ (@Transfer.Prog.models_push _ _ _ q9 _ q106 _ _ q120
                                                                               (@Rep.reidx _ q9 _ q106 q108 q109 q117)) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Owner.time q106) _ (fun i => (q108
                                                                               (q117.run i)).time) q120 q124 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.readout._proof_2 s q106) _
                                                                               (@Transfer.Prog.models_push _ _ _ q9 _ q106 _ _ q120 (@Rep.reidx _ q9 _ q106 q108 q109 q117)) :); have q127 := (@Transfer.Prog.models_push q117.stage
                                                                               ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                               (fixed Alphabet) Transfer.Prog.empty s) (Owner.readout q106) (fun i => ⟨PUnit.unit, q2 (q4.run (q91.run (q95.run (q103.run (q107.run (q117.run i))))))⟩)
                                                                               (fun i => Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run (q91.run (q95.run (q103.run (q107.run (q117.run i))))))))) (q108
                                                                               (q117.run i)).handle) q120 q126 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@Message.parents._proof_1 s (Owner.readout q106)) _ q127 :);
                                                                               have q129 := (@Transfer.Prog.models_push q117.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q22 (Transfer.Prog.push
                                                                               ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Owner.time q106))
                                                                               (Message.parents (Owner.readout q106)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q91.run (q95.run (q103.run (q107.run (q117.run i))))))⟩, (q108 (q117.run i)).time⟩)
                                                                               (fun i => (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run (q91.run (q95.run (q103.run (q107.run (q117.run i))))))))) (q108
                                                                               (q117.run i)).handle).parents) q125 q128 :); have q130 := (@Transfer.Prog.models_push q117.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q22
                                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q15 Transfer.Prog.empty q9) (Owner.parents q106) (fun i => ⟨PUnit.unit, Alphabet.Owner (q2 (q4.run (q91.run
                                                                               (q95.run (q103.run (q107.run (q117.run i)))))))⟩) (fun i => Finset.image (fun j => Alphabet.Owner.tick j (q108 (q117.run i)).time) (Function.invFun (DFunLike.coe
                                                                               (Alphabet.messageCode (q2 (q4.run (q91.run (q95.run (q103.run (q107.run (q117.run i))))))))) (q108 (q117.run i)).handle).parents) q122
                                                                               (Transfer.Prog.rep_read _ _ _ _ _ q123 _ q129) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ q116 _ q118 q130 q119 :);
                                                                               have q132 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q22 _ q102 _
                                                                               (fun i => q104 (q107.run (q117.run i))) q122 (@Rep.reidx _ q22 _ q102 _ (@Rep.reidx _ q22 _ q102 q104 q105 q107) q117) :);
                                                                               have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ q116 _ q118 q133 q119 :); have q135 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                               ρ.2 ∈ ρ.1.2) _ _ q134 :); (Transfer.tr_arrow _ _ _ _ q132 q135 :) :); have q137 := (Transfer.tr_all q9 _ (fun ⦃i⦄ => i ∈ Owner.parents q106 → i ∈ q102)
                                                                               (fun i ⦃i_1⦄ => i_1 ∈ Finset.image (fun j => Alphabet.Owner.tick j (q108 i).time) (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run (q91.run
                                                                               (q95.run (q103.run (q107.run i)))))))) (q108 i).handle).parents → i_1 ∈ q104 (q107.run i)) q111 q136 :); (Transfer.tr_arrow _ _ _ _ q115 q137 :) :);
                                                                               have q139 := (Transfer.tr_all q9 _ (fun j => j ∈ q102 → Owner.parents j ≤ q102) (fun i j => j ∈ q104 i → ∀ ⦃i_1 : Alphabet.Owner (q2 (q4.run (q91.run (q95.run
                                                                               (q103.run i)))))⦄, i_1 ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run (q91.run
                                                                               (q95.run (q103.run i))))))) j.handle).parents → i_1 ∈ q104 i) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
                                                                               (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q91) q95) q103))) q138 :); have q153 := (fun (q140 : Store s)
                                                                               (q141 : Reidx q103.stage) (q142 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q91.run (q95.run (q103.run (q141.run i)))))))
                                                                               (q143 : Rep q141.stage q140 q142) => have q144 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q91.run (q95.run
                                                                               (q103.run (q141.run i)))))) (@Transfer.Prog.models_empty q141.stage) (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx
                                                                               (Rep.reidx q3 q4) q91) q95) q103) q141) :); have q145 := (Rep.reidx (@Rep.reidx _ q7 _ q90 _ (@Rep.reidx _ q7 _ q90 q92 q93 q95) q103) q141 :);
                                                                               have q146 := (Transfer.Prog.models_push _ (fun ρ => Set (Alphabet.Store ρ.2)) q7 _ q90 _ (fun i => q92 (q95.run (q103.run (q141.run i)))) q144 q145 :);
                                                                               have q147 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q140 _ q142 q146 q143 :); have q148 := (Transfer.Prog.tr_readProp _
                                                                               (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q147 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@Board.area._proof_1 s q102) _
                                                                               (@Transfer.Prog.models_push _ _ _ q22 _ q102 _ _ q144 (@Rep.reidx _ q22 _ q102 q104 q105 q141)) :); have q150 := (@Transfer.Prog.models_push q141.stage
                                                                               ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s)
                                                                               (Board.area q102) (fun i => ⟨PUnit.unit, q2 (q4.run (q91.run (q95.run (q103.run (q141.run i)))))⟩) (fun i => {x | x.owner ∈ q104 (q141.run i)}) q144 q149 :);
                                                                               have q151 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q140 _ q142 q150 q143 :); have q152 := (Transfer.Prog.tr_readProp _
                                                                               (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q151 :); (Transfer.tr_arrow _ _ _ _ q148 q152 :) :); have q154 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                               (Rep.reidx q3 q4) q91) q95) q103 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q91.run (q95.run
                                                                               (q103.run i))))) (@Transfer.Prog.models_empty q103.stage) q154 :); have q156 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Store ρ.2) _ _ q155 :);
                                                                               have q157 := (@Transfer.tr_all ((q103.stage : ShelfModel.Stage) :) (((stores s) : Obj) :) (((fun i => Alphabet.Store (q2 (q4.run (q91.run (q95.run
                                                                               (q103.run i)))))) : (ShelfModel.Sample → Type 1)) :) (((fun ⦃i⦄ => i ∈ q90 → i ∈ Board.area q102) : (⦃i : Store s⦄ → Prop)) :) (((fun i ⦃i_1⦄ => i_1 ∈ q92
                                                                               (q95.run (q103.run i)) → i_1 ∈ {x | x.owner ∈ q104 i}) : ((i : ShelfModel.Sample) → ⦃i : Alphabet.Store (q2 (q4.run (q91.run (q95.run
                                                                               (q103.run i)))))⦄ → Prop)) :) q156 q153 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q15 _ q9 _ (fun i => Alphabet.Owner (q2 (q4.run (q91.run
                                                                               (q95.run (q103.run i)))))) (@Transfer.Prog.models_empty q103.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q155) :); have q159 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Finset ρ.2) q22 _ q102 _ q104 q158 q105 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ q94 _ (fun i => q96 (q103.run i)) q159
                                                                               (Rep.reidx q97 q103) :); have q161 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q160 :); (Transfer.tr_arrow (Board.Closed q102) _ _ _ q139
                                                                               (Transfer.tr_arrow _ _ _ _ q157 q161) :) :); have q164 := (@Transfer.tr_all ((q95.stage : ShelfModel.Stage) :) ((q22 : Obj) :) (((fun i => Finset (Alphabet.Owner
                                                                               (q2 (q4.run (q91.run (q95.run i)))))) : (ShelfModel.Sample → Type 1)) :) (((fun D => Board.Closed D → q90 ⊆ Board.area D → q94 ∈ D) : (Board s → Prop)) :)
                                                                               (((fun i D => (∀ j ∈ D, ∀ ⦃i_1 : Alphabet.Owner (q2 (q4.run (q91.run (q95.run i))))⦄, i_1 ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time)
                                                                               (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run (q91.run (q95.run i)))))) j.handle).parents → i_1 ∈ D) → (∀ ⦃i_1 : Alphabet.Store (q2 (q4.run
                                                                               (q91.run (q95.run i))))⦄, i_1 ∈ q92 (q95.run i) → i_1 ∈ {x | x.owner ∈ D}) → q96 i ∈ D) : ((i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q4.run (q91.run
                                                                               (q95.run i))))) → Prop)) :) q101 q163 :); (Transfer.rep_truthData _ _ q164 :) :); (opack_rep q9 _ (fun j => truthData
                                                                               (∀ (D : Board s), Board.Closed D → q90 ⊆ Board.area D → j ∈ D)) _ _ (fun i j => ∀ (D : Finset (Alphabet.Owner (q2 (q4.run
                                                                               (q91.run i))))), (∀ j ∈ D, ∀ ⦃i_1 : Alphabet.Owner (q2 (q4.run (q91.run i)))⦄, i_1 ∈ Finset.image (fun j_1 => Alphabet.Owner.tick j_1 j.time) (Function.invFun
                                                                               (DFunLike.coe (Alphabet.messageCode (q2 (q4.run (q91.run i))))) j.handle).parents → i_1 ∈ D) → (∀ ⦃i_1 : Alphabet.Store (q2 (q4.run
                                                                               (q91.run i)))⦄, i_1 ∈ q92 i → i_1 ∈ {x | x.owner ∈ D}) → j ∈ D) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
                                                                               (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ s _ (Rep.reidx q3 q4) q91))) (@Transfer.tr_std q91.stage Type Prop) q165 :) :);
                                                                               have q168 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                                               (Rep.reidx q3 q4) :); have q169 := (Transfer.Prog.rep_readType _ (fun ρ => Set (Alphabet.Store ρ.2)) _ _ q168 :); have q170 := (@opack_rep
                                                                               ((q4.stage : ShelfModel.Stage) :) ((q7 : Obj) :) ((q84 : Obj) :) ((Region.must : (Region s → Obj.El q84)) :) (((fun i => Set (Alphabet.Store (q2
                                                                               (q4.run i)))) : (ShelfModel.Sample → Type 1)) :) (((fun i => Alphabet.Owner (q2 (q4.run i)) → Prop) : (ShelfModel.Sample → Type 1)) :) (((fun i x j =>
                                                                               ∀ (D : Finset (Alphabet.Owner (q2 (q4.run i)))), (∀ j ∈ D, ∀ ⦃i_1 : Alphabet.Owner (q2 (q4.run i))⦄, i_1 ∈ Finset.image (fun j_1 =>
                                                                               Alphabet.Owner.tick j_1 j.time) (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run i)))) j.handle).parents → i_1 ∈ D) → (∀ ⦃i_1 : Alphabet.Store
                                                                               (q2 (q4.run i))⦄, i_1 ∈ x → i_1 ∈ {x | x.owner ∈ D}) → j ∈ D) : ((i : ShelfModel.Sample) → Set (Alphabet.Store (q2 (q4.run i))) → Alphabet.Owner (q2
                                                                               (q4.run i)) → Prop)) :) q169 q88 q167 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q7 q84) _ (opack Region.must) _ (fun i x j =>
                                                                               ∀ (D : Finset (Alphabet.Owner (q2 (q4.run i)))), (∀ j ∈ D, ∀ ⦃i_1 : Alphabet.Owner (q2 (q4.run i))⦄, i_1 ∈ Finset.image (fun j_1 =>
                                                                               Alphabet.Owner.tick j_1 j.time) (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run i)))) j.handle).parents → i_1 ∈ D) → (∀ ⦃i_1 : Alphabet.Store
                                                                               (q2 (q4.run i))⦄, i_1 ∈ x → i_1 ∈ {x | x.owner ∈ D}) → j ∈ D) q89 q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ U _ q5 q171 q6 :);
                                                                               have q173 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 q84 (opack Region.must) U) _ q172 :); have q174 := (Transfer.tr_eq _ _ (Region.must U) (ieval
                                                                               (opack Region.must) U) _ _ q83 q173 :); have q176 := (fun (q175 : ShelfModel.Sample) => @q0 (q2 (q4.run q175)) (q5 q175) :); (Transfer.doneBase q4.stage _
                                                                               (Transfer.finish _ _ q174 q176) :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                               (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q180 :)
                                                                             exact Transfer.doneClose _ _ q182); clear s legal_must U; intro s U); rfl
  rw [e]; exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const (opack Region.must) J) ‹Plot x›
