-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Fast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {K : Sig G} {C : HX G K}

structure Drawer (q : Compiler C) {P : Probe} (d : P → ℝˢ) (A : P → K.Wire) where
  T : Obj.{3}
  ne : Nonempty T
  zone : ∀ p, T → C.Zone (A p)
  fast {I : Obj.{3}} (g : I → P) (k : I → T) :
    IsInternal g → IsInternal k → q.Fast (fun i => d (g i)) (fun i => zone (g i) (k i))
  cover {I : Obj.{3}} (g : I → P) (Z : ∀ i, C.Zone (A (g i))) :
    IsInternal g → q.Fast (fun i => d (g i)) Z →
    ∃ k : I → T, IsInternal k ∧ ∀ i, zone (g i) (k i) = Z i

section
variable {P I : Obj} {D : P → Obj} (h : IsInternal D)

theorem open_section {g : I → P} (hg : IsInternal g) {t : I → ISections D}
    (ht : IsInternal t) :
    Boxed (fun i => h.sec (t i) (g i)) := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := hg; obtain ⟨_,rfl⟩ := ht
  unfold Boxed; (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1 qi2 qi3
                 let q7 := GermKit.U.standard (Type u_3)
                 let q13 := Arr P q7
                 have q21 := @Exists.intro (NSA.Obj.El q13) (fun g => ieval qi1 = ieval g) qi1 rfl
                 have q22 := fun (q20 : NSA.Obj.El I) => id (IsInternal.sec._proof_1 q21 (ieval qi2 q20))
                 let q27 := opack (ieval qi1)
                 have q173 := fun (q1 : ShelfModel.Stage) => have q171 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q169 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 P q4) =>
                   have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ P _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type (u_3 + 1))
                   (GermKit.U.standard (Type (u_3 + 1))) _ q7 _ (fun i => Type u_3) q6 (@Transfer.tr_std q1 (Type (u_3 + 1)) (Type u_3)) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q168 := (fun
                   (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q4 (q10.run i) → Type u_3) (q12 : Rep q10.stage qi1 q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2
                   (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ P _ (fun i => q4 (q10.run i)) q14
                   (Rep.reidx q5 q10) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q167 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → q2 (q10.run (q17.run i)) → q4 (q10.run
                   (q17.run i))) (q19 : Rep q17.stage qi2 q18) => have q56 : (∀ (q23 : NSA.Obj.El I) (q24 : Reidx q17.stage) (q25 : (i : ShelfModel.Sample) → q2 (q10.run (q17.run (q24.run i)))), Rep q24.stage (α := fun
                                                                    (i : ShelfModel.Sample) => q2 (q10.run (q17.run (q24.run i)))) q23 q25 → Transfer.Tr q24.stage (ieval q27 (ieval qi2 q23) = ieval qi1 (ieval qi2 q23)) fun
                                                                    (i : ShelfModel.Sample) => Eq.{u_3 + 2} (α := (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) × (ρ.fst (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_2) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)))) =>
                                                                    ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)).snd (β := fun
                                                                    (x : PUnit.{1}) => Type u_2) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1))).fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)).snd
                                                                    (β := fun (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) =>
                                                                    Type (u_3 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_2) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1))) (Sigma.mk (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit (q4 (q10.run (q17.run (q24.run i))))) (Type u_3)) fun
                                                                    (x : Sigma.snd (β := fun (x : PUnit.{1}) => Type u_2) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)) (Sigma.mk (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit (q4 (q10.run (q17.run (q24.run i))))) (Type u_3)))) => q11
                                                                    (q17.run (q24.run i)) x) (q18 (q24.run i) (q25 i))).1.1.2) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) × (ρ.fst (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_2) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)))) =>
                                                                    ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)).snd (β := fun
                                                                    (x : PUnit.{1}) => Type u_2) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1))).fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)).snd
                                                                    (β := fun (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) =>
                                                                    Type (u_3 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_2) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1))) (Sigma.mk (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit (q4 (q10.run (q17.run (q24.run i))))) (Type u_3)) fun
                                                                    (x : Sigma.snd (β := fun (x : PUnit.{1}) => Type u_2) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)) (Sigma.mk (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit (q4 (q10.run (q17.run (q24.run i))))) (Type u_3)))) => q11
                                                                    (q17.run (q24.run i)) x) (q18 (q24.run i) (q25 i)) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) =>
                                                                    Type (u_3 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_2) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)))) × ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)).snd (β := fun (x : PUnit.{1}) =>
                                                                    Type u_2) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1))).fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)).snd (β := fun
                                                                    (x : PUnit.{1}) => Type u_2)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) =>
                                                                    Type (u_3 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_2) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)))) => ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)).snd (β := fun (x : PUnit.{1}) =>
                                                                    Type u_2) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1))).fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)).snd (β := fun
                                                                    (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type
                                                                    (u_3 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_2) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1))) (Sigma.mk (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit (q4 (q10.run (q17.run (q24.run i))))) (Type u_3)) fun
                                                                    (x : Sigma.snd (β := fun (x : PUnit.{1}) => Type u_2) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)) (Sigma.mk (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type u_2) => Type (u_3 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit (q4 (q10.run (q17.run (q24.run i))))) (Type u_3)))) => q11
                                                                    (q17.run (q24.run i)) x) (q18 (q24.run i) (q25 i))).2) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) × (ρ.1.2 → ρ.2)) => ρ.1.1.2)
                                                                    (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) => ρ.1.2 → ρ.2) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_2) => Type (u_3 + 1)) (Sigma.mk
                                                                    (β := fun (ρ : Unit) => Type u_2) () (q4 (q10.run (q17.run (q24.run i))))) (Type u_3)) (q11 (q17.run (q24.run i)))) ((Sigma.mk (β := fun
                                                                    (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                                                                    (ρ : (_ : Unit) × Type u_1) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd
                                                                    (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun
                                                                    (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun
                                                                    (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2) (Sigma.mk (β := fun
                                                                    (ρ : Unit) => Type u_1) () (q2 (q10.run (q17.run (q24.run i))))) (q4 (q10.run (q17.run (q24.run i))))) (q18 (q24.run i)))
                                                                    (q25 i) : (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd
                                                                    (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) =>
                                                                    Type u_2).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd
                                                                    (β := fun (ρ : Unit) => Type u_1)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd
                                                                    (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) => ρ.fst
                                                                    (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2)).fst (β := fun
                                                                    (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) => ρ.fst (β := fun
                                                                    (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2)) (Sigma.mk (β := fun
                                                                    (ρ : (_ : Unit) × Type u_1) => Type u_2) (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (q2 (q10.run (q17.run (q24.run i))))) (q4 (q10.run (q17.run (q24.run i))))) (q18
                                                                    (q24.run i))) (q25 i)).2) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) × (ρ.1.2 → ρ.2)) × ρ.1.1.2).1.2 (Sigma.mk (β := fun
                                                                    (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) =>
                                                                    ρ.1.2 → ρ.2) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_2) => Type (u_3 + 1)) (Sigma.mk (β := fun (ρ : Unit) => Type u_2) () (q4 (q10.run (q17.run (q24.run i)))))
                                                                    (Type u_3)) (q11 (q17.run (q24.run i)))) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) =>
                                                                    Type u_2).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2))) => ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                                                                    (ρ : (_ : Unit) × Type u_1) => Type u_2)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun
                                                                    (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                                                                    (ρ : (_ : Unit) × Type u_1) => Type u_2)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2) (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (q2 (q10.run (q17.run
                                                                    (q24.run i))))) (q4 (q10.run (q17.run (q24.run i))))) (q18 (q24.run i))) (q25 i) : (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) × (ρ.fst (β := fun
                                                                    (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2))) × ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                                                                    (ρ : (_ : Unit) × Type u_1) => Type u_2)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun (ρ : Unit) => Type u_1)).1.2 (Sigma.mk (β := fun
                                                                    (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                                                                    (ρ : (_ : Unit) × Type u_1) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd
                                                                    (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun
                                                                    (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type u_2) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2).snd (β := fun
                                                                    (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_1) => Type u_2) (Sigma.mk (β := fun
                                                                    (ρ : Unit) => Type u_1) () (q2 (q10.run (q17.run (q24.run i))))) (q4 (q10.run (q17.run (q24.run i))))) (q18 (q24.run i))) (q25 i)).2)).2)) := (fun (q23 : NSA.Obj.El I)
                   (q24 : Reidx q17.stage) (q25 : (i : ShelfModel.Sample) → q2 (q10.run (q17.run (q24.run i)))) (q26 : Rep q24.stage q23 q25) => let q28 := (ieval qi2 q23 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                   (GermKit.U.standard (Type u_2)) _ P _ (fun i => q4 (q10.run (q17.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q17) q24) :); have q30 := (@Transfer.tr_std q24.stage
                   (Type (u_3 + 1)) (Type u_3) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type (u_3 + 1)) (GermKit.U.standard (Type (u_3 + 1))) _ q7 _ (fun i => Type u_3) q29 q30 :); have q44 := (fun (q32 : NSA.Obj.El P)
                   (q33 : Reidx q24.stage) (q34 : (i : ShelfModel.Sample) → q4 (q10.run (q17.run (q24.run (q33.run i))))) (q35 : Rep q33.stage q32 q34) => have q36 := (@Transfer.tr_std q33.stage (Type (u_3 + 1)) (Type u_3) :);
                   have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q17) q24) q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ P _ (fun i => q4 (q10.run (q17.run (q24.run
                   (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type (u_3 + 1)) (GermKit.U.standard (Type (u_3 + 1))) _ q7 _ (fun i => Type u_3) q38 q36 :);
                   have q40 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q17) q24) q33 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q17.run (q24.run (q33.run i)))) q39 q40 :);
                   have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P _ q32 _ q34 q41 q35 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1 q32) _ q42 :) :); have q45 := (opack_rep _ _ (ieval qi1) _ _ (fun i x =>
                   q11 (q17.run (q24.run i)) x) (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q17) q24) q30 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ q27 _ (fun i x => q11 (q17.run (q24.run i)) x) q31 q45 :);
                   have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q10.run (q17.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx
                   (Rep.reidx q3 q10) q17) q24) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ P _ (fun i => q4 (q10.run (q17.run (q24.run i)))) q47 (Rep.reidx (Rep.reidx
                   (Rep.reidx q5 q10) q17) q24) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P) _ qi2 _ (fun i => q18 (q24.run i)) q48 (Rep.reidx q19 q24) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
                   ρ.1.1.2) I _ q23 _ q25 q49 q26 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P qi2 q23) _ q50 :); have q52 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type
                   (u_3 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) P (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) (fun ρ => ρ.1.2 → ρ.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => Type
                   (u_3 + 1)) (GermKit.U.standard (Type (u_3 + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty P) q7) q27) q28 (fun i => ⟨⟨⟨PUnit.unit, q4 (q10.run (q17.run
                   (q24.run i)))⟩, Type u_3⟩, fun x => q11 (q17.run (q24.run i)) x⟩) (fun i => q18 (q24.run i) (q25 i)) q46 q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 q27 q28) _ q52 :);
                   have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1 q28) _ (@Transfer.Prog.models_push _ _ _ P _ q28 _ _ (@Transfer.Prog.models_push _ _ _ q13 _ qi1 _ _ q31 (Rep.reidx
                   (Rep.reidx q12 q17) q24)) q51) :); (Transfer.tr_eq _ _ (ieval q27 q28) (ieval qi1 q28) _ _ q53 q54 :) :); have q57 := (@Transfer.tr_all q17.stage I (fun i => q2 (q10.run (q17.run i))) (fun i => ieval q27
                   (ieval qi2 i) = ieval qi1 (ieval qi2 i)) (fun i i_1 => q11 (q17.run i) (q18 i i_1) = q11 (q17.run i) (q18 i i_1)) (Rep.reidx (Rep.reidx q3 q10) q17) q56 :); have q166 := (fun (q58 : Reidx q17.stage)
                   (q59 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q10.run (q17.run (q58.run i)))), q11 (q17.run (q58.run i)) (q18 (q58.run i) i_1) = q11 (q17.run (q58.run i)) (q18 (q58.run i) i_1)) => have q60 := (Transfer.Prog.models_push _
                   (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q10.run (q17.run (q58.run i)))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q58) :);
                   have q61 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ P _ (fun i => q4 (q10.run (q17.run (q58.run i)))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx
                   (Rep.reidx q5 q10) q17) q58) :); have q62 := (@Transfer.tr_std q58.stage (Type (u_3 + 1)) (Type u_3) :); have q75 := (fun (q63 : NSA.Obj.El P) (q64 : Reidx q58.stage) (q65 : (i : ShelfModel.Sample) → q4 (q10.run (q17.run
                   (q58.run (q64.run i))))) (q66 : Rep q64.stage q63 q65) => have q67 := (@Transfer.tr_std q64.stage (Type (u_3 + 1)) (Type u_3) :); have q68 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q17) q58) q64 :);
                   have q69 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ P _ (fun i => q4 (q10.run (q17.run (q58.run (q64.run i))))) (@Transfer.Prog.models_empty q64.stage) q68 :);
                   have q70 := (Transfer.Prog.models_push _ (fun ρ => Type (u_3 + 1)) (GermKit.U.standard (Type (u_3 + 1))) _ q7 _ (fun i => Type u_3) q69 q67 :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q17) q58) q64 :);
                   have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q17.run (q58.run (q64.run i)))) q70 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P _ q63 _ q65 q72 q66 :);
                   (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1 q63) _ q73 :) :); have q76 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q11 (q17.run (q58.run i)) x) (Rep.reidx (Rep.reidx
                   (Rep.reidx q5 q10) q17) q58) q62 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u_3) (Arr P (fixed (Type u_3))) _ (opack (ieval qi1)) _ (fun i x => q11 (q17.run (q58.run i)) x) q61 q76 :);
                   have q78 := (Transfer.Prog.rep_readType _ (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_2 u_3)) (GermKit.U.standard (Type (max u_2 u_3))) _ (ISections
                   (ieval qi1)) _ (fun i => (x : q4 (q10.run (q17.run (q58.run i)))) → q11 (q17.run (q58.run i)) x) q60 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q164 := (fun
                   (q81 : Reidx q58.stage) (q82 : (i : ShelfModel.Sample) → q2 (q10.run (q17.run (q58.run (q81.run i)))) → (x : q4 (q10.run (q17.run (q58.run (q81.run i))))) → q11 (q17.run (q58.run (q81.run i))) x)
                   (q83 : Rep q81.stage qi3 q82) => have q84 := (@Transfer.tr_std q81.stage (Type (u_3 + 1)) GermKit.D :); have q85 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q58) q81 :);
                   have q86 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q10.run (q17.run (q58.run (q81.run i))))) (@Transfer.Prog.models_empty q81.stage) q85 :);
                   have q87 := (Transfer.Prog.models_push _ (fun ρ => Type (u_3 + 1)) (GermKit.U.standard (Type (u_3 + 1))) _ Dyn _ (fun i => GermKit.D) q86 q84 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ =>
                   ρ.1.2 → ρ.2) _ _ q87 :); have q158 := (fun (q89 : NSA.Obj.El.{max u_1 (u_3 + 1)} (Arr.{u_1, u_3 + 1} I Dyn.{u_3})) (q90 : Reidx q81.stage) (q91 : (i : ShelfModel.Sample) → q2 (@Reidx.run q1 q10 (@Reidx.run
                   (@Reidx.stage q1 q10) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q17) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q17) q58) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                   (@Reidx.stage q1 q10) q17) q58) q81) q90 i))))) → GermKit.D.{u_3}) (q92 : Rep q90.stage q89 q91) =>
                   have q156 : (∀ (q93 : NSA.Obj.El I) (q94 : Reidx q90.stage) (q95 : (i : ShelfModel.Sample) → q2 (q10.run (q17.run (q58.run (q81.run (q90.run (q94.run i))))))), Rep q94.stage (α := fun (i : ShelfModel.Sample) => q2
                     (q10.run (q17.run (q58.run (q81.run (q90.run (q94.run i))))))) q93 q95 → Transfer.Tr q94.stage (ibox (A := ieval qi1 (ieval qi2 q93)) (IsInternal.sec q21 (ieval qi3 q93) (ieval qi2 q93)) = ieval q89 q93) fun
                     (i : ShelfModel.Sample) => { type := (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_3) => ρ.snd (β := fun (x : PUnit.{1}) => Type u_3)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_3) PUnit.unit (q11 (q17.run
                                                    (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i)))) (cast (α := (Sigma.mk (β := fun
                                                    (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_3) × Type u_3 // Eq.{u_3 + 2} (α := Type u_3) ρ.1.2 ρ.2 }) => ρ.1.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_3) => Type u_3) (Sigma.mk
                                                    (β := fun (ρ : PUnit.{1}) => Type u_3) PUnit.unit (q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i)))) (q11 (q17.run (q58.run
                                                    (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i))), q59 (q81.run (q90.run (q94.run i)))
                                                    (q95 i)⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type u_3) × Type u_3 // Eq.{u_3 + 2} (α := Type u_3) ρ.1.2 ρ.2 }) (q82 (q90.run (q94.run i)) (q95 i) (q18 (q58.run (q81.run (q90.run (q94.run i))))
                                                    (q95 i)))).1.1.1.2) (itransport._proof_1.{u_3} (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_3) × Type u_3 // Eq.{u_3 + 2} (α := Type u_3) ρ.1.2 ρ.2 }) => ρ.1.1.2)
                                                    (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_3) => Type u_3) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type u_3) PUnit.unit (q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18
                                                    (q58.run (q81.run (q90.run (q94.run i)))) (q95 i)))) (q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i))), q59 (q81.run
                                                    (q90.run (q94.run i))) (q95 i)⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type u_3) × Type u_3 // Eq.{u_3 + 2} (α := Type u_3) ρ.1.2 ρ.2 }) (q82 (q90.run (q94.run i)) (q95 i) (q18 (q58.run (q81.run
                                                    (q90.run (q94.run i)))) (q95 i))))) (q82 (q90.run (q94.run i)) (q95 i) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i))))).1.2, val := (Sigma.mk (β := fun
                                                    (ρ : (_ : PUnit.{1}) × Type u_3) => ρ.snd (β := fun (x : PUnit.{1}) => Type u_3)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_3) PUnit.unit (q11 (q17.run (q58.run (q81.run (q90.run
                                                    (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i)))) (cast (α := (Sigma.mk (β := fun
                                                    (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_3) × Type u_3 // Eq.{u_3 + 2} (α := Type u_3) ρ.1.2 ρ.2 }) => ρ.1.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_3) => Type u_3) (Sigma.mk
                                                    (β := fun (ρ : PUnit.{1}) => Type u_3) PUnit.unit (q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i)))) (q11 (q17.run (q58.run
                                                    (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i))), q59 (q81.run (q90.run (q94.run i)))
                                                    (q95 i)⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type u_3) × Type u_3 // Eq.{u_3 + 2} (α := Type u_3) ρ.1.2 ρ.2 }) (q82 (q90.run (q94.run i)) (q95 i) (q18 (q58.run (q81.run (q90.run (q94.run i))))
                                                    (q95 i)))).1.1.1.2) (itransport._proof_1.{u_3} (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_3) × Type u_3 // Eq.{u_3 + 2} (α := Type u_3) ρ.1.2 ρ.2 }) => ρ.1.1.2)
                                                    (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_3) => Type u_3) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type u_3) PUnit.unit (q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18
                                                    (q58.run (q81.run (q90.run (q94.run i)))) (q95 i)))) (q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i))), q59 (q81.run
                                                    (q90.run (q94.run i))) (q95 i)⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type u_3) × Type u_3 // Eq.{u_3 + 2} (α := Type u_3) ρ.1.2 ρ.2 }) (q82 (q90.run (q94.run i)) (q95 i) (q18 (q58.run (q81.run
                                                    (q90.run (q94.run i)))) (q95 i))))) (q82 (q90.run (q94.run i)) (q95 i) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i))))).2 : GermKit.D.{u_3} } = (Sigma.mk (β := fun
                     (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type (u_3 + 1)) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1)).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type
                     (u_3 + 1)))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type (u_3 + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1)).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                     (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1))).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1)).snd (β := fun (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type
                     (u_3 + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1)).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1))) (Sigma.mk (β := fun
                     (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1)) (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (q2 (q10.run (q17.run (q58.run (q81.run (q90.run (q94.run i)))))))) GermKit.D) (q91 (q94.run i)))
                     (q95 i) : (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type (u_3 + 1)) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1)).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) =>
                     Type (u_3 + 1)))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type (u_3 + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1)).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                     (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1))).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1)).snd (β := fun (ρ : Unit) => Type u_1)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type
                     (u_3 + 1)) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1)).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1)))) => ρ.fst (β := fun
                     (ρ : (_ : (_ : Unit) × Type u_1) × Type (u_3 + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1)).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type
                     (u_3 + 1))).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1)).snd (β := fun (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type (u_3 + 1)) => ρ.fst (β := fun
                     (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1)).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1))) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_3 + 1))
                     (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (q2 (q10.run (q17.run (q58.run (q81.run (q90.run (q94.run i)))))))) GermKit.D) (q91 (q94.run i))) (q95 i)).2) := (fun (q93 : NSA.Obj.El I) (q94 : Reidx q90.stage)
                   (q95 : (i : ShelfModel.Sample) → q2 (q10.run (q17.run (q58.run (q81.run (q90.run (q94.run i))))))) (q96 : Rep q94.stage q93 q95) => let q97 := (ieval qi2 q93 :); let q98 := (ieval qi1 q97 :);
                   let q99 := (IsInternal.sec q21 (ieval qi3 q93) q97 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ P _ (fun i => q4 (q10.run (q17.run (q58.run (q81.run (q90.run
                   (q94.run i))))))) (@Transfer.Prog.models_empty q94.stage) (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q17) q58) q81) q90) q94) :);
                   have q101 := (@Transfer.tr_std q94.stage (Type (u_3 + 1)) (Type u_3) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type (u_3 + 1)) (GermKit.U.standard (Type (u_3 + 1))) _ q7 _ (fun i => Type u_3) q100 q101 :);
                   have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q17.run (q58.run (q81.run (q90.run (q94.run i)))))) q102 (@Rep.reidx _ q13 _ qi1 _ (@Rep.reidx _ q13 _ qi1 _
                   (@Rep.reidx _ q13 _ qi1 _ (Rep.reidx (Rep.reidx q12 q17) q58) q81) q90) q94) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q10.run (q17.run (q58.run
                   (q81.run (q90.run (q94.run i))))))) (@Transfer.Prog.models_empty q94.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q85 q90) q94) :); have q105 := (Rep.reidx (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P _ (Rep.reidx
                   (Rep.reidx (Rep.reidx q5 q10) q17) q58) q81) q90) q94 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ P _ (fun i => q4 (q10.run (q17.run (q58.run (q81.run (q90.run
                   (q94.run i))))))) q104 q105 :); have q107 := (Rep.reidx (@Rep.reidx _ _ _ qi2 _ (@Rep.reidx _ _ _ qi2 _ (@Rep.reidx _ _ _ qi2 q18 q19 q58) q81) q90) q94 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                   (Arr I P) _ qi2 _ (fun i => q18 (q58.run (q81.run (q90.run (q94.run i))))) q106 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q93 _ q95 q108 q96 :);
                   have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P qi2 q93) _ q109 :); have q111 := (@Transfer.Prog.models_push q94.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) × (ρ.1.2 → ρ.2))
                   (fun ρ => ρ.1.1.2) P (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) (fun ρ => ρ.1.2 → ρ.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => Type (u_3 + 1)) (GermKit.U.standard (Type
                   (u_3 + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty P) q7) qi1) q97 (fun i => ⟨⟨⟨PUnit.unit, q4 (q10.run (q17.run (q58.run (q81.run (q90.run
                   (q94.run i))))))⟩, Type u_3⟩, q11 (q17.run (q58.run (q81.run (q90.run (q94.run i)))))⟩) (fun i => q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i)) q103 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
                   (@ieval._proof_1 P q7 qi1 q97) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) q7 _ q98 _ (fun i => q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run
                   (q94.run i)))) (q95 i))) (@Transfer.Prog.models_empty q94.stage) q112 :); have q114 := (itransport._proof_2 _ _ (IsInternal.sec._proof_1 q21 q97) (deval (ieval qi3 q93) q97) :); have q117 := (fun
                   (q115 : ShelfModel.Sample) => q59 (q81.run (q90.run (q94.run q115))) (q95 q115) :); have q129 := (fun (q118 : NSA.Obj.El P) (q119 : Reidx q94.stage) (q120 : (i : ShelfModel.Sample) → q4 (q10.run (q17.run (q58.run (q81.run
                   (q90.run (q94.run (q119.run i)))))))) (q121 : Rep q119.stage q118 q120) => have q122 := (Rep.reidx (@Rep.reidx _ q13 _ qi1 _ (@Rep.reidx _ q13 _ qi1 _ (@Rep.reidx _ q13 _ qi1 _ (Rep.reidx
                   (Rep.reidx q12 q17) q58) q81) q90) q94) q119 :); have q123 := (@Transfer.tr_std q119.stage (Type (u_3 + 1)) (Type u_3) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                   (Type u_2)) _ P _ (fun i => q4 (q10.run (q17.run (q58.run (q81.run (q90.run (q94.run (q119.run i)))))))) (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ _ _ P _ q105 q119) :);
                   have q125 := (Transfer.Prog.models_push _ (fun ρ => Type (u_3 + 1)) (GermKit.U.standard (Type (u_3 + 1))) _ q7 _ (fun i => Type u_3) q124 q123 :); have q126 := (Transfer.Prog.models_push _ (fun ρ =>
                   ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q17.run (q58.run (q81.run (q90.run (q94.run (q119.run i))))))) q125 q122 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P _ q118 _ q120 q126 q121 :);
                   (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1 q118) _ q127 :) :); have q130 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) x) q105 q101 q129 :);
                   have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ q27 _ (fun i x => q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) x) q102 q130 :); have q132 := (@Transfer.Prog.models_push q94.stage
                   ((ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) P (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_2) × Type (u_3 + 1)) (fun ρ => ρ.1.2 → ρ.2) q13 (Transfer.Prog.push
                   ((_ : PUnit.{1}) × Type u_2) (fun ρ => Type (u_3 + 1)) (GermKit.U.standard (Type (u_3 + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty P) q7) q27) q97 (fun i =>
                   ⟨⟨⟨PUnit.unit, q4 (q10.run (q17.run (q58.run (q81.run (q90.run (q94.run i))))))⟩, Type u_3⟩, fun x => q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) x⟩) (fun i => q18 (q58.run (q81.run (q90.run (q94.run i))))
                   (q95 i)) q131 q110 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 q27 q97) _ q132 :); let q134 := (ieval q27 q97 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) q7 _ q134 _
                   (fun i => q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i))) (@Transfer.Prog.models_empty q94.stage) q133 :); have q136 := (Transfer.Prog.models_push _
                   (fun ρ => Type u_3) q7 _ q98 _ (fun i => q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i))) q135 q112 :);
                   have q137 := (@Transfer.Prog.models_assumeProof q94.stage ((_ : (_ : PUnit.{1}) × Type u_3) × Type u_3) (fun ρ => ρ.1.2 = ρ.2) (q134 = q98) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_3) (fun ρ => Type u_3) q7
                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_3) q7 Transfer.Prog.empty q134) q98) (IsInternal.sec._proof_1 q21 q97) (fun i => ⟨⟨PUnit.unit, q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run
                   (q90.run (q94.run i)))) (q95 i))⟩, q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i))⟩) q117 q136 :); have q138 := (@deval._proof_1 P (opack (ieval qi1))
                   (ieval qi3 q93) q97 :); have q139 := (@ieval._proof_1 I (ISections (ieval qi1)) qi3 q93 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_2 u_3)) (GermKit.U.standard (Type (max u_2 u_3))) _ (ISections
                   (ieval qi1)) _ (fun i => (x : q4 (q10.run (q17.run (q58.run (q81.run (q90.run (q94.run i))))))) → q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) x) q104 (@Transfer.Prog.rep_readType _ _ _ _ _
                   (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q100 (@opack_rep _ P _ _ _ _ _ q105 q101 q129))) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (ISections (ieval qi1))) _ qi3 _ (fun i => q82
                   (q90.run (q94.run i))) q140 (@Rep.reidx _ _ _ qi3 _ (@Rep.reidx _ _ _ qi3 q82 q83 q90) q94) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q93 _ q95 q141 q96 :);
                   have q143 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u_3) (Arr P (fixed (Type u_3))) _ (opack (ieval qi1)) _ (fun i x => q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) x) q100
                   (@opack_rep _ P _ _ _ _ _ q105 q101 q129) :); have q144 := (@Transfer.Prog.models_push q94.stage ((ρ : (_ : PUnit.{1}) × Type u_2) × (ρ.2 → Type u_3)) (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr (opack (ieval qi1)))
                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => ρ.2 → Type u_3) (Arr P (fixed (Type u_3))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty P) (opack
                   (ieval qi1))) (ieval qi3 q93) (fun i => ⟨⟨PUnit.unit, q4 (q10.run (q17.run (q58.run (q81.run (q90.run (q94.run i))))))⟩, fun x => q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) x⟩) (fun i => q82 (q90.run
                   (q94.run i)) (q95 i)) q143 (Transfer.Prog.rep_read _ _ _ _ _ q139 _ q142) :); have q145 := (@Transfer.Prog.models_push q94.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × (ρ.2 → Type u_3)) × ((x : ρ.1.2) → ρ.2 x))
                   (fun ρ => ρ.1.1.2) P (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_2) × (ρ.2 → Type u_3)) (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr (opack (ieval qi1))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ =>
                   ρ.2 → Type u_3) (Arr P (fixed (Type u_3))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty P) (opack (ieval qi1))) (ieval qi3 q93)) q97 (fun i => ⟨⟨⟨PUnit.unit, q4
                   (q10.run (q17.run (q58.run (q81.run (q90.run (q94.run i))))))⟩, fun x => q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) x⟩, q82 (q90.run (q94.run i)) (q95 i)⟩) (fun i => q18 (q58.run (q81.run (q90.run
                   (q94.run i)))) (q95 i)) q144 q110 :); have q146 := (IsInternal.sec._proof_1 q21 q97 :); have q147 := (@Transfer.Prog.models_push q94.stage ({ ρ : (_ : (_ : PUnit.{1}) × Type u_3) × Type u_3 // ρ.1.2 = ρ.2 }) (fun ρ =>
                   ρ.1.1.2) q134 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type u_3) × Type u_3) (fun ρ => ρ.1.2 = ρ.2) (q134 = q98) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_3) (fun ρ => Type u_3) q7
                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_3) q7 Transfer.Prog.empty q134) q98) q146) (deval (ieval qi3 q93) q97) (fun i => ⟨⟨⟨PUnit.unit, q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run
                   (q90.run (q94.run i)))) (q95 i))⟩, q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i))⟩, q59 (q81.run (q90.run (q94.run i))) (q95 i)⟩) (fun i => q82 (q90.run
                   (q94.run i)) (q95 i) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i))) q137 (Transfer.Prog.rep_read _ _ _ _ _ q138 _ q145) :); have q148 := (@Transfer.Prog.models_push q94.stage ((_ : PUnit.{1}) × Type u_3)
                   (fun ρ => ρ.2) q98 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_3) q7 Transfer.Prog.empty q98) q99 (fun i => ⟨PUnit.unit, q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run
                   (q94.run i)))) (q95 i))⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q17.run (q58.run (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i))⟩, q11 (q17.run (q58.run
                   (q81.run (q90.run (q94.run i))))) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i))⟩, q59 (q81.run (q90.run (q94.run i))) (q95 i)⟩, q82 (q90.run (q94.run i)) (q95 i) (q18 (q58.run (q81.run (q90.run (q94.run i))))
                   (q95 i))⟩) (q82 (q90.run (q94.run i)) (q95 i) (q18 (q58.run (q81.run (q90.run (q94.run i)))) (q95 i)))) q113 (Transfer.Prog.rep_read _ _ _ _ _ q114 _ q147) :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _
                   (@ibox._proof_1 q98 q99) _ q148 :); have q150 := (@Transfer.tr_std q94.stage (Type (u_3 + 1)) GermKit.D :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type (u_3 + 1)) (GermKit.U.standard (Type (u_3 + 1))) _ Dyn _
                   (fun i => GermKit.D) q104 q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr.{u_1, u_3 + 1} I Dyn.{u_3}) _ q89 _ (fun i => q91 (q94.run i)) q151 (Rep.reidx q92 q94) :);
                   have q153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q93 _ q95 q152 q96 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Dyn q89 q93) _ q153 :); (Transfer.tr_eq _ _ (ibox q99)
                   (ieval q89 q93) _ _ q149 q154 :) :); (@Transfer.tr_all q90.stage I (fun i => q2 (q10.run (q17.run (q58.run (q81.run (q90.run i)))))) (fun i => ibox (IsInternal.sec q21 (ieval qi3 i) (ieval qi2 i)) = ieval q89 i)
                   (fun i i_1 => { type := q11 (q17.run (q58.run (q81.run (q90.run i)))) (q18 (q58.run (q81.run (q90.run i))) i_1), val := cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q17.run (q58.run (q81.run (q90.run i)))) (q18 (q58.run
                                     (q81.run (q90.run i))) i_1)⟩, q11 (q17.run (q58.run (q81.run (q90.run i)))) (q18 (q58.run (q81.run (q90.run i))) i_1)⟩, q59 (q81.run (q90.run i)) i_1⟩, q82 (q90.run i) i_1 (q18 (q58.run (q81.run
                                     (q90.run i))) i_1)⟩) (q82 (q90.run i) i_1 (q18 (q58.run (q81.run (q90.run i))) i_1)) } = q91 i i_1) (@Rep.reidx _ _ _ I _ q85 q90) q156 :) :); have q159 := (@Transfer.tr_ex q81.stage
                   (Arr.{u_1, u_3 + 1} I Dyn.{u_3}) (fun (i : ShelfModel.Sample) => q2 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q17) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage
                   (@Reidx.stage q1 q10) q17) q58) q81 i)))) → GermKit.D.{u_3}) (fun g => ∀ (i : NSA.Obj.El I), ibox (IsInternal.sec q21 (ieval qi3 i) (ieval qi2 i)) = ieval g i) (fun i g => ∀ (i_1 : q2 (q10.run (q17.run (q58.run
                   (q81.run i))))), { type := q11 (q17.run (q58.run (q81.run i))) (q18 (q58.run (q81.run i)) i_1), val := cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q17.run (q58.run (q81.run i))) (q18 (q58.run (q81.run i)) i_1)⟩, q11
                                        (q17.run (q58.run (q81.run i))) (q18 (q58.run (q81.run i)) i_1)⟩, q59 (q81.run i) i_1⟩, q82 i i_1 (q18 (q58.run (q81.run i)) i_1)⟩) (q82 i i_1 (q18 (q58.run (q81.run i)) i_1)) } = g i_1) q88 q158 :);
                   have q162 := (fun (q160 : ShelfModel.Sample) => @AutoInt.solve (q2 (q10.run (q17.run (q58.run (q81.run q160))))) GermKit.D (fun i =>
                   { type := q11 (q17.run (q58.run (q81.run q160))) (q18 (q58.run (q81.run q160)) i), val := cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q17.run (q58.run (q81.run q160))) (q18 (q58.run (q81.run q160)) i)⟩, q11 (q17.run
                       (q58.run (q81.run q160))) (q18 (q58.run (q81.run q160)) i)⟩, q59 (q81.run q160) i⟩, q82 q160 i (q18 (q58.run (q81.run q160)) i)⟩) (q82 q160 i (q18 (q58.run (q81.run q160)) i)) }) :); (Transfer.doneBase q81.stage _
                   (Transfer.finish _ _ q159 q162) :) :); (Transfer.discharge _ _ (Arr I (ISections (ieval qi1))) _ _ q80 q164 :) :); (Transfer.dischargeProof _ _ _ q22 _ q57 q166 :) :); (Transfer.discharge _ _ (Arr I P) _ _ q16 q167 :) :);
                   (Transfer.discharge _ _ q13 _ _ q9 q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q169 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q171 :)
                 exact AutoInt.of_spec (Transfer.doneClose _ _ q173))

set_option maxHeartbeats 4000000 in
theorem fill_section (base : ISections D) {g : I → P} (hg : IsInternal g)
    {x : ∀ i, D (g i)} (hx : Boxed x) :
    ∃ t : I ⟶ᵢ ISections D, ∀ i, h.sec (t i) (g i) = x i := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨g,rfl⟩ := hg; obtain ⟨x,_,rfl⟩ := hx.sections
  revert base
  (suffices q0 : ∀ {P : Type u_1} (w : P → Type u_2) {I : Type u_3} (g : I → P) (capture : ∀ (i : I), (fun (x : P) => w x) (g i) = w (g i)) (capture_1 : ∀ (i : I), (fun (i : I) => w (g i)) i = w (g i)) (x : (x : I) → (fun (i : I) => w
     (g i)) x) (base : (x : P) → (fun (x : P) => w x) x), ∃ (t : I → (x : P) → (fun (x : P) => w x) x), ∀ (i : I), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, (fun (x : P) => w x) (g i)⟩, w (g i)⟩, capture i⟩, t i (g i)⟩) (t i (g i)) = cast
     (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, (fun (i : I) => w (g i)) i⟩, w (g i)⟩, capture_1 i⟩, x i⟩) (x i) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q4 := GermKit.U.standard (Type u_1)
      let q6 := GermKit.U.standard (Type (u_2 + 1))
      let q7 := GermKit.U.standard (Type u_2)
      let q13 := Arr P q7
      let q23 := Arr I P
      have q25 := @Exists.intro (NSA.Obj.El q13) (fun g => ieval qi1 = ieval g) qi1 rfl
      have q26 := fun (q24 : NSA.Obj.El I) => id (IsInternal.sec._proof_1 q25 (ieval g q24))
      let q31 := opack (ieval qi1)
      have q65 := fun (q64 : NSA.Obj.El I) => id (IsInternal.sec._proof_1 qi2 q64)
      let q70 := opack fun i => ieval qi1 (ieval g i)
      let q133 := opack fun i => ieval qi1 (ieval g i)
      let q152 := opack (ieval qi1)
      let q157 := ISections (ieval qi1)
      have q294 := fun (q1 : ShelfModel.Stage) => have q292 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 P q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type (u_2 + 1)) q6 _ q7 _ (fun i => Type u_2) q5 (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :);
        have q291 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → Type u_2) (q12 : Rep q10.stage qi1 q11) => have q14 := (@Transfer.tr_std q10.stage (Type (u_3 + 1)) (Type u_3) :); have q290 := (fun
        (q15 : ShelfModel.Sample → Type u_3) (q16 : Rep q10.stage I q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ I _ q15 (@Transfer.Prog.models_empty q10.stage) q16 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run i)) q17 (Rep.reidx q3 q10) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q289 := (fun
        (q20 : Reidx q10.stage) (q21 : (i : ShelfModel.Sample) → q15 (q20.run i) → q2 (q10.run (q20.run i))) (q22 : Rep q20.stage g q21) =>
        have q60 : (∀ (q27 : NSA.Obj.El I) (q28 : Reidx q20.stage) (q29 : (i : ShelfModel.Sample) → q15 (q20.run (q28.run i))), Rep q28.stage (α := fun (i : ShelfModel.Sample) => q15 (q20.run (q28.run i))) q27 q29 → Transfer.Tr q28.stage
          (ieval q31 (ieval g q27) = ieval qi1 (ieval g q27)) fun (i : ShelfModel.Sample) => Eq.{u_2 + 2} (α := (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) × (ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type
          (u_2 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1))).fst (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) =>
          Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)) (Sigma.mk (β := fun
          (x : PUnit.{1}) => Type u_1) PUnit.unit (q2 (q10.run (q20.run (q28.run i))))) (Type u_2)) fun (x : Sigma.snd (β := fun (x : PUnit.{1}) => Type u_1) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)) (Sigma.mk
          (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_1) PUnit.unit (q2 (q10.run (q20.run (q28.run i))))) (Type u_2)))) => q11 (q20.run (q28.run i)) x) (q21 (q28.run i)
          (q29 i))).1.1.2) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)).snd (β := fun
          (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1))).fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1)) (Sigma.mk (β := fun
          (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type
          (u_2 + 1))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_1) PUnit.unit (q2 (q10.run (q20.run (q28.run i))))) (Type u_2)) fun (x : Sigma.snd (β := fun
          (x : PUnit.{1}) => Type u_1) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) =>
          Type u_1) PUnit.unit (q2 (q10.run (q20.run (q28.run i))))) (Type u_2)))) => q11 (q20.run (q28.run i)) x) (q21 (q28.run i) (q29 i)) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) × (ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type
          (u_2 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1))).fst (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) × (ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type
          (u_2 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1))).fst (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) =>
          Type (u_2 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)) (Sigma.mk (β := fun
          (x : PUnit.{1}) => Type u_1) PUnit.unit (q2 (q10.run (q20.run (q28.run i))))) (Type u_2)) fun (x : Sigma.snd (β := fun (x : PUnit.{1}) => Type u_1) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)) (Sigma.mk
          (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_2 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_1) PUnit.unit (q2 (q10.run (q20.run (q28.run i))))) (Type u_2)))) => q11 (q20.run (q28.run i)) x) (q21 (q28.run i)
          (q29 i))).2) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) => ρ.1.2 → ρ.2) (Sigma.mk
          (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_2 + 1)) (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (q2 (q10.run (q20.run (q28.run i))))) (Type u_2)) (q11 (q20.run (q28.run i)))) ((Sigma.mk (β := fun
          (ρ : (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1))) => ρ.fst (β := fun
          (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1)).fst (β := fun
          (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun
          (ρ : Unit) => Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1) (Sigma.mk (β := fun (ρ : Unit) => Type u_3) () (q15 (q20.run (q28.run i)))) (q2
          (q10.run (q20.run (q28.run i))))) (q21 (q28.run i))) (q29 i) : (ρ : (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3) → ρ.snd (β := fun
          (ρ : (_ : Unit) × Type u_3) => Type u_1))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3) → ρ.snd (β := fun
          (ρ : (_ : Unit) × Type u_3) => Type u_1)).fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) × (ρ.fst (β := fun
          (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) => ρ.fst (β := fun
          (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1)).fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) =>
          Type u_3)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) =>
          Type u_1)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1) (Sigma.mk (β := fun (ρ : Unit) => Type u_3) () (q15 (q20.run (q28.run i)))) (q2 (q10.run (q20.run (q28.run i))))) (q21 (q28.run i)))
          (q29 i)).2) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) × (ρ.1.2 → ρ.2)) × ρ.1.1.2).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) (Sigma.mk
          (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) => ρ.1.2 → ρ.2) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_1) => Type (u_2 + 1)) (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (q2 (q10.run (q20.run
          (q28.run i))))) (Type u_2)) (q11 (q20.run (q28.run i)))) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) =>
          Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) =>
          Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1)).fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3)) (Sigma.mk (β := fun
          (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1)) (Sigma.mk (β := fun
          (ρ : (_ : Unit) × Type u_3) => Type u_1) (Sigma.mk (β := fun (ρ : Unit) => Type u_3) () (q15 (q20.run (q28.run i)))) (q2 (q10.run (q20.run (q28.run i))))) (q21 (q28.run i)))
          (q29 i) : (ρ : (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1))) × ρ.fst
          (β := fun (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1)).fst (β := fun
          (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun
          (ρ : Unit) => Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun
          (ρ : Unit) => Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1)).fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3)) (Sigma.mk (β := fun
          (ρ : (_ : (_ : Unit) × Type u_3) × Type u_1) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1).snd (β := fun (ρ : Unit) => Type u_3) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_3) => Type u_1)) (Sigma.mk (β := fun
          (ρ : (_ : Unit) × Type u_3) => Type u_1) (Sigma.mk (β := fun (ρ : Unit) => Type u_3) () (q15 (q20.run (q28.run i)))) (q2 (q10.run (q20.run (q28.run i))))) (q21 (q28.run i))) (q29 i)).2)).2)) := (fun (q27 : NSA.Obj.El I)
        (q28 : Reidx q20.stage) (q29 : (i : ShelfModel.Sample) → q15 (q20.run (q28.run i))) (q30 : Rep q28.stage q27 q29) => let q32 := (ieval g q27 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2
        (q10.run (q20.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q20) q28) :); have q34 := (@Transfer.tr_std q28.stage (Type (u_2 + 1)) (Type u_2) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type (u_2 + 1)) q6 _ q7 _ (fun i => Type u_2) q33 q34 :); have q48 := (fun (q36 : NSA.Obj.El P) (q37 : Reidx q28.stage) (q38 : (i : ShelfModel.Sample) → q2 (q10.run (q20.run
        (q28.run (q37.run i))))) (q39 : Rep q37.stage q36 q38) => have q40 := (@Transfer.tr_std q37.stage (Type (u_2 + 1)) (Type u_2) :); have q41 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q20) q28) q37 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q28.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type
        (u_2 + 1)) q6 _ q7 _ (fun i => Type u_2) q42 q40 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q20) q28) q37 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q20.run (q28.run
        (q37.run i)))) q43 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P _ q36 _ q38 q45 q39 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1 q36) _ q46 :) :); have q49 := (opack_rep _ _
        (ieval qi1) _ _ (fun i x => q11 (q20.run (q28.run i)) x) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q20) q28) q34 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ q31 _ (fun i x => q11 (q20.run
        (q28.run i)) x) q35 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ I _ (fun i => q15 (q20.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx
        (Rep.reidx q16 q20) q28) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q28.run i)))) q51 (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q20) q28) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ g _ (fun i => q21 (q28.run i)) q52 (Rep.reidx q22 q28) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q27 _ q29 q53 q30 :);
        have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P g q27) _ q54 :); have q56 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) P
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) (fun ρ => ρ.1.2 → ρ.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_2 + 1)) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u_1) q4 Transfer.Prog.empty P) q7) q31) q32 (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q20.run (q28.run i)))⟩, Type u_2⟩, fun x => q11 (q20.run (q28.run i)) x⟩) (fun i => q21 (q28.run i) (q29 i)) q50 q55 :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 q31 q32) _ q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1 q32) _ (@Transfer.Prog.models_push _ _ _ P _ q32 _ _
        (@Transfer.Prog.models_push _ _ _ q13 _ qi1 _ _ q35 (Rep.reidx (Rep.reidx q12 q20) q28)) q55) :); (Transfer.tr_eq _ _ (ieval q31 q32) (ieval qi1 q32) _ _ q57 q58 :) :); have q61 := (@Transfer.tr_all q20.stage I (fun i => q15
        (q20.run i)) (fun i => ieval q31 (ieval g i) = ieval qi1 (ieval g i)) (fun i i_1 => q11 (q20.run i) (q21 i i_1) = q11 (q20.run i) (q21 i i_1)) (Rep.reidx q16 q20) q60 :); have q288 := (fun (q62 : Reidx q20.stage)
        (q63 : ∀ (i : ShelfModel.Sample) (i_1 : q15 (q20.run (q62.run i))), q11 (q20.run (q62.run i)) (q21 (q62.run i) i_1) = q11 (q20.run (q62.run i)) (q21 (q62.run i) i_1)) => have q107 := (fun (q66 : NSA.Obj.El I) (q67 : Reidx q62.stage)
        (q68 : (i : ShelfModel.Sample) → q15 (q20.run (q62.run (q67.run i)))) (q69 : Rep q67.stage q66 q68) => have q71 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q20) q62) q67 :); have q72 := (@Transfer.tr_std q67.stage (Type (u_2 + 1))
        (Type u_2) :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q20) q62) q67 :); have q89 := (fun (q73 : NSA.Obj.El I) (q74 : Reidx q67.stage) (q75 : (i : ShelfModel.Sample) → q15 (q20.run (q62.run (q67.run
        (q74.run i))))) (q76 : Rep q74.stage q73 q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q62.run (q67.run (q74.run i)))))) (@Transfer.Prog.models_empty q74.stage)
        (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ (Rep.reidx (Rep.reidx q3 q10) q20) q62) q67) q74) :); have q78 := (@Transfer.tr_std q74.stage (Type (u_2 + 1)) (Type u_2) :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type (u_2 + 1)) q6 _ q7 _ (fun i => Type u_2) q77 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q20.run (q62.run (q67.run
        (q74.run i))))) q79 (@Rep.reidx _ q13 _ qi1 _ (@Rep.reidx _ q13 _ qi1 _ (@Rep.reidx _ q13 _ qi1 _ (Rep.reidx q12 q20) q62) q67) q74) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard
        (Type u_3)) _ I _ (fun i => q15 (q20.run (q62.run (q67.run (q74.run i))))) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx q71 q74) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run
        (q20.run (q62.run (q67.run (q74.run i)))))) q81 (Rep.reidx q82 q74) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ g _ (fun i => q21 (q62.run (q67.run (q74.run i)))) q83 (@Rep.reidx _ q23 _ g _
        (@Rep.reidx _ q23 _ g _ (@Rep.reidx _ q23 _ g q21 q22 q62) q67) q74) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q73 _ q75 q84 q76 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I P g q73) _ q85 :); have q87 := (@Transfer.Prog.models_push q74.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) P (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) (fun ρ => ρ.1.2 → ρ.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_2 + 1)) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u_1) q4 Transfer.Prog.empty P) q7) qi1) (ieval g q73) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q20.run (q62.run (q67.run (q74.run i)))))⟩, Type u_2⟩, q11 (q20.run (q62.run (q67.run (q74.run i))))⟩) (fun i => q21 (q62.run (q67.run
        (q74.run i))) (q75 i)) q80 q86 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1 (ieval g q73)) _ q87 :) :); have q90 := (opack_rep _ _ (fun i => ieval qi1 (ieval g i)) _ _ (fun i i_1 => q11 (q20.run (q62.run
        (q67.run i))) (q21 (q62.run (q67.run i)) i_1)) q71 q72 q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ I _ (fun i => q15 (q20.run (q62.run (q67.run i))))
        (@Transfer.Prog.models_empty q67.stage) q71 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type (u_2 + 1)) q6 _ q7 _ (fun i => Type u_2) q91 q72 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
        (Arr I q7) _ q70 _ (fun i i_1 => q11 (q20.run (q62.run (q67.run i))) (q21 (q62.run (q67.run i)) i_1)) q92 q90 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q66 _ q68 q93 q69 :);
        have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 q70 q66) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q62.run (q67.run i))))) q91 q82 :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ g _ (fun i => q21 (q62.run (q67.run i))) q96 (Rep.reidx (@Rep.reidx _ q23 _ g q21 q22 q62) q67) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q66 _ q68 q97 q69 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P g q66) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q62.run
        (q67.run i))))) (@Transfer.Prog.models_empty q67.stage) q82 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type (u_2 + 1)) q6 _ q7 _ (fun i => Type u_2) q100 q72 :); have q102 := (Rep.reidx (Rep.reidx
        (Rep.reidx q12 q20) q62) q67 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q20.run (q62.run (q67.run i)))) q101 q102 :); have q104 := (@Transfer.Prog.models_push q67.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) P (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) (fun ρ => ρ.1.2 → ρ.2) q13 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_2 + 1)) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty P) q7) qi1) (ieval g q66) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q20.run (q62.run
        (q67.run i))))⟩, Type u_2⟩, q11 (q20.run (q62.run (q67.run i)))⟩) (fun i => q21 (q62.run (q67.run i)) (q68 i)) q103 q99 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1 (ieval g q66)) _ q104 :);
        (Transfer.tr_eq _ _ (ieval q70 q66) (ieval qi1 (ieval g q66)) _ _ q95 q105 :) :); have q108 := (@Transfer.tr_all q62.stage I (fun i => q15 (q20.run (q62.run i))) (fun i => ieval q70 i = ieval qi1 (ieval g i)) (fun i i_1 => q11
        (q20.run (q62.run i)) (q21 (q62.run i) i_1) = q11 (q20.run (q62.run i)) (q21 (q62.run i) i_1)) (Rep.reidx (Rep.reidx q16 q20) q62) q107 :); have q287 := (fun (q109 : Reidx q62.stage) (q110 : ∀ (i : ShelfModel.Sample) (i_1 : q15
        (q20.run (q62.run (q109.run i)))), q11 (q20.run (q62.run (q109.run i))) (q21 (q62.run (q109.run i)) i_1) = q11 (q20.run (q62.run (q109.run i))) (q21 (q62.run (q109.run i)) i_1)) => have q111 := (Rep.reidx (Rep.reidx
        (Rep.reidx q16 q20) q62) q109 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ I _ (fun i => q15 (q20.run (q62.run (q109.run i)))) (@Transfer.Prog.models_empty q109.stage) q111 :);
        have q113 := (@Transfer.tr_std q109.stage (Type (u_2 + 1)) (Type u_2) :); have q123 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q20) q62) q109 :); have q131 := (fun (q114 : NSA.Obj.El I) (q115 : Reidx q109.stage)
        (q116 : (i : ShelfModel.Sample) → q15 (q20.run (q62.run (q109.run (q115.run i))))) (q117 : Rep q115.stage q114 q116) => have q118 := (@Transfer.tr_std q115.stage (Type (u_2 + 1)) (Type u_2) :);
        have q119 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q62.run (q109.run (q115.run i)))))) (@Transfer.Prog.models_empty q115.stage) (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q20) q62) q109) q115) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type (u_2 + 1)) q6 _ q7 _ (fun i => Type u_2) q119 q118 :); have q121 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q20.run (q62.run (q109.run (q115.run i))))) q120 (@Rep.reidx _ q13 _ qi1 _ (@Rep.reidx _ q13 _ qi1 _ (Rep.reidx (Rep.reidx q12 q20) q62) q109) q115) :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ I _ (fun i => q15 (q20.run (q62.run (q109.run (q115.run i))))) (@Transfer.Prog.models_empty q115.stage) (Rep.reidx q111 q115) :);
        have q124 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q62.run (q109.run (q115.run i)))))) q122 (Rep.reidx q123 q115) :); have q125 := (Rep.reidx (@Rep.reidx _ q23 _ g _
        (@Rep.reidx _ q23 _ g q21 q22 q62) q109) q115 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ g _ (fun i => q21 (q62.run (q109.run (q115.run i)))) q124 q125 :); have q127 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) I _ q114 _ q116 q126 q117 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P g q114) _ q127 :); have q129 := (@Transfer.Prog.models_push q115.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) P (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) (fun ρ => ρ.1.2 → ρ.2) q13 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_2 + 1)) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty P) q7) qi1) (ieval g q114) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q20.run (q62.run (q109.run
        (q115.run i)))))⟩, Type u_2⟩, q11 (q20.run (q62.run (q109.run (q115.run i))))⟩) (fun i => q21 (q62.run (q109.run (q115.run i))) (q116 i)) q121 q128 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1
        (ieval g q114)) _ q129 :) :); have q132 := (opack_rep _ _ (fun i => ieval qi1 (ieval g i)) _ _ (fun i i_1 => q11 (q20.run (q62.run (q109.run i))) (q21 (q62.run (q109.run i)) i_1)) q111 q113 q131 :);
        have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u_2) (Arr I (fixed (Type u_2))) _ q133 _ (fun i i_1 => q11 (q20.run (q62.run (q109.run i))) (q21 (q62.run (q109.run i)) i_1)) q112 q132 :);
        have q135 := (Transfer.Prog.rep_readType _ (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q134 :); have q285 := (fun (q136 : Reidx q109.stage) (q137 : (i : ShelfModel.Sample) → (x : q15 (q20.run (q62.run (q109.run (q136.run i))))) → q11
        (q20.run (q62.run (q109.run (q136.run i)))) (q21 (q62.run (q109.run (q136.run i))) x)) (q138 : Rep q136.stage x q137) => have q139 := (@Transfer.tr_std q136.stage (Type (u_2 + 1)) (Type u_2) :); have q150 := (fun
        (q140 : NSA.Obj.El P) (q141 : Reidx q136.stage) (q142 : (i : ShelfModel.Sample) → q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q141.run i))))))) (q143 : Rep q141.stage q140 q142) => have q144 := (@Transfer.tr_std q141.stage
        (Type (u_2 + 1)) (Type u_2) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q141.run i))))))) (@Transfer.Prog.models_empty q141.stage)
        (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ q123 q136) q141) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type (u_2 + 1)) q6 _ q7 _ (fun i => Type u_2) q145 q144 :); have q147 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q20.run (q62.run (q109.run (q136.run (q141.run i)))))) q146 (@Rep.reidx _ q13 _ qi1 _ (@Rep.reidx _ q13 _ qi1 _ (@Rep.reidx _ q13 _ qi1 _ (Rep.reidx
        (Rep.reidx q12 q20) q62) q109) q136) q141) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P _ q140 _ q142 q147 q143 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1 q140) _ q148 :) :);
        have q151 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q11 (q20.run (q62.run (q109.run (q136.run i)))) x) (@Rep.reidx _ q4 _ P _ q123 q136) q139 q150 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _
        (fun i => q2 (q10.run (q20.run (q62.run (q109.run (q136.run i)))))) (@Transfer.Prog.models_empty q136.stage) (@Rep.reidx _ q4 _ P _ q123 q136) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u_2) (Arr P (fixed
        (Type u_2))) _ q152 _ (fun i x => q11 (q20.run (q62.run (q109.run (q136.run i)))) x) q153 q151 :); have q155 := (Transfer.Prog.rep_readType _ (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q154 :); have q279 := (fun (q156 : NSA.Obj.El q157)
        (q158 : Reidx q136.stage) (q159 : (i : ShelfModel.Sample) → (x : q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run i))))))) → q11 (q20.run (q62.run (q109.run (q136.run (q158.run i))))) x)
        (q160 : Rep q158.stage q156 q159) => have q161 := (@Transfer.tr_std q158.stage (Type (u_2 + 1)) (Type u_2) :); have q173 := (fun (q162 : NSA.Obj.El P) (q163 : Reidx q158.stage) (q164 : (i : ShelfModel.Sample) → q2 (q10.run (q20.run
        (q62.run (q109.run (q136.run (q158.run (q163.run i)))))))) (q165 : Rep q163.stage q162 q164) => have q166 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q62.run (q109.run (q136.run
        (q158.run (q163.run i)))))))) (@Transfer.Prog.models_empty q163.stage) (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ q123 q136) q158) q163) :); have q167 := (@Transfer.tr_std q163.stage (Type (u_2 + 1))
        (Type u_2) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Type (u_2 + 1)) q6 _ q7 _ (fun i => Type u_2) q166 q167 :); have q169 := (Rep.reidx (@Rep.reidx _ q13 _ qi1 _ (@Rep.reidx _ q13 _ qi1 _ (@Rep.reidx _ q13 _ qi1 _
        (Rep.reidx (Rep.reidx q12 q20) q62) q109) q136) q158) q163 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q20.run (q62.run (q109.run (q136.run (q158.run
        (q163.run i))))))) q168 q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P _ q162 _ q164 q170 q165 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1 q162) _ q171 :) :); have q174 := (opack_rep _ _
        (ieval qi1) _ _ (fun i x => q11 (q20.run (q62.run (q109.run (q136.run (q158.run i))))) x) (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ q123 q136) q158) q161 q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run i))))))) (@Transfer.Prog.models_empty q158.stage) (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ q123 q136) q158) :);
        have q176 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u_2) (Arr P (fixed (Type u_2))) _ q152 _ (fun i x => q11 (q20.run (q62.run (q109.run (q136.run (q158.run i))))) x) q175 q174 :);
        have q177 := (Transfer.Prog.rep_readType _ (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q176 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ I _ (fun i => q15 (q20.run (q62.run (q109.run
        (q136.run (q158.run i)))))) (@Transfer.Prog.models_empty q158.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q111 q136) q158) :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_2 u_1)) (GermKit.U.standard (Type
        (max u_2 u_1))) _ q157 _ (fun i => (x : q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run i))))))) → q11 (q20.run (q62.run (q109.run (q136.run (q158.run i))))) x) q178 q177 :); have q180 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q179 :); have q215 := (Rep.reidx (@Rep.reidx _ q23 _ g _ (@Rep.reidx _ q23 _ g _ (@Rep.reidx _ q23 _ g q21 q22 q62) q109) q136) q158 :); have q277 := (fun (q181 : NSA.Obj.El (Arr I q157))
        (q182 : Reidx q158.stage) (q183 : (i : ShelfModel.Sample) → q15 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run i)))))) → (x : q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run i)))))))) → q11 (q20.run
        (q62.run (q109.run (q136.run (q158.run (q182.run i)))))) x) (q184 : Rep q182.stage q181 q183) => have q202 := (Rep.reidx (@Rep.reidx _ q13 _ qi1 _ (@Rep.reidx _ q13 _ qi1 _ (@Rep.reidx _ q13 _ qi1 _ (Rep.reidx
        (Rep.reidx q12 q20) q62) q109) q136) q158) q182 :); have q275 : (∀ (q185 : NSA.Obj.El I) (q186 : Reidx q182.stage) (q187 : (i : ShelfModel.Sample) → q15 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))))), Rep q186.stage (α := fun (i : ShelfModel.Sample) => q15 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))))) q185 q187 → Transfer.Tr q186.stage (IsInternal.sec q25 (ieval q181 q185) (ieval g q185) = IsInternal.sec qi2 x q185) fun (i : ShelfModel.Sample) =>
                                                              Eq.{u_2 + 1} (α := (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2 // ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun
                                                                                                              (x : PUnit.{1}) => Type u_2) = ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) }) => ρ.val (p := fun
                                                              (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2)).fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2)) ⟨Sigma.mk (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i)))) (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i))), q63 (q109.run (q136.run (q158.run (q182.run (q186.run i))))) (q187 i)⟩
                                                              (q183 (q186.run i) (q187 i) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i)))).1.1.2) (cast (α := (Sigma.mk (β := fun
                                                              (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2 // ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd
                                                                       (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) }) => ρ.val (p := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2) => ρ.fst (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2)).fst (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2)) ⟨Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) (Sigma.mk (β := fun
                                                              (x : PUnit.{1}) => Type u_2) PUnit.unit (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))) (q187 i)))) (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))) (q187 i))), q63 (q109.run (q136.run (q158.run (q182.run (q186.run i))))) (q187 i)⟩ (q183 (q186.run i) (q187 i) (q21 (q62.run (q109.run (q136.run (q158.run
                                                              (q182.run (q186.run i)))))) (q187 i)))).1.1.1.2) (itransport._proof_1.{u_2} (Sigma.mk (β := fun
                                                              (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2 // ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd
                                                                       (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) }) => ρ.val (p := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2) => ρ.fst (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2)).fst (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2)) ⟨Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) (Sigma.mk (β := fun
                                                              (x : PUnit.{1}) => Type u_2) PUnit.unit (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))) (q187 i)))) (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))) (q187 i))), q63 (q109.run (q136.run (q158.run (q182.run (q186.run i))))) (q187 i)⟩ (q183 (q186.run i) (q187 i) (q21 (q62.run (q109.run (q136.run (q158.run
                                                              (q182.run (q186.run i)))))) (q187 i))))) (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2 // ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) =>
                                                                                                                                    Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) =>
                                                              Type u_2) }) => ρ.val (p := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun
                                                              (x : PUnit.{1}) => Type u_2) = ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2)).fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun
                                                              (x : PUnit.{1}) => Type u_2)) ⟨Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit (q11 (q20.run (q62.run
                                                              (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i)))) (q11 (q20.run (q62.run (q109.run
                                                              (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i))), q63 (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i))))) (q187 i)⟩ (q183 (q186.run i) (q187 i) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i)))).2 : (Sigma.mk (β := fun
                                                              (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2 // ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd
                                                                       (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) }) => ρ.val (p := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2) => ρ.fst (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2)).fst (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2)) ⟨Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) (Sigma.mk (β := fun
                                                              (x : PUnit.{1}) => Type u_2) PUnit.unit (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))) (q187 i)))) (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))) (q187 i))), q63 (q109.run (q136.run (q158.run (q182.run (q186.run i))))) (q187 i)⟩ (q183 (q186.run i) (q187 i) (q21 (q62.run (q109.run (q136.run (q158.run
                                                              (q182.run (q186.run i)))))) (q187 i)))).1.1.2) (cast (α := (Sigma.mk (β := fun
                                                              (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2 // ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd
                                                                       (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) }) => ρ.val (p := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2) => ρ.fst (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2)).fst (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2)) ⟨Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) (Sigma.mk (β := fun
                                                              (x : PUnit.{1}) => Type u_2) PUnit.unit (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))) (q187 i)))) (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))) (q187 i))), q110 (q136.run (q158.run (q182.run (q186.run i)))) (q187 i)⟩ (q137 (q158.run (q182.run (q186.run i))) (q187 i))).1.1.1.2)
                                                              (itransport._proof_1.{u_2} (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2 // ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd
                                                                                                                      (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) }) => ρ.val
                                                              (p := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd
                                                              (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2)).fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2)) ⟨Sigma.mk
                                                              (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i)))) (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i))), q110 (q136.run (q158.run (q182.run (q186.run i)))) (q187 i)⟩ (q137
                                                              (q158.run (q182.run (q186.run i))) (q187 i)))) (Sigma.mk (β := fun
                                                              (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2 // ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd
                                                                       (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) }) => ρ.val (p := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2) => ρ.fst (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2)).fst (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2)) ⟨Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) (Sigma.mk (β := fun
                                                              (x : PUnit.{1}) => Type u_2) PUnit.unit (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))) (q187 i)))) (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))) (q187 i))), q110 (q136.run (q158.run (q182.run (q186.run i)))) (q187 i)⟩ (q137 (q158.run (q182.run (q186.run i))) (q187 i))).2 : (Sigma.mk (β := fun
                                                              (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2 // ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd
                                                                       (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) }) => ρ.val (p := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2) => ρ.fst (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2) = ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2)).fst (β := fun
                                                              (x : (_ : PUnit.{1}) × Type u_2) => Type u_2).snd (β := fun (x : PUnit.{1}) => Type u_2)) ⟨Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_2) => Type u_2) (Sigma.mk (β := fun
                                                              (x : PUnit.{1}) => Type u_2) PUnit.unit (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))) (q187 i)))) (q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run
                                                              (q186.run i)))))) (q187 i))), q110 (q136.run (q158.run (q182.run (q186.run i)))) (q187 i)⟩ (q137 (q158.run (q182.run (q186.run i))) (q187 i))).1.1.2)) := (fun
        (q185 : NSA.Obj.El I) (q186 : Reidx q182.stage) (q187 : (i : ShelfModel.Sample) → q15 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))))) (q188 : Rep q186.stage q185 q187) => let q189 := (ieval g q185 :);
        have q190 := (itransport._proof_2 _ _ (IsInternal.sec._proof_1 q25 q189) (deval (ieval q181 q185) q189) :); have q193 := (fun (q191 : ShelfModel.Sample) => q63 (q109.run (q136.run (q158.run (q182.run (q186.run q191)))))
        (q187 q191) :); have q194 := (Rep.reidx (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ q123 q136) q158) q182) q186 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2
        (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))))) (@Transfer.Prog.models_empty q186.stage) q194 :); have q196 := (@Transfer.tr_std q186.stage (Type (u_2 + 1)) (Type u_2) :);
        have q197 := (Transfer.Prog.models_push _ (fun ρ => Type (u_2 + 1)) q6 _ q7 _ (fun i => Type u_2) q195 q196 :); have q209 := (fun (q198 : NSA.Obj.El P) (q199 : Reidx q186.stage) (q200 : (i : ShelfModel.Sample) → q2 (q10.run (q20.run
        (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run (q199.run i)))))))))) (q201 : Rep q199.stage q198 q200) => have q203 := (@Transfer.tr_std q199.stage (Type (u_2 + 1)) (Type u_2) :);
        have q204 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run (q199.run i)))))))))) (@Transfer.Prog.models_empty q199.stage)
        (@Rep.reidx _ q4 _ P _ q194 q199) :); have q205 := (Transfer.Prog.models_push _ (fun ρ => Type (u_2 + 1)) q6 _ q7 _ (fun i => Type u_2) q204 q203 :); have q206 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _
        (fun i => q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run (q199.run i))))))))) q205 (Rep.reidx (Rep.reidx q202 q186) q199) :); have q207 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) P _ q198 _ q200 q206 q201 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1 q198) _ q207 :) :); have q210 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q11 (q20.run (q62.run (q109.run (q136.run (q158.run
        (q182.run (q186.run i))))))) x) q194 q196 q209 :); have q211 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ q31 _ (fun i x => q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run
        (q186.run i))))))) x) q197 q210 :); have q212 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q111 q136) q158) q182) q186 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => Type u_3)
        (GermKit.U.standard (Type u_3)) _ I _ (fun i => q15 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))))) (@Transfer.Prog.models_empty q186.stage) q212 :); have q214 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))))) q213 q194 :); have q216 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ g _ (fun i => q21 (q62.run
        (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) q214 (Rep.reidx (Rep.reidx q215 q182) q186) :); have q217 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q185 _ q187 q216 q188 :);
        have q218 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P g q185) _ q217 :); have q219 := (@Transfer.Prog.models_push q186.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ =>
        ρ.1.1.2) P (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) (fun ρ => ρ.1.2 → ρ.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_2 + 1)) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u_1) q4 Transfer.Prog.empty P) q7) q31) q189 (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))))⟩, Type u_2⟩, fun x => q11 (q20.run (q62.run (q109.run (q136.run
        (q158.run (q182.run (q186.run i))))))) x⟩) (fun i => q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i)) q211 q218 :); have q220 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 P q7 q31 q189) _ q219 :); let q221 := (ieval q31 q189 :); have q222 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q7 _ q221 _ (fun i => q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run
        (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i))) (@Transfer.Prog.models_empty q186.stage) q220 :); have q223 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1 q189) _
        (@Transfer.Prog.models_push _ _ _ P _ q189 _ _ (@Transfer.Prog.models_push _ _ _ q13 _ qi1 _ _ q197 (Rep.reidx q202 q186)) q218) :); let q224 := (ieval qi1 q189 :); have q225 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_2) q7 _ q224 _ (fun i => q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i))) q222 q223 :);
        have q226 := (@Transfer.Prog.models_assumeProof q186.stage ((_ : (_ : PUnit.{1}) × Type u_2) × Type u_2) (fun ρ => ρ.1.2 = ρ.2) (q221 = q224) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => Type u_2) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) q7 Transfer.Prog.empty q221) q224) (IsInternal.sec._proof_1 q25 q189) (fun i => ⟨⟨PUnit.unit, q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21
        (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i))⟩, q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))
        (q187 i))⟩) q193 q225 :); have q227 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ q157 _ (fun i => (x : q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run
        (q182.run (q186.run i))))))))) → q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) x) q213 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ q152 _ _ q195
        (@opack_rep _ P _ _ _ _ _ q194 q196 q209))) :); have q228 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q157) _ q181 _ (fun i => q183 (q186.run i)) q227 (@Rep.reidx _ _ _ q181 q183 q184 q186) :);
        have q229 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q185 _ q187 q228 q188 :); have q230 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q157 q181 q185) _ q229 :); have q231 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Type u_2) (Arr P (fixed (Type u_2))) _ q152 _ (fun i x => q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) x) q195 (@opack_rep _ P _ _ _ _ _ q194 q196 q209) :);
        have q232 := (@Transfer.Prog.models_push q186.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Type u_2)) (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr q152) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Type u_2) (Arr P
        (fixed (Type u_2))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty P) q152) (ieval q181 q185) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run
        (q186.run i))))))))⟩, fun x => q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) x⟩) (fun i => q183 (q186.run i) (q187 i)) q231 q230 :); have q233 := (@Transfer.Prog.models_push q186.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Type u_2)) × ((x : ρ.1.2) → ρ.2 x)) (fun ρ => ρ.1.1.2) P (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Type u_2)) (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr q152)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Type u_2) (Arr P (fixed (Type u_2))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty P) q152) (ieval q181 q185)) q189 (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))))⟩, fun x => q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) x⟩, q183 (q186.run i) (q187 i)⟩)
        (fun i => q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i)) q232 q218 :); have q234 := (Transfer.Prog.rep_read _ _ _ _ _ (@deval._proof_1 P q152 (ieval q181 q185) q189) _ q233 :);
        have q235 := (IsInternal.sec._proof_1 q25 q189 :); have q236 := (@Transfer.Prog.models_push q186.stage ({ ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2 // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q221 (Transfer.Prog.assumeProof
        ((_ : (_ : PUnit.{1}) × Type u_2) × Type u_2) (fun ρ => ρ.1.2 = ρ.2) (q221 = q224) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => Type u_2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u_2) q7 Transfer.Prog.empty q221) q224) q235) (deval (ieval q181 q185) q189) (fun i => ⟨⟨⟨PUnit.unit, q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run
        (q182.run (q186.run i)))))) (q187 i))⟩, q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i))⟩, q63 (q109.run (q136.run
        (q158.run (q182.run (q186.run i))))) (q187 i)⟩) (fun i => q183 (q186.run i) (q187 i) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i))) q226 q234 :); have q237 := (itransport._proof_2 _ _
        (IsInternal.sec._proof_1 qi2 q185) (deval x q185) :); have q240 := (fun (q238 : ShelfModel.Sample) => q110 (q136.run (q158.run (q182.run (q186.run q238)))) (q187 q238) :); have q257 := (fun (q241 : NSA.Obj.El I)
        (q242 : Reidx q186.stage) (q243 : (i : ShelfModel.Sample) → q15 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run (q242.run i))))))))) (q244 : Rep q242.stage q241 q243) => have q245 := (@Transfer.tr_std q242.stage
        (Type (u_2 + 1)) (Type u_2) :); have q246 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run (q242.run i))))))))))
        (@Transfer.Prog.models_empty q242.stage) (@Rep.reidx _ q4 _ P _ q194 q242) :); have q247 := (Transfer.Prog.models_push _ (fun ρ => Type (u_2 + 1)) q6 _ q7 _ (fun i => Type u_2) q246 q245 :); have q248 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run (q242.run i))))))))) q247 (Rep.reidx (Rep.reidx q202 q186) q242) :); have q249 := (Transfer.Prog.models_push _
        (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ I _ (fun i => q15 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run (q242.run i))))))))) (@Transfer.Prog.models_empty q242.stage)
        (@Rep.reidx _ _ _ I _ q212 q242) :); have q250 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ P _ (fun i => q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run (q242.run i)))))))))) q249
        (Rep.reidx q194 q242) :); have q251 := (Rep.reidx (Rep.reidx (Rep.reidx q215 q182) q186) q242 :); have q252 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ g _ (fun i => q21 (q62.run (q109.run (q136.run (q158.run
        (q182.run (q186.run (q242.run i)))))))) q250 q251 :); have q253 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q241 _ q243 q252 q244 :); have q254 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P g q241) _ q253 :);
        have q255 := (@Transfer.Prog.models_push q242.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) P (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_2 + 1)) (fun ρ =>
        ρ.1.2 → ρ.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_2 + 1)) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty P) q7) qi1) (ieval g q241) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run
        (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run (q242.run i)))))))))⟩, Type u_2⟩, q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run (q242.run i))))))))⟩) (fun i => q21 (q62.run (q109.run
        (q136.run (q158.run (q182.run (q186.run (q242.run i))))))) (q243 i)) q248 q254 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q7 qi1 (ieval g q241)) _ q255 :) :); have q258 := (opack_rep _ _ (fun i => ieval qi1
        (ieval g i)) _ _ (fun i i_1 => q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) i_1)) q212 q196 q257 :);
        have q259 := (Transfer.Prog.models_push _ (fun ρ => Type (u_2 + 1)) q6 _ q7 _ (fun i => Type u_2) q213 q196 :); have q260 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q7) _ q70 _ (fun i i_1 => q11 (q20.run (q62.run
        (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) i_1)) q259 q258 :); have q261 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q185 _ q187 q260 q188 :); have q262 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 q70 q185) _ q261 :); let q263 := (ieval q70 q185 :); have q264 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_2) q7 _ q263 _ (fun i => q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i)))
        (@Transfer.Prog.models_empty q186.stage) q262 :); have q265 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q7 _ q224 _ (fun i => q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run
        (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i))) q264 q223 :); have q266 := (@Transfer.Prog.models_assumeProof q186.stage ((_ : (_ : PUnit.{1}) × Type u_2) × Type u_2) (fun ρ => ρ.1.2 = ρ.2) (q263 = q224)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => Type u_2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) q7 Transfer.Prog.empty q263) q224) (IsInternal.sec._proof_1 qi2 q185) (fun i => ⟨⟨PUnit.unit, q11 (q20.run
        (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i))⟩, q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))))
        (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i))⟩) q240 q265 :); have q267 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u_2) (Arr I (fixed (Type u_2))) _ q133 _ (fun i i_1 => q11 (q20.run
        (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) i_1)) q213 (@opack_rep _ I _ _ _ _ _ q212 q196 q257) :); have q268 := (Rep.reidx
        (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q137 q138 q158) q182) q186 :); have q269 := (Transfer.Prog.models_push _ (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr q133) _ x _ (fun i => q137 (q158.run (q182.run (q186.run i)))) q267 q268 :);
        have q270 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q185 _ q187 q269 q188 :); have q271 := (Transfer.Prog.rep_read _ _ _ _ _ (@deval._proof_1 I q133 x q185) _ q270 :); have q272 := (IsInternal.sec._proof_1 qi2 q185 :);
        have q273 := (@Transfer.Prog.models_push q186.stage ({ ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_2 // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q263 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type u_2) × Type u_2) (fun ρ =>
        ρ.1.2 = ρ.2) (q263 = q224) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => Type u_2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) q7 Transfer.Prog.empty q263) q224) q272) (deval x q185) (fun i =>
        ⟨⟨⟨PUnit.unit, q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i))⟩, q11 (q20.run (q62.run (q109.run (q136.run (q158.run
        (q182.run (q186.run i))))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run (q186.run i)))))) (q187 i))⟩, q110 (q136.run (q158.run (q182.run (q186.run i)))) (q187 i)⟩) (fun i => q137 (q158.run (q182.run (q186.run i)))
        (q187 i)) q266 q271 :); (Transfer.tr_eq _ _ (IsInternal.sec q25 (ieval q181 q185) q189) (IsInternal.sec qi2 x q185) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q190 _ q236) (Transfer.Prog.rep_read _ _ _ _ _ q237 _ q273) :) :);
        (@Transfer.tr_all q182.stage I (fun i => q15 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run i))))))) (fun i => IsInternal.sec q25 (ieval q181 i) (ieval g i) = IsInternal.sec qi2 x i) (fun i i_1 => cast
        (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run i)))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run i))))) i_1)⟩, q11 (q20.run (q62.run (q109.run (q136.run (q158.run
        (q182.run i)))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run i))))) i_1)⟩, q63 (q109.run (q136.run (q158.run (q182.run i)))) i_1⟩, q183 i i_1 (q21 (q62.run (q109.run (q136.run (q158.run (q182.run i))))) i_1)⟩) (q183 i i_1
        (q21 (q62.run (q109.run (q136.run (q158.run (q182.run i))))) i_1)) = cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run i)))))) (q21 (q62.run (q109.run (q136.run (q158.run
        (q182.run i))))) i_1)⟩, q11 (q20.run (q62.run (q109.run (q136.run (q158.run (q182.run i)))))) (q21 (q62.run (q109.run (q136.run (q158.run (q182.run i))))) i_1)⟩, q110 (q136.run (q158.run (q182.run i))) i_1⟩, q137 (q158.run
        (q182.run i)) i_1⟩) (q137 (q158.run (q182.run i)) i_1)) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q111 q136) q158) q182) q275 :) :); (@Transfer.tr_ex q158.stage (Arr I q157) (fun i => q15 (q20.run (q62.run
        (q109.run (q136.run (q158.run i))))) → (x : q2 (q10.run (q20.run (q62.run (q109.run (q136.run (q158.run i))))))) → q11 (q20.run (q62.run (q109.run (q136.run (q158.run i))))) x) (fun t => ∀ (i : NSA.Obj.El I), IsInternal.sec q25
        (ieval t i) (ieval g i) = IsInternal.sec qi2 x i) (fun i t => ∀ (i_1 : q15 (q20.run (q62.run (q109.run (q136.run (q158.run i)))))), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q20.run (q62.run (q109.run (q136.run (q158.run i)))))
        (q21 (q62.run (q109.run (q136.run (q158.run i)))) i_1)⟩, q11 (q20.run (q62.run (q109.run (q136.run (q158.run i))))) (q21 (q62.run (q109.run (q136.run (q158.run i)))) i_1)⟩, q63 (q109.run (q136.run (q158.run i))) i_1⟩, t i_1 (q21
        (q62.run (q109.run (q136.run (q158.run i)))) i_1)⟩) (t i_1 (q21 (q62.run (q109.run (q136.run (q158.run i)))) i_1)) = cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q20.run (q62.run (q109.run (q136.run (q158.run i))))) (q21 (q62.run
        (q109.run (q136.run (q158.run i)))) i_1)⟩, q11 (q20.run (q62.run (q109.run (q136.run (q158.run i))))) (q21 (q62.run (q109.run (q136.run (q158.run i)))) i_1)⟩, q110 (q136.run (q158.run i)) i_1⟩, q137 (q158.run i) i_1⟩) (q137
        (q158.run i) i_1)) q180 q277 :) :); have q280 := (@Transfer.tr_all q136.stage q157 (fun i => (x : q2 (q10.run (q20.run (q62.run (q109.run (q136.run i)))))) → q11 (q20.run (q62.run (q109.run (q136.run i)))) x) (fun base =>
        ∃ t, ∀ (i : NSA.Obj.El I), IsInternal.sec q25 (ieval t i) (ieval g i) = IsInternal.sec qi2 x i) (fun (i : ShelfModel.Sample) (base : (x : q2 (q10.run (q20.run (q62.run (q109.run (q136.run i)))))) → q11 (q20.run (q62.run (q109.run
        (q136.run i)))) x) => ∃ (t : q15 (q20.run (q62.run (q109.run (q136.run i)))) → (x : q2 (q10.run (q20.run (q62.run (q109.run (q136.run i)))))) → q11 (q20.run (q62.run (q109.run (q136.run i)))) x), ∀ (i_1 : q15 (q20.run (q62.run
        (q109.run (q136.run i))))), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q20.run (q62.run (q109.run (q136.run i)))) (q21 (q62.run (q109.run (q136.run i))) i_1)⟩, q11 (q20.run (q62.run (q109.run (q136.run i)))) (q21 (q62.run
        (q109.run (q136.run i))) i_1)⟩, q63 (q109.run (q136.run i)) i_1⟩, t i_1 (q21 (q62.run (q109.run (q136.run i))) i_1)⟩) (t i_1 (q21 (q62.run (q109.run (q136.run i))) i_1)) = cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q20.run
        (q62.run (q109.run (q136.run i)))) (q21 (q62.run (q109.run (q136.run i))) i_1)⟩, q11 (q20.run (q62.run (q109.run (q136.run i)))) (q21 (q62.run (q109.run (q136.run i))) i_1)⟩, q110 (q136.run i) i_1⟩, q137 i i_1⟩)
        (q137 i i_1)) q155 q279 :); have q283 := (fun (q281 : ShelfModel.Sample) => q0 _ _ (q63 (q109.run (q136.run q281))) (q110 (q136.run q281)) (q137 q281) :); (Transfer.doneBase q136.stage _ (Transfer.finish _ _ q280 q283) :) :);
        (Transfer.discharge _ _ (ISections fun i => ieval qi1 (ieval g i)) _ _ q135 q285 :) :); (Transfer.dischargeProof _ _ _ q65 _ q108 q287 :) :); (Transfer.dischargeProof _ _ _ q26 _ q61 q288 :) :);
        (Transfer.discharge _ _ q23 _ _ q19 q289 :) :); (Transfer.dischargeFixed _ _ _ _ _ q14 q290 :) :); (Transfer.discharge _ _ q13 _ _ q9 q291 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q292 :)
      exact Transfer.doneClose _ _ q294); rename_i qc1 qc0; clear P I qc1 g x qc0 hx; intro P _ I g capture capture x)
  classical
  intro base
  exact ⟨fun i => Function.update base (g i) (x i),fun i => Function.update_self ..⟩

end

theorem Cold.drawer (q : Cold C) {P : Probe} {d : P → ℝˢ} {A : P → K.Wire}
    (hd : Legal d) (hA : Legal A) (ok : ∀ p, 0 ≤ d p ∧ d p ≼ q.A) :
    Nonempty (Drawer q.toCompiler d A) := by
  obtain ⟨c⟩ := q.catalog hd.internal hA ok
  obtain ⟨_,b,_⟩ := c.cover (fun p => p) _ (by (set_option backward.isDefEq.respectTransparency false in
                                                have qq31 := fun (qq1 : ShelfModel.Stage) => have qq29 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 P.obj qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                  (GermKit.U.standard (Type 3)) _ P.obj _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                  (Type 3)) _ P.obj _ qq2 qq4 qq3 :); have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq23 := (fun (qq7 : NSA.Obj.El (Arr P.obj P.obj)) (qq8 : Reidx qq1)
                                                  (qq9 : (i : ShelfModel.Sample) → qq2 (qq8.run i) → qq2 (qq8.run i)) (qq10 : Rep qq8.stage qq7 qq9) => have qq21 := (fun (qq11 : NSA.Obj.El P.obj) (qq12 : Reidx qq8.stage)
                                                  (qq13 : (i : ShelfModel.Sample) → qq2 (qq8.run (qq12.run i))) (qq14 : Rep qq12.stage qq11 qq13) => have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                  (Type 3)) _ P.obj _ (fun i => qq2 (qq8.run (qq12.run i))) (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx (Rep.reidx qq3 qq8) qq12) :); have qq16 := (Transfer.Prog.models_push _
                                                  (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq2 (qq8.run (qq12.run i))) qq15 (Rep.reidx (Rep.reidx qq3 qq8) qq12) :); have qq17 := (Transfer.Prog.models_push _
                                                  (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj P.obj) _ qq7 _ (fun i => qq9 (qq12.run i)) qq16 (Rep.reidx qq10 qq12) :); have qq18 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  ρ.1.1.2) P.obj _ qq11 _ qq13 qq17 qq14 :); have qq19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj P.obj qq7 qq11) _ qq18 :); (Transfer.tr_eq _ _ _
                                                  (ieval qq7 qq11) _ _ qq14 qq19 :) :); (Transfer.tr_all _ _ (fun i => i = ieval qq7 i) (fun i i_1 => i_1 = qq9 i i_1) (Rep.reidx qq3 qq8) qq21 :) :); have qq24 := (@Transfer.tr_ex qq1
                                                  (Arr P.obj P.obj) (fun i => qq2 i → qq2 i) (fun g => ∀ (i : NSA.Obj.El P.obj), i = ieval g i) (fun i g => ∀ (i_1 : qq2 i), i_1 = g i_1) qq6 qq23 :); have qq27 := (fun
                                                  (qq25 : ShelfModel.Sample) => @AutoInt.solve (qq2 qq25) (qq2 qq25) (fun i => i) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq24 qq27) :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq29 :)
                                                exact AutoInt.of_spec (Transfer.doneClose _ _ qq31)))
    ((q.bot hA).relax (fun p => (ok p).1))
  exact ⟨{
    T := ISections c.code
    ne := ⟨b.code⟩
    zone := fun p t => c.zone p (c.intern.sec t p)
    fast := fun g _ hg ht => c.fast g _ hg (open_section _ hg ht)
    cover := fun g Z hg hZ => by
      obtain ⟨x,hx,e⟩ := c.cover g Z hg hZ
      obtain ⟨t,w⟩ := fill_section c.intern b.code hg hx
      exact ⟨t,isInternal_arr _,fun i => by rw [w]; exact e i⟩
    }⟩

structure PairDrawer (q : Compiler C) {P : Probe} {J : Obj.{0}}
    (d : J → ℝˢ) (A : P → K.Wire) where
  T : Obj.{3}
  ne : Nonempty T
  zone : ∀ p, J → T → C.Zone (A p)
  fast {I : Obj.{3}} (g : I → P) (j : I → J) (k : I → T) :
    IsInternal g → IsInternal j → IsInternal k →
    q.Fast (fun i => d (j i)) (fun i => zone (g i) (j i) (k i))
  cover {I : Obj.{3}} (g : I → P) (j : I → J) :
    IsInternal g → IsInternal j → ∀ Z : ∀ i, C.Zone (A (g i)),
    q.Fast (fun i => d (j i)) Z →
    ∃ k : I → T, IsInternal k ∧ ∀ i, zone (g i) (j i) (k i) = Z i

theorem pair_in {I P J : Obj} (R : (I → P) → (I → J) → Prop)
    {g : I → P} {j : I → J} (hg : IsInternal g) (hj : IsInternal j)
    (h : ∀ f : I ⟶ᵢ (P ×ᵢ J), R (fun i => ifst (f i)) (fun i => isnd (f i))) :
    R g j := by
  obtain ⟨g,rfl⟩ := hg; obtain ⟨j,rfl⟩ := hj
  obtain ⟨f,e⟩ : IsInternal (fun i => ipair (g i) (j i)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                let q24 := ProdObj P J
                                                                let q46 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2)
                                                                  (GermKit.U.standard (Type u_2)) Transfer.Prog.empty P) J
                                                                have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q71 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 P q4) =>
                                                                  have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ P _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  ρ.1.2 → ρ.2) _ _ q9 :); have q69 := (fun (q6 : ShelfModel.Sample → Type u_3) (q7 : Rep q1 J q6) => have q68 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2
                                                                  (q11.run i) → q4 (q11.run i)) (q13 : Rep q11.stage g q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2
                                                                  (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ J _
                                                                  (fun i => q6 (q11.run i)) q14 (Rep.reidx q7 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q67 := (fun (q17 : Reidx q11.stage)
                                                                  (q18 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run i)) → q6 (q11.run (q17.run i))) (q19 : Rep q17.stage j q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q11) q17) :);
                                                                  have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ P _ (fun i => q4 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage)
                                                                  (Rep.reidx (Rep.reidx q5 q11) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ J _ (fun i => q6 (q11.run
                                                                  (q17.run i))) q21 (Rep.reidx (Rep.reidx q7 q11) q17) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Type (max u_2 u_3)) (GermKit.U.standard (Type (max u_2 u_3))) _ q24 _ (fun i => q4 (q11.run (q17.run i)) × q6 (q11.run (q17.run i))) q20 q23 :);
                                                                  have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q61 := (fun (q27 : NSA.Obj.El (Arr I q24)) (q28 : Reidx q17.stage)
                                                                  (q29 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run (q28.run i))) → q4 (q11.run (q17.run (q28.run i))) × q6 (q11.run (q17.run (q28.run i))))
                                                                  (q30 : Rep q28.stage q27 q29) => have q59 := (fun (q31 : NSA.Obj.El I) (q32 : Reidx q28.stage) (q33 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run (q28.run (q32.run i)))))
                                                                  (q34 : Rep q32.stage q31 q33) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q17) q28) q32 :); have q36 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                  (Rep.reidx q5 q11) q17) q28) q32 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ P _ (fun i => q4 (q11.run (q17.run
                                                                  (q28.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ J _
                                                                  (fun i => q6 (q11.run (q17.run (q28.run (q32.run i))))) q37 q35 :); have q39 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q28) q32 :);
                                                                  have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q17.run (q28.run (q32.run i)))))
                                                                  (@Transfer.Prog.models_empty q32.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ P _ (fun i => q4 (q11.run
                                                                  (q17.run (q28.run (q32.run i))))) q40 q36 :); have q42 := (Rep.reidx (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q12 q13 q17) q28) q32 :);
                                                                  have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P) _ g _ (fun i => q12 (q17.run (q28.run (q32.run i)))) q41 q42 :);
                                                                  have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q31 _ q33 q43 q34 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P g q31) _ q44 :);
                                                                  have q47 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : PUnit.{1}) × Type u_2) × Type u_3) (fun ρ => ρ.1.2) P q46 (ieval g q31) (fun i => ⟨⟨PUnit.unit, q4 (q11.run
                                                                  (q17.run (q28.run (q32.run i))))⟩, q6 (q11.run (q17.run (q28.run (q32.run i))))⟩) (fun i => q12 (q17.run (q28.run (q32.run i))) (q33 i)) q38 q45 :);
                                                                  have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ J _ (fun i => q6 (q11.run (q17.run (q28.run (q32.run i))))) q40 q35 :);
                                                                  have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ j _ (fun i => q18 (q28.run (q32.run i))) q48 (Rep.reidx (@Rep.reidx _ _ _ j q18 q19 q28) q32) :);
                                                                  have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q31 _ q33 q49 q34 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J j q31) _ q50 :);
                                                                  have q52 := (@Transfer.Prog.models_push q32.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type u_3) × ρ.1.2) (fun ρ => ρ.1.2) J (Transfer.Prog.push
                                                                  ((_ : (_ : PUnit.{1}) × Type u_2) × Type u_3) (fun ρ => ρ.1.2) P q46 (ieval g q31)) (ieval j q31) (fun i => ⟨⟨⟨PUnit.unit, q4 (q11.run (q17.run (q28.run (q32.run i))))⟩, q6
                                                                  (q11.run (q17.run (q28.run (q32.run i))))⟩, q12 (q17.run (q28.run (q32.run i))) (q33 i)⟩) (fun i => q18 (q28.run (q32.run i)) (q33 i)) q47 q51 :);
                                                                  have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 P J (ieval g q31) (ieval j q31)) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type
                                                                  (max u_2 u_3)) (GermKit.U.standard (Type (max u_2 u_3))) _ q24 _ (fun i => q4 (q11.run (q17.run (q28.run (q32.run i)))) × q6 (q11.run (q17.run (q28.run (q32.run i))))) q40
                                                                  (@Transfer.Prog.rep_readType _ _ _ q46 _ q38) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q24) _ q27 _ (fun i => q29 (q32.run i)) q54
                                                                  (Rep.reidx q30 q32) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q31 _ q33 q55 q34 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@ieval._proof_1 I q24 q27 q31) _ q56 :); (Transfer.tr_eq _ _ (ipair (ieval g q31) (ieval j q31)) (ieval q27 q31) _ _ q53 q57 :) :); (@Transfer.tr_all q28.stage I (fun i =>
                                                                  q2 (q11.run (q17.run (q28.run i)))) (fun i => ipair (ieval g i) (ieval j i) = ieval q27 i) (fun i i_1 => (q12 (q17.run (q28.run i)) i_1, q18 (q28.run i) i_1) = q29 i i_1)
                                                                  (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q28) q59 :) :); have q62 := (@Transfer.tr_ex q17.stage (Arr I q24) (fun i => q2 (q11.run (q17.run i)) → q4 (q11.run
                                                                  (q17.run i)) × q6 (q11.run (q17.run i))) (fun g_1 => ∀ (i : NSA.Obj.El I), ipair (ieval g i) (ieval j i) = ieval g_1 i) (fun i g => ∀ (i_1 : q2 (q11.run (q17.run i))), (q12
                                                                  (q17.run i) i_1, q18 i i_1) = g i_1) q26 q61 :); have q65 := (fun (q63 : ShelfModel.Sample) => @AutoInt.solve (q2 (q11.run (q17.run q63))) (q4 (q11.run (q17.run q63)) × q6
                                                                  (q11.run (q17.run q63))) (fun i => (q12 (q17.run q63) i, q18 q63 i)) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q62 q65) :) :); (Transfer.discharge _ _
                                                                  (Arr I J) _ _ q16 q67 :) :); (Transfer.discharge _ _ (Arr I P) _ _ q10 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_3 + 1))
                                                                  (Type u_3)) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q71 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q73 :)
                                                                exact AutoInt.of_spec (Transfer.doneClose _ _ q75))
  specialize h f
  rw [← e] at h
  simpa only [ifst_ipair,isnd_ipair] using h

theorem Cold.pairDrawer (q : Cold C) {P : Probe} {J : Obj.{0}} [Testable J]
    {d : J → ℝˢ} {A : P → K.Wire}
    (hd : Legal d) (hA : Legal A) (ok : ∀ j, 0 ≤ d j ∧ d j ≼ q.A) :
    Nonempty (PairDrawer q.toCompiler d A) := by
  obtain ⟨c⟩ := q.drawer (P := ⟨P ×ᵢ J,inferInstance⟩)
    (d := fun x => d (isnd x)) (A := fun x => A (ifst x))
    (by exact fun I => plot_fun fun J_1 r x a => Plot.app (hd J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
      (Type 3)) Transfer.Prog.empty ↑P) J) J_1) ‹Plot x›))) (by exact fun I => plot_fun fun J_1 r x a => Plot.app (hA J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ =>
      ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑P) J) J_1) ‹Plot x›))) (fun _ => ok _)
  let X (p : P) := c.T → C.Zone (A p)
  let z : ∀ p, J → X p := fun p j =>
    cast (congrArg X (ifst_ipair p j)) (c.zone (ipair p j))
  have e (v : P ×ᵢ J) : z (ifst v) (isnd v) = c.zone v := by
    apply eq_of_heq
    unfold z
    refine (cast_heq _ _).trans ?_
    rw [ipair_eta]
  refine ⟨⟨_,c.ne,z,?_,?_⟩⟩
  · intro I g j k hg hj hk
    refine pair_in (fun g j => q.Fast (fun i => d (j i)) (fun i => z (g i) (j i) (k i)))
      hg hj (fun f => ?_)
    simp only [e]; exact c.fast f k (isInternal_arr _) hk

  · intro I g j hg hj
    refine pair_in (fun g j => ∀ U : ∀ i, C.Zone (A (g i)), q.Fast (fun i => d (j i)) U →
      ∃ k, IsInternal k ∧ ∀ i, z (g i) (j i) (k i) = U i) hg hj (fun f U => ?_)
    simp only [e]
    exact c.cover f U (isInternal_arr _)
