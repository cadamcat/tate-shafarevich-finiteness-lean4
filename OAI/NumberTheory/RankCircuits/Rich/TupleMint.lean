-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Supply

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

open Extend

private theorem route {I J T : Obj} {D : I → Obj} (h : IsInternal D)
    (r : J ⟶ᵢ I) (g : IsInternal (fun j => D (r j)))
    (t : Extend (fun j => D (r j)) ⟶ᵢ T) (x : T) :
    ∃ s : J ⟶ᵢ (Extend D ⟶ᵢ T), ∀ j k, s j (h.pair (r j) k) = t (g.pair j k) := by
  obtain ⟨D,rfl⟩ := h
  revert x
  (suffices q0 : ∀ {T : Type u_3} {J : Type u_2} {I : Type u_1} (D : I → Type u_4) (r : J → I) (capture : ∀ (j : J), D (r j) = (fun (x : I) => D x) (r j)) (t : (j : J) × D (r j) → T) (capture_1 : ∀ (j : J), D (r j) = (fun (j : J) => D
     (r j)) j) (x : T), ∃ (s : J → (x : I) × D x → T), ∀ (j : J) (k : D (r j)), s j ⟨r j, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, D (r j)⟩, (fun (x : I) => D x) (r j)⟩, capture j⟩, k⟩) k⟩ = t ⟨j, cast (itransport._proof_1
     ⟨⟨⟨⟨PUnit.unit, D (r j)⟩, (fun (j : J) => D (r j)) j⟩, capture_1 j⟩, k⟩) k⟩ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := GermKit.U.standard (Type u_1)
      let q10 := GermKit.U.standard (Type u_4)
      let q16 := Arr I q10
      let q23 := Arr J I
      have q25 := @Exists.intro (Obj.El q16) (fun g => ieval D = ieval g) D rfl
      have q26 := fun (q24 : Obj.El J) => id (IsInternal.pair._proof_1 q25 (ieval r q24))
      let q43 := fixed (Type u_4)
      let q44 := opack (ieval D)
      let q89 := Arr J q43
      let q90 := opack fun j => ieval D (ieval r j)
      let q93 := Extend fun j => ieval D (ieval r j)
      have q101 := fun (q100 : Obj.El J) => id (IsInternal.pair._proof_1 g q100)
      let q168 := Extend (ieval D)
      let q172 := Arr q168 T
      have q325 := fun (q1 : ShelfModel.Stage) => have q323 := (fun (q2 : ShelfModel.Sample → Type u_3) (q3 : Rep q1 T q2) => have q321 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 J q4) => have q319 := (fun
        (q6 : ShelfModel.Sample → Type u_1) (q7 : Rep q1 I q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type
        (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) _ q10 _ (fun i => Type u_4) q9 (@Transfer.tr_std q1 (Type (u_4 + 1)) (Type u_4)) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q318 := (fun
        (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q6 (q13.run i) → Type u_4) (q15 : Rep q13.stage D q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q13.run i))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q5 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run i)) q17 (Rep.reidx q7 q13) :); have q19 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q317 := (fun (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → q4 (q13.run (q20.run i)) → q6 (q13.run (q20.run i))) (q22 : Rep q20.stage r q21) =>
        have q64 : (∀ (q27 : Obj.El J) (q28 : Reidx q20.stage) (q29 : (i : ShelfModel.Sample) → q4 (q13.run (q20.run (q28.run i)))), Rep q28.stage (α := fun (i : ShelfModel.Sample) => q4 (q13.run (q20.run
          (q28.run i)))) q27 q29 → Transfer.Tr q28.stage (ieval D (ieval r q27) = ieval q44 (ieval r q27)) fun (i : ShelfModel.Sample) => Eq.{u_4 + 2} (α := (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type
          (u_4 + 1)) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)))) => ρ.fst (β := fun
          (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type
          (u_4 + 1))).fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) => ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type
          (u_4 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_1) PUnit.unit (q6 (q13.run (q20.run (q28.run i))))) (Type u_4)) (q14 (q20.run (q28.run i)))) (q21 (q28.run i) (q29 i))).1.1.2) ((Sigma.mk (β := fun
          (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) =>
          Type (u_4 + 1)))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1))).fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type
          (u_4 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1))) (Sigma.mk (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_1) PUnit.unit (q6 (q13.run (q20.run (q28.run i))))) (Type u_4)) (q14 (q20.run (q28.run i)))) (q21 (q28.run i)
          (q29 i)) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun
          (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1))).fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1)).1.2 (Sigma.mk
          (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun
          (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1))).fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1)) (Sigma.mk (β := fun
          (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type
          (u_4 + 1))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_1) PUnit.unit (q6 (q13.run (q20.run (q28.run i))))) (Type u_4)) (q14 (q20.run (q28.run i)))) (q21
          (q28.run i) (q29 i))).2) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd
          (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun
          (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1))).fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1)) (Sigma.mk (β := fun
          (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type
          (u_4 + 1))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_1) PUnit.unit (q6 (q13.run (q20.run (q28.run i))))) (Type u_4)) fun (x : Sigma.snd (β := fun
          (x : PUnit.{1}) => Type u_1) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) =>
          Type u_1) PUnit.unit (q6 (q13.run (q20.run (q28.run i))))) (Type u_4)))) => q14 (q20.run (q28.run i)) x) (q21 (q28.run i) (q29 i)) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type
          (u_4 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1))).fst (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type
          (u_4 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1))).fst (β := fun
          (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) =>
          Type (u_4 + 1)).snd (β := fun (x : PUnit.{1}) => Type u_1) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)) (Sigma.mk (β := fun
          (x : PUnit.{1}) => Type u_1) PUnit.unit (q6 (q13.run (q20.run (q28.run i))))) (Type u_4)) fun (x : Sigma.snd (β := fun (x : PUnit.{1}) => Type u_1) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)) (Sigma.mk
          (β := fun (x : (_ : PUnit.{1}) × Type u_1) => Type (u_4 + 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_1) PUnit.unit (q6 (q13.run (q20.run (q28.run i))))) (Type u_4)))) => q14 (q20.run (q28.run i)) x) (q21 (q28.run i)
          (q29 i))).2)) := (fun (q27 : Obj.El J) (q28 : Reidx q20.stage) (q29 : (i : ShelfModel.Sample) → q4 (q13.run (q20.run (q28.run i)))) (q30 : Rep q28.stage q27 q29) => let q31 := (ieval r q27 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q20) q28) :);
        have q33 := (@Transfer.tr_std q28.stage (Type (u_4 + 1)) (Type u_4) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) _ q10 _ (fun i => Type u_4) q32 q33 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ D _ (fun i => q14 (q20.run (q28.run i))) q34 (Rep.reidx (Rep.reidx q15 q20) q28) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
        (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q13.run (q20.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q20) q28) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q28.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q20) q28) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ r _ (fun i => q21 (q28.run i)) q37
        (Rep.reidx q22 q28) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q27 _ q29 q38 q30 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I r q27) _ q39 :);
        have q41 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) (fun ρ =>
        ρ.1.2 → ρ.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q8 Transfer.Prog.empty I) q10) D) q31 (fun i =>
        ⟨⟨⟨PUnit.unit, q6 (q13.run (q20.run (q28.run i)))⟩, Type u_4⟩, q14 (q20.run (q28.run i))⟩) (fun i => q21 (q28.run i) (q29 i)) q35 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 D q31) _ q41 :);
        have q57 := (fun (q45 : Obj.El I) (q46 : Reidx q28.stage) (q47 : (i : ShelfModel.Sample) → q6 (q13.run (q20.run (q28.run (q46.run i))))) (q48 : Rep q46.stage q45 q47) => have q49 := (@Transfer.tr_std q46.stage (Type (u_4 + 1))
        (Type u_4) :); have q50 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q20) q28) q46 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q28.run (q46.run i)))))
        (@Transfer.Prog.models_empty q46.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) _ q10 _ (fun i => Type u_4) q51 q49 :); have q53 := (Rep.reidx (Rep.reidx
        (Rep.reidx q15 q20) q28) q46 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ D _ (fun i => q14 (q20.run (q28.run (q46.run i)))) q52 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q45 _ q47 q54 q48 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 D q45) _ q55 :) :); have q58 := (opack_rep _ _ (ieval D) _ _ (fun i x => q14 (q20.run (q28.run i)) x) (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q13) q20) q28) q33 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) _ q43 _ (fun i => Type u_4) q32 q33 :); have q60 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr I q43) _ q44 _ (fun i x => q14 (q20.run (q28.run i)) x) q59 q58 :); have q61 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ =>
        ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) (fun ρ => ρ.1.2 → ρ.2) (Arr I q43) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1)))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q8 Transfer.Prog.empty I) q43) q44) q31 (fun i => ⟨⟨⟨PUnit.unit, q6 (q13.run (q20.run (q28.run i)))⟩, Type u_4⟩, fun x => q14 (q20.run (q28.run i)) x⟩) (fun i => q21 (q28.run i)
        (q29 i)) q60 q40 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q43 q44 q31) _ q61 :); (Transfer.tr_eq _ _ (ieval D q31) (ieval q44 q31) _ _ q42 q62 :) :); have q65 := (Transfer.tr_all _ _ (fun j => ieval D
        (ieval r j) = ieval q44 (ieval r j)) (fun i j => q14 (q20.run i) (q21 i j) = q14 (q20.run i) (q21 i j)) (Rep.reidx (Rep.reidx q5 q13) q20) q64 :); have q316 := (fun (q66 : Reidx q20.stage) (q67 : ∀ (i : ShelfModel.Sample) (j : q4
        (q13.run (q20.run (q66.run i)))), q14 (q20.run (q66.run i)) (q21 (q66.run i) j) = q14 (q20.run (q66.run i)) (q21 (q66.run i) j)) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _
        (fun i => q4 (q13.run (q20.run (q66.run i)))) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q20) q66) :); have q69 := (@Transfer.tr_std q66.stage (Type (u_4 + 1)) (Type u_4) :); have q87 := (fun
        (q70 : Obj.El J) (q71 : Reidx q66.stage) (q72 : (i : ShelfModel.Sample) → q4 (q13.run (q20.run (q66.run (q71.run i))))) (q73 : Rep q71.stage q70 q72) => have q74 := (@Transfer.tr_std q71.stage (Type (u_4 + 1)) (Type u_4) :);
        have q75 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q20) q66) q71 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q71.run i)))))
        (@Transfer.Prog.models_empty q71.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) _ q10 _ (fun i => Type u_4) q76 q74 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ D _ (fun i => q14 (q20.run (q66.run (q71.run i)))) q77 (@Rep.reidx _ q16 _ D _ (@Rep.reidx _ q16 _ D _ (Rep.reidx q15 q20) q66) q71) :); have q79 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q20) q66) q71 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q13.run (q20.run (q66.run (q71.run i)))))
        (@Transfer.Prog.models_empty q71.stage) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q71.run i))))) q80 q75 :); have q82 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) q23 _ r _ (fun i => q21 (q66.run (q71.run i))) q81 (Rep.reidx (@Rep.reidx _ q23 _ r q21 q22 q66) q71) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q70 _ q72 q82 q73 :);
        have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I r q70) _ q83 :); have q85 := (@Transfer.Prog.models_push q71.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) (fun ρ => ρ.1.2 → ρ.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1)))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q8 Transfer.Prog.empty I) q10) D) (ieval r q70) (fun i => ⟨⟨⟨PUnit.unit, q6 (q13.run (q20.run (q66.run (q71.run i))))⟩, Type u_4⟩, q14 (q20.run (q66.run (q71.run i)))⟩) (fun i => q21
        (q66.run (q71.run i)) (q72 i)) q78 q84 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 D (ieval r q70)) _ q85 :) :); have q88 := (opack_rep _ _ (fun j => ieval D (ieval r j)) _ _ (fun i j => q14 (q20.run (q66.run i))
        (q21 (q66.run i) j)) (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q20) q66) q69 q87 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u_4) q89 _ q90 _ (fun i j => q14 (q20.run (q66.run i)) (q21
        (q66.run i) j)) q68 q88 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q91 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_4 u_2)) (GermKit.U.standard (Type (max u_4 u_2))) _ q93 _
        (fun i => (j : q4 (q13.run (q20.run (q66.run i)))) × q14 (q20.run (q66.run i)) (q21 (q66.run i) j)) (@Transfer.Prog.models_empty q66.stage) q92 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard
        (Type u_3)) _ T _ (fun i => q2 (q13.run (q20.run (q66.run i)))) q94 (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q20) q66) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q95 :); have q315 := (fun
        (q97 : Reidx q66.stage) (q98 : (i : ShelfModel.Sample) → (j : q4 (q13.run (q20.run (q66.run (q97.run i))))) × q14 (q20.run (q66.run (q97.run i))) (q21 (q66.run (q97.run i)) j) → q2 (q13.run (q20.run (q66.run (q97.run i)))))
        (q99 : Rep q97.stage t q98) => have q102 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q20) q66) q97 :); have q112 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q20) q66) q97 :); have q143 := (fun (q103 : Obj.El J)
        (q104 : Reidx q97.stage) (q105 : (i : ShelfModel.Sample) → q4 (q13.run (q20.run (q66.run (q97.run (q104.run i)))))) (q106 : Rep q104.stage q103 q105) => have q107 := (@Transfer.tr_std q104.stage (Type (u_4 + 1)) (Type u_4) :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q97.run (q104.run i)))))) (@Transfer.Prog.models_empty q104.stage) (@Rep.reidx _ q8 _ I _ (@Rep.reidx _ q8 _ I _
        (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q20) q66) q97) q104) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) _ q10 _ (fun i => Type u_4) q108 q107 :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ D _ (fun i => q14 (q20.run (q66.run (q97.run (q104.run i))))) q109 (@Rep.reidx _ q16 _ D _ (@Rep.reidx _ q16 _ D _ (@Rep.reidx _ q16 _ D _
        (Rep.reidx q15 q20) q66) q97) q104) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q13.run (q20.run (q66.run (q97.run (q104.run i))))))
        (@Transfer.Prog.models_empty q104.stage) (@Rep.reidx _ _ _ J _ q102 q104) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q97.run (q104.run i)))))) q111
        (Rep.reidx q112 q104) :); have q114 := (Rep.reidx (@Rep.reidx _ q23 _ r _ (@Rep.reidx _ q23 _ r q21 q22 q66) q97) q104 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ r _ (fun i => q21 (q66.run (q97.run
        (q104.run i)))) q113 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q103 _ q105 q115 q106 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I r q103) _ q116 :);
        have q118 := (@Transfer.Prog.models_push q104.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) (fun ρ =>
        ρ.1.2 → ρ.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q8 Transfer.Prog.empty I) q10) D) (ieval r q103)
        (fun i => ⟨⟨⟨PUnit.unit, q6 (q13.run (q20.run (q66.run (q97.run (q104.run i)))))⟩, Type u_4⟩, q14 (q20.run (q66.run (q97.run (q104.run i))))⟩) (fun i => q21 (q66.run (q97.run (q104.run i))) (q105 i)) q110 q117 :);
        have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 D (ieval r q103)) _ q118 :); have q136 := (fun (q120 : Obj.El J) (q121 : Reidx q104.stage) (q122 : (i : ShelfModel.Sample) → q4 (q13.run (q20.run (q66.run
        (q97.run (q104.run (q121.run i))))))) (q123 : Rep q121.stage q120 q122) => have q124 := (Rep.reidx (@Rep.reidx _ q16 _ D _ (@Rep.reidx _ q16 _ D _ (@Rep.reidx _ q16 _ D _ (Rep.reidx q15 q20) q66) q97) q104) q121 :);
        have q125 := (@Transfer.tr_std q121.stage (Type (u_4 + 1)) (Type u_4) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q97.run (q104.run (q121.run i)))))))
        (@Transfer.Prog.models_empty q121.stage) (@Rep.reidx _ q8 _ I _ (Rep.reidx q112 q104) q121) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) _ q10 _ (fun i =>
        Type u_4) q126 q125 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ D _ (fun i => q14 (q20.run (q66.run (q97.run (q104.run (q121.run i)))))) q127 q124 :); have q129 := (Transfer.Prog.models_push _
        (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q13.run (q20.run (q66.run (q97.run (q104.run (q121.run i))))))) (@Transfer.Prog.models_empty q121.stage) (@Rep.reidx _ _ _ J _
        (@Rep.reidx _ _ _ J _ q102 q104) q121) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q97.run (q104.run (q121.run i))))))) q129 (Rep.reidx
        (Rep.reidx q112 q104) q121) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ r _ (fun i => q21 (q66.run (q97.run (q104.run (q121.run i))))) q130 (@Rep.reidx _ q23 _ r _ q114 q121) :);
        have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q120 _ q122 q131 q123 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I r q120) _ q132 :); have q134 := (@Transfer.Prog.models_push q121.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) (fun ρ => ρ.1.2 → ρ.2) q16 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q8 Transfer.Prog.empty I) q10) D) (ieval r q120) (fun i => ⟨⟨⟨PUnit.unit, q6 (q13.run
        (q20.run (q66.run (q97.run (q104.run (q121.run i))))))⟩, Type u_4⟩, q14 (q20.run (q66.run (q97.run (q104.run (q121.run i)))))⟩) (fun i => q21 (q66.run (q97.run (q104.run (q121.run i)))) (q122 i)) q128 q133 :);
        (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 D (ieval r q120)) _ q134 :) :); have q137 := (opack_rep _ _ (fun j => ieval D (ieval r j)) _ _ (fun i j => q14 (q20.run (q66.run (q97.run (q104.run i)))) (q21 (q66.run
        (q97.run (q104.run i))) j)) (@Rep.reidx _ _ _ J _ q102 q104) q107 q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) _ q43 _ (fun i => Type u_4) q111 q107 :);
        have q139 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q89 _ q90 _ (fun i j => q14 (q20.run (q66.run (q97.run (q104.run i)))) (q21 (q66.run (q97.run (q104.run i))) j)) q138 q137 :);
        have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q103 _ q105 q139 q106 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q43 q90 q103) _ q140 :); (Transfer.tr_eq _ _ (ieval D (ieval r q103))
        (ieval q90 q103) _ _ q119 q141 :) :); have q144 := (@Transfer.tr_all q97.stage J (fun i => q4 (q13.run (q20.run (q66.run (q97.run i))))) (fun j => ieval D (ieval r j) = ieval q90 j) (fun i j => q14 (q20.run (q66.run (q97.run i)))
        (q21 (q66.run (q97.run i)) j) = q14 (q20.run (q66.run (q97.run i))) (q21 (q66.run (q97.run i)) j)) q102 q143 :); have q314 := (fun (q145 : Reidx q97.stage) (q146 : ∀ (i : ShelfModel.Sample) (j : q4 (q13.run (q20.run (q66.run
        (q97.run (q145.run i)))))), q14 (q20.run (q66.run (q97.run (q145.run i)))) (q21 (q66.run (q97.run (q145.run i))) j) = q14 (q20.run (q66.run (q97.run (q145.run i)))) (q21 (q66.run (q97.run (q145.run i))) j)) => have q308 := (fun
        (q147 : Obj.El T) (q148 : Reidx q145.stage) (q149 : (i : ShelfModel.Sample) → q2 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run i))))))) (q150 : Rep q148.stage q147 q149) => have q151 := (@Transfer.tr_std q148.stage (Type
        (u_4 + 1)) (Type u_4) :); have q159 := (Rep.reidx (@Rep.reidx _ q16 _ D _ (@Rep.reidx _ q16 _ D _ (@Rep.reidx _ q16 _ D _ (Rep.reidx q15 q20) q66) q97) q145) q148 :); have q163 := (fun (q152 : Obj.El I) (q153 : Reidx q148.stage)
        (q154 : (i : ShelfModel.Sample) → q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q153.run i)))))))) (q155 : Rep q153.stage q152 q154) => have q156 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i =>
        q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q153.run i)))))))) (@Transfer.Prog.models_empty q153.stage) (@Rep.reidx _ q8 _ I _ (@Rep.reidx _ q8 _ I _ (@Rep.reidx _ q8 _ I _ q112 q145) q148) q153) :);
        have q157 := (@Transfer.tr_std q153.stage (Type (u_4 + 1)) (Type u_4) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) _ q10 _ (fun i => Type u_4) q156 q157 :);
        have q160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ D _ (fun i => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q153.run i))))))) q158 (Rep.reidx q159 q153) :); have q161 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) I _ q152 _ q154 q160 q155 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 D q152) _ q161 :) :); have q164 := (opack_rep _ _ (ieval D) _ _ (fun i x => q14 (q20.run (q66.run (q97.run (q145.run
        (q148.run i))))) x) (@Rep.reidx _ q8 _ I _ (@Rep.reidx _ q8 _ I _ q112 q145) q148) q151 q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q97.run (q145.run
        (q148.run i))))))) (@Transfer.Prog.models_empty q148.stage) (@Rep.reidx _ q8 _ I _ (@Rep.reidx _ q8 _ I _ q112 q145) q148) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u_4) (Arr I q43) _ q44 _ (fun i x => q14
        (q20.run (q66.run (q97.run (q145.run (q148.run i))))) x) q165 q164 :); have q167 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q166 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_4 u_1))
        (GermKit.U.standard (Type (max u_4 u_1))) _ q168 _ (fun i => (x : q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run i))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run i))))) x)
        (@Transfer.Prog.models_empty q148.stage) q167 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ T _ (fun i => q2 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run i))))))) q169
        (@Rep.reidx _ _ _ T _ (@Rep.reidx _ _ _ T _ (@Rep.reidx _ _ _ T _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q20) q66) q97) q145) q148) :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q170 :);
        have q173 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run i))))))) (@Transfer.Prog.models_empty q148.stage)
        (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q102 q145) q148) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_3 u_4 u_1)) (GermKit.U.standard (Type (max u_3 u_4 u_1))) _ q172 _ (fun i => (x : q6 (q13.run (q20.run
        (q66.run (q97.run (q145.run (q148.run i))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run i))))) x → q2 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run i))))))) q173 q171 :);
        have q175 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q174 :); have q193 := (Rep.reidx (@Rep.reidx _ q23 _ r _ (@Rep.reidx _ q23 _ r _ (@Rep.reidx _ q23 _ r q21 q22 q66) q97) q145) q148 :); have q306 := (fun
        (q176 : Obj.El (Arr J q172)) (q177 : Reidx q148.stage) (q178 : (i : ShelfModel.Sample) → q4 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run i))))))) → (x : q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run
        (q177.run i)))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run i)))))) x → q2 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run i)))))))) (q179 : Rep q177.stage q176 q178) =>
        have q223 := (Rep.reidx (@Rep.reidx _ _ _ T _ (@Rep.reidx _ _ _ T _ (@Rep.reidx _ _ _ T _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q20) q66) q97) q145) q148) q177 :);
        have q304 : (∀ (q180 : Obj.El J) (q181 : Reidx q177.stage) (q182 : (i : ShelfModel.Sample) → q4 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run
          (q181.run i))))))))), Rep q181.stage q180 q182 → Transfer.Tr q181.stage (∀ (x : Obj.El (ieval D (ieval r q180))), ieval (ieval q176 q180) (IsInternal.pair q25 (ieval r q180) x) = ieval t (IsInternal.pair g q180 x)) fun i =>
          ∀ (y : q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i)))))) (q182 i))), q178 (q181.run i) (q182 i) ⟨q21 (q66.run (q97.run (q145.run
          (q148.run (q177.run (q181.run i)))))) (q182 i), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run
          (q181.run i)))))) (q182 i))⟩, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i)))))) (q182 i))⟩, q67 (q97.run (q145.run (q148.run
          (q177.run (q181.run i))))) (q182 i)⟩, y⟩) y⟩ = q98 (q145.run (q148.run (q177.run (q181.run i)))) ⟨q182 i, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i)))))))
          (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i)))))) (q182 i))⟩, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run
          (q181.run i)))))) (q182 i))⟩, q146 (q148.run (q177.run (q181.run i))) (q182 i)⟩, y⟩) y⟩) := (fun (q180 : Obj.El J) (q181 : Reidx q177.stage) (q182 : (i : ShelfModel.Sample) → q4 (q13.run (q20.run (q66.run (q97.run (q145.run
        (q148.run (q177.run (q181.run i))))))))) (q183 : Rep q181.stage q180 q182) => let q184 := (ieval r q180 :); have q185 := (Rep.reidx (@Rep.reidx _ q8 _ I _ (@Rep.reidx _ q8 _ I _ (@Rep.reidx _ q8 _ I _ q112 q145) q148) q177) q181 :);
        have q186 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))))) (@Transfer.Prog.models_empty q181.stage) q185 :);
        have q187 := (@Transfer.tr_std q181.stage (Type (u_4 + 1)) (Type u_4) :); have q188 := (Transfer.Prog.models_push _ (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) _ q10 _ (fun i => Type u_4) q186 q187 :);
        have q189 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ D _ (fun i => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i)))))))) q188 (@Rep.reidx _ q16 _ D _
        (@Rep.reidx _ q16 _ D _ q159 q177) q181) :); have q190 := (Rep.reidx (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q102 q145) q148) q177) q181 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
        (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))))) (@Transfer.Prog.models_empty q181.stage) q190 :); have q192 := (Transfer.Prog.models_push _
        (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))))) q191 q185 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ r _ (fun i => q21
        (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))) q192 (Rep.reidx (Rep.reidx q193 q177) q181) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q180 _ q182 q194 q183 :);
        have q196 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I r q180) _ q195 :); have q197 := (@Transfer.Prog.models_push q181.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ =>
        ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) (fun ρ => ρ.1.2 → ρ.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1)))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q8 Transfer.Prog.empty I) q10) D) q184 (fun i => ⟨⟨⟨PUnit.unit, q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))))⟩, Type u_4⟩, q14 (q20.run
        (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i)))))))⟩) (fun i => q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i)))))) (q182 i)) q189 q196 :); have q198 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q10 D q184) _ q197 :); let q200 := (ieval D q184 :); let q234 := (ieval q44 q184 :); have q235 := (IsInternal.pair._proof_1 q25 q184 :); let q254 := (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u_4) q10 Transfer.Prog.empty q200 :); have q284 := (Rep.reidx (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q98 q99 q145) q148) q177) q181 :); let q286 := (ieval q90 q180 :);
        have q287 := (IsInternal.pair._proof_1 g q180 :); have q302 : (∀ (q199 : Obj.El q200) (q201 : Reidx q181.stage) (q202 : (i : ShelfModel.Sample) → q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run
                                                            (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))), Rep q201.stage (α := fun (i : ShelfModel.Sample) => q14
                                                            (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182
                                                            (q201.run i)))) q199 q202 → Transfer.Tr q201.stage (ieval (ieval q176 q180) (IsInternal.pair q25 q184 q199) = ieval t (IsInternal.pair g q180 q199)) fun (i : ShelfModel.Sample) =>
                                                            Eq.{u_3 + 1} (α := (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) =>
                                                            Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_1 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3))) => ρ.fst (β := fun
                                                            (ρ : (_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type
                                                            (max u_1 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3)).fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3).snd (β := fun
                                                            (x : PUnit.{1}) => Type (max u_1 u_4))) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type
                                                            (max u_1 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_1 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3)) (Sigma.mk (β := fun
                                                            (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3) (Sigma.mk (β := fun (x : PUnit.{1}) => Type (max u_1 u_4)) PUnit.unit ((x : q6 (q13.run (q20.run (q66.run (q97.run (q145.run
                                                            (q148.run (q177.run (q181.run (q201.run i)))))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) x)) (q2 (q13.run (q20.run (q66.run
                                                            (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))))))) (q178 (q181.run (q201.run i)) (q182 (q201.run i)))) (Sigma.mk (β := fun (x : q6 (q13.run (q20.run (q66.run
                                                            (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) x) (q21
                                                            (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i))) (cast (itransport._proof_1.{u_4} (Sigma.mk (β := fun
                                                            (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_4) × Type u_4 // Eq.{u_4 + 2} (α := Type u_4) ρ.1.2 ρ.2 }) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_4) => Type u_4)
                                                            (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type u_4) PUnit.unit (q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run
                                                            (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i))))) (q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21
                                                            (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))), q67 (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))) (q182
                                                            (q201.run i))⟩ (q202 i))) (q202 i)))).1.1.2) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type
                                                            (max u_1 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_1 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3))) => ρ.fst (β := fun
                                                            (ρ : (_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type
                                                            (max u_1 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3)).fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3).snd (β := fun
                                                            (x : PUnit.{1}) => Type (max u_1 u_4))) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type
                                                            (max u_1 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_1 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3)) (Sigma.mk (β := fun
                                                            (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3) (Sigma.mk (β := fun (x : PUnit.{1}) => Type (max u_1 u_4)) PUnit.unit ((x : q6 (q13.run (q20.run (q66.run (q97.run (q145.run
                                                            (q148.run (q177.run (q181.run (q201.run i)))))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) x)) (q2 (q13.run (q20.run (q66.run
                                                            (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))))))) (q178 (q181.run (q201.run i)) (q182 (q201.run i)))) (Sigma.mk (β := fun (x : q6 (q13.run (q20.run (q66.run
                                                            (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) x) (q21
                                                            (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i))) (cast (itransport._proof_1.{u_4} (Sigma.mk (β := fun
                                                            (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_4) × Type u_4 // Eq.{u_4 + 2} (α := Type u_4) ρ.1.2 ρ.2 }) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_4) => Type u_4)
                                                            (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type u_4) PUnit.unit (q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run
                                                            (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i))))) (q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21
                                                            (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))), q67 (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))) (q182
                                                            (q201.run i))⟩ (q202 i))) (q202 i))) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) =>
                                                            Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_1 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3))) × ρ.fst (β := fun
                                                            (ρ : (_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type
                                                            (max u_1 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3)).fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3).snd (β := fun
                                                            (x : PUnit.{1}) => Type (max u_1 u_4))).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type
                                                            (max u_1 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_1 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3))) => ρ.fst (β := fun
                                                            (ρ : (_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type
                                                            (max u_1 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3)).fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3).snd (β := fun
                                                            (x : PUnit.{1}) => Type (max u_1 u_4))) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type
                                                            (max u_1 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_1 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3)) (Sigma.mk (β := fun
                                                            (x : (_ : PUnit.{1}) × Type (max u_1 u_4)) => Type u_3) (Sigma.mk (β := fun (x : PUnit.{1}) => Type (max u_1 u_4)) PUnit.unit ((x : q6 (q13.run (q20.run (q66.run (q97.run (q145.run
                                                            (q148.run (q177.run (q181.run (q201.run i)))))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) x)) (q2 (q13.run (q20.run (q66.run
                                                            (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))))))) (q178 (q181.run (q201.run i)) (q182 (q201.run i)))) (Sigma.mk (β := fun (x : q6 (q13.run (q20.run (q66.run
                                                            (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) x) (q21
                                                            (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i))) (cast (itransport._proof_1.{u_4} (Sigma.mk (β := fun
                                                            (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_4) × Type u_4 // Eq.{u_4 + 2} (α := Type u_4) ρ.1.2 ρ.2 }) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_4) => Type u_4)
                                                            (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type u_4) PUnit.unit (q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run
                                                            (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i))))) (q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21
                                                            (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))), q67 (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))) (q182
                                                            (q201.run i))⟩ (q202 i))) (q202 i)))).2) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type (max u_2 u_4)) × Type u_3) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type
                                                            (max u_2 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_2 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3))) => ρ.fst (β := fun
                                                            (ρ : (_ : (_ : PUnit.{1}) × Type (max u_2 u_4)) × Type u_3) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type
                                                            (max u_2 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3)).fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3).snd (β := fun
                                                            (x : PUnit.{1}) => Type (max u_2 u_4))) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type (max u_2 u_4)) × Type u_3) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type
                                                            (max u_2 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_2 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3)) (Sigma.mk (β := fun
                                                            (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3) (Sigma.mk (β := fun (x : PUnit.{1}) => Type (max u_2 u_4)) PUnit.unit ((j : q4 (q13.run (q20.run (q66.run (q97.run (q145.run
                                                            (q148.run (q177.run (q181.run (q201.run i)))))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run
                                                            (q148.run (q177.run (q181.run (q201.run i))))))) j))) (q2 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))))))) (q98 (q145.run
                                                            (q148.run (q177.run (q181.run (q201.run i))))))) (Sigma.mk (β := fun (j : q4 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) =>
                                                            q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) j))
                                                            (q182 (q201.run i)) (cast (itransport._proof_1.{u_4} (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_4) × Type u_4 // Eq.{u_4 + 2} (α := Type u_4) ρ.1.2 ρ.2 }) =>
                                                            ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_4) => Type u_4) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type u_4) PUnit.unit (q14 (q20.run (q66.run (q97.run (q145.run
                                                            (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i))))) (q14 (q20.run (q66.run
                                                            (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))), q146
                                                            (q148.run (q177.run (q181.run (q201.run i)))) (q182 (q201.run i))⟩ (q202 i))) (q202 i))) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type (max u_2 u_4)) × Type u_3) × (ρ.fst (β := fun
                                                            (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_2 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) =>
                                                            Type u_3))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type (max u_2 u_4)) × Type u_3) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3).snd (β := fun
                                                            (x : PUnit.{1}) => Type (max u_2 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3)).fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) =>
                                                            Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_2 u_4))).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type (max u_2 u_4)) × Type u_3) × (ρ.fst (β := fun
                                                            (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_2 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) =>
                                                            Type u_3))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type (max u_2 u_4)) × Type u_3) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3).snd (β := fun
                                                            (x : PUnit.{1}) => Type (max u_2 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3)).fst (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) =>
                                                            Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_2 u_4))) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type (max u_2 u_4)) × Type u_3) => ρ.fst (β := fun
                                                            (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3).snd (β := fun (x : PUnit.{1}) => Type (max u_2 u_4)) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) =>
                                                            Type u_3)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type (max u_2 u_4)) => Type u_3) (Sigma.mk (β := fun (x : PUnit.{1}) => Type (max u_2 u_4)) PUnit.unit ((j : q4 (q13.run
                                                            (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run
                                                            (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) j))) (q2 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run
                                                            (q181.run (q201.run i))))))))))) (q98 (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (Sigma.mk (β := fun (j : q4 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run
                                                            (q177.run (q181.run (q201.run i)))))))))) => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run
                                                            (q177.run (q181.run (q201.run i))))))) j)) (q182 (q201.run i)) (cast (itransport._proof_1.{u_4} (Sigma.mk (β := fun
                                                            (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type u_4) × Type u_4 // Eq.{u_4 + 2} (α := Type u_4) ρ.1.2 ρ.2 }) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_4) => Type u_4)
                                                            (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type u_4) PUnit.unit (q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run
                                                            (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i))))) (q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21
                                                            (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))), q146 (q148.run (q177.run (q181.run (q201.run i)))) (q182 (q201.run i))⟩
                                                            (q202 i))) (q202 i)))).2)) := (fun (q199 : Obj.El q200) (q201 : Reidx q181.stage) (q202 : (i : ShelfModel.Sample) → q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run
        (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))) (q203 : Rep q201.stage q199 q202) => let q204 := (IsInternal.pair q25 q184 q199 :);
        have q205 := (@Transfer.tr_std q201.stage (Type (u_4 + 1)) (Type u_4) :); have q217 := (fun (q206 : Obj.El I) (q207 : Reidx q201.stage) (q208 : (i : ShelfModel.Sample) → q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run
        (q177.run (q181.run (q201.run (q207.run i))))))))))) (q209 : Rep q207.stage q206 q208) => have q210 := (@Transfer.tr_std q207.stage (Type (u_4 + 1)) (Type u_4) :); have q211 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run (q207.run i))))))))))) (@Transfer.Prog.models_empty q207.stage) (@Rep.reidx _ q8 _ I _
        (@Rep.reidx _ q8 _ I _ q185 q201) q207) :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) _ q10 _ (fun i => Type u_4) q211 q210 :); have q213 := (Rep.reidx
        (@Rep.reidx _ q16 _ D _ (@Rep.reidx _ q16 _ D _ (@Rep.reidx _ q16 _ D _ q159 q177) q181) q201) q207 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ D _ (fun i => q14 (q20.run (q66.run (q97.run (q145.run
        (q148.run (q177.run (q181.run (q201.run (q207.run i)))))))))) q212 q213 :); have q215 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q206 _ q208 q214 q209 :); (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q10 D q206) _ q215 :) :); have q218 := (opack_rep _ _ (ieval D) _ _ (fun i x => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) x)
        (@Rep.reidx _ q8 _ I _ q185 q201) q205 q217 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))))))
        (@Transfer.Prog.models_empty q201.stage) (@Rep.reidx _ q8 _ I _ q185 q201) :); have q220 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u_4) (Arr I q43) _ q44 _ (fun i x => q14 (q20.run (q66.run (q97.run (q145.run (q148.run
        (q177.run (q181.run (q201.run i)))))))) x) q219 q218 :); have q221 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q220 :); have q222 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_4)) (GermKit.U.standard (Type
        (max u_1 u_4))) _ q168 _ (fun i => (x : q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run
        (q201.run i)))))))) x) (@Transfer.Prog.models_empty q201.stage) q221 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ T _ (fun i => q2 (q13.run (q20.run (q66.run (q97.run (q145.run
        (q148.run (q177.run (q181.run (q201.run i)))))))))) q222 (Rep.reidx (Rep.reidx q223 q181) q201) :); have q225 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q13.run (q20.run
        (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) (@Transfer.Prog.models_empty q201.stage) (@Rep.reidx _ _ _ J _ q190 q201) :); have q226 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_4 u_1))
        (GermKit.U.standard (Type (max u_4 u_1))) _ q168 _ (fun i => (x : q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run
        (q181.run (q201.run i)))))))) x) (@Transfer.Prog.models_empty q201.stage) q221 :); have q227 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ T _ (fun i => q2 (q13.run (q20.run (q66.run (q97.run
        (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) q226 (Rep.reidx (Rep.reidx q223 q181) q201) :); have q228 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q227 :); have q229 := (Transfer.Prog.models_push _
        (fun ρ => Type (max (max u_1 u_3) u_4)) (GermKit.U.standard (Type (max (max u_1 u_3) u_4))) _ q172 _ (fun i => (x : q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) × q14 (q20.run
        (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) x → q2 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) q225 q228 :);
        have q230 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J q172) _ q176 _ (fun i => q178 (q181.run (q201.run i))) q229 (@Rep.reidx _ _ _ q176 _ (@Rep.reidx _ _ _ q176 q178 q179 q181) q201) :);
        have q231 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q180 _ (fun i => q182 (q201.run i)) q230 (@Rep.reidx _ J _ q180 q182 q183 q201) :); have q232 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 J q172 q176 q180) _ q231 :); have q233 := (@Transfer.Prog.models_push q201.stage ((_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) (fun ρ => ρ.1.2 → ρ.2) (Arr q168 T) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type (max u_1 u_4)) (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u_1 u_4)) (GermKit.U.standard (Type (max u_1 u_4))) Transfer.Prog.empty q168) T)
        (ieval q176 q180) (fun i => ⟨⟨PUnit.unit, (x : q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run
        (q201.run i)))))))) x⟩, q2 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))⟩) (fun i => q178 (q181.run (q201.run i)) (q182 (q201.run i))) q224 q232 :);
        let q236 := (itransport q200 q234 q235 q199 :); have q237 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run
        (q201.run i)))))))))) q225 (@Rep.reidx _ q8 _ I _ q185 q201) :); have q238 := (Rep.reidx (Rep.reidx (Rep.reidx q193 q177) q181) q201 :); have q239 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ r _ (fun i => q21
        (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) q237 q238 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q180 _ (fun i => q182 (q201.run i)) q239 (Rep.reidx q183 q201) :);
        have q241 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I r q180) _ q240 :); have q242 := (@Transfer.Prog.models_push q201.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Type u_4)) (fun ρ => ρ.1.2) I (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Type u_4) (Arr I q43) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q8 Transfer.Prog.empty I) q44) q184 (fun i => ⟨⟨PUnit.unit, q6 (q13.run (q20.run (q66.run (q97.run (q145.run
        (q148.run (q177.run (q181.run (q201.run i)))))))))⟩, fun x => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) x⟩) (fun i => q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run
        (q201.run i))))))) (q182 (q201.run i))) q220 q241 :); have q245 := (fun (q243 : ShelfModel.Sample) => q67 (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run q243)))))) (q182 (q201.run q243)) :);
        have q246 := (Transfer.Prog.models_push _ (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) _ q10 _ (fun i => Type u_4) q219 q205 :); have q247 := (Rep.reidx (@Rep.reidx _ q16 _ D _
        (@Rep.reidx _ q16 _ D _ q159 q177) q181) q201 :); have q248 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ D _ (fun i => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run
        (q201.run i))))))))) q246 q247 :); have q249 := (@Transfer.Prog.models_push q201.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) (fun ρ => ρ.1.2 → ρ.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u_1) q8 Transfer.Prog.empty I) q10) D) q184 (fun i => ⟨⟨⟨PUnit.unit, q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))⟩, Type u_4⟩, q14 (q20.run (q66.run (q97.run (q145.run
        (q148.run (q177.run (q181.run (q201.run i))))))))⟩) (fun i => q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i))) q248 q241 :); have q250 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q10 D q184) _ q249 :); have q251 := (Transfer.Prog.models_push _ (fun ρ => Type u_4) q10 _ q200 _ (fun i => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run
        (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))) (@Transfer.Prog.models_empty q201.stage) q250 :); have q252 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q43 q44 q184) _
        (@Transfer.Prog.models_push _ _ _ I _ q184 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q44 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q43 _ _ q219 q205) q218) q241) :); have q253 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_4) q10 _ q234 _ (fun i => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182
        (q201.run i)))) q251 q252 :); have q255 := (@Transfer.Prog.models_assumeProof q201.stage ((_ : (_ : PUnit.{1}) × Type u_4) × Type u_4) (fun ρ => ρ.1.2 = ρ.2) (q200 = q234) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_4) (fun ρ =>
        Type u_4) q10 q254 q234) q235 (fun i => ⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182
        (q201.run i)))⟩, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))⟩) q245 q253 :);
        have q256 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q200 _ q199 _ q202 q255 q203 :); have q257 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ q235 q199) _ q256 :);
        have q258 := (@Transfer.Prog.models_push q201.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Type u_4)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q234 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Type u_4)) (fun ρ =>
        ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Type u_4) (Arr I q43) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q8 Transfer.Prog.empty I) q44) q184) q236 (fun i => ⟨⟨⟨PUnit.unit, q6 (q13.run
        (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))⟩, fun x => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) x⟩, q21 (q66.run (q97.run (q145.run
        (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i))⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run
        (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))⟩, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run
        (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))⟩, q67 (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))) (q182 (q201.run i))⟩, q202 i⟩) (q202 i)) q242 q257 :);
        have q259 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.mk._proof_1 I q44 q184 q236) _ q258 :); have q260 := (@Transfer.Prog.models_push q201.stage ((ρ : (_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) × (ρ.1.2 → ρ.2))
        (fun ρ => ρ.1.1.2) q168 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u_1 u_4)) × Type u_3) (fun ρ => ρ.1.2 → ρ.2) (Arr q168 T) (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max u_1 u_4)) (fun ρ => Type u_3)
        (GermKit.U.standard (Type u_3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u_1 u_4)) (GermKit.U.standard (Type (max u_1 u_4))) Transfer.Prog.empty q168) T) (ieval q176 q180)) q204 (fun i => ⟨⟨⟨PUnit.unit, (x : q6 (q13.run
        (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) x⟩, q2 (q13.run (q20.run (q66.run (q97.run
        (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))⟩, q178 (q181.run (q201.run i)) (q182 (q201.run i))⟩) (fun i => ⟨q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)), cast
        (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182
        (q201.run i)))⟩, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))⟩, q67 (q97.run
        (q145.run (q148.run (q177.run (q181.run (q201.run i)))))) (q182 (q201.run i))⟩, q202 i⟩) (q202 i)⟩) q233 q259 :); have q261 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q168 T (ieval q176 q180) q204) _ q260 :);
        have q262 := (@ieval._proof_1 q93 T t (IsInternal.pair g q180 q199) :); have q278 := (fun (q263 : Obj.El J) (q264 : Reidx q201.stage) (q265 : (i : ShelfModel.Sample) → q4 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run
        (q177.run (q181.run (q201.run (q264.run i))))))))))) (q266 : Rep q264.stage q263 q265) => have q267 := (@Transfer.tr_std q264.stage (Type (u_4 + 1)) (Type u_4) :); have q268 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run (q264.run i))))))))))) (@Transfer.Prog.models_empty q264.stage) (@Rep.reidx _ q8 _ I _
        (@Rep.reidx _ q8 _ I _ q185 q201) q264) :); have q269 := (Transfer.Prog.models_push _ (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1))) _ q10 _ (fun i => Type u_4) q268 q267 :);
        have q270 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ D _ (fun i => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run (q264.run i)))))))))) q269 (@Rep.reidx _ q16 _ D _ q247 q264) :);
        have q271 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run (q264.run i)))))))))))
        (@Transfer.Prog.models_empty q264.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q190 q201) q264) :); have q272 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q8 _ I _ (fun i => q6 (q13.run (q20.run (q66.run (q97.run
        (q145.run (q148.run (q177.run (q181.run (q201.run (q264.run i))))))))))) q271 (Rep.reidx (@Rep.reidx _ q8 _ I _ q185 q201) q264) :); have q273 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ r _ (fun i => q21 (q66.run
        (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run (q264.run i))))))))) q272 (@Rep.reidx _ q23 _ r _ q238 q264) :); have q274 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q263 _ q265 q273 q266 :);
        have q275 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I r q263) _ q274 :); have q276 := (@Transfer.Prog.models_push q264.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ =>
        ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type (u_4 + 1)) (fun ρ => ρ.1.2 → ρ.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type (u_4 + 1)) (GermKit.U.standard (Type (u_4 + 1)))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q8 Transfer.Prog.empty I) q10) D) (ieval r q263) (fun i => ⟨⟨⟨PUnit.unit, q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run
        (q264.run i))))))))))⟩, Type u_4⟩, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run (q264.run i)))))))))⟩) (fun i => q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run
        (q264.run i)))))))) (q265 i)) q270 q275 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 D (ieval r q263)) _ q276 :) :); have q279 := (opack_rep _ _ (fun j => ieval D (ieval r j)) _ _ (fun i j => q14 (q20.run (q66.run
        (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) j)) (@Rep.reidx _ _ _ J _ q190 q201) q205 q278 :);
        have q280 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u_4) q89 _ q90 _ (fun i j => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run
        (q177.run (q181.run (q201.run i))))))) j)) q225 q279 :); have q281 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q280 :); have q282 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_2 u_4)) (GermKit.U.standard (Type
        (max u_2 u_4))) _ q93 _ (fun i => (j : q4 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))))
        (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) j)) (@Transfer.Prog.models_empty q201.stage) q281 :); have q283 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard
        (Type u_3)) _ T _ (fun i => q2 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) q282 (Rep.reidx (Rep.reidx q223 q181) q201) :); have q285 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) (Arr q93 T) _ t _ (fun i => q98 (q145.run (q148.run (q177.run (q181.run (q201.run i)))))) q283 (Rep.reidx q284 q201) :); let q288 := (itransport q200 q286 q287 q199 :); have q291 := (fun (q289 : ShelfModel.Sample) =>
        q146 (q148.run (q177.run (q181.run (q201.run q289)))) (q182 (q201.run q289)) :); have q292 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q43 q90 q180) _ (@Transfer.Prog.models_push _ _ _ J _ q180 _ _
        (@Transfer.Prog.models_push _ _ _ q89 _ q90 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q43 _ _ q225 q205) q279) (Rep.reidx q183 q201)) :); have q293 := (Transfer.Prog.models_push _ (fun ρ => Type u_4) q10 _ q286 _ (fun i => q14
        (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))) q251 q292 :);
        have q294 := (@Transfer.Prog.models_assumeProof q201.stage ((_ : (_ : PUnit.{1}) × Type u_4) × Type u_4) (fun ρ => ρ.1.2 = ρ.2) (q200 = q286) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_4) (fun ρ => Type u_4) q10 q254 q286) q287
        (fun i => ⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))⟩, q14 (q20.run
        (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))⟩) q291 q293 :);
        have q295 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q200 _ q199 _ q202 q294 q203 :); have q296 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ q287 q199) _ q295 :); have q297 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) J _ q180 _ (fun i => q182 (q201.run i)) q280 (Rep.reidx q183 q201) :); have q298 := (@Transfer.Prog.models_push q201.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × (ρ.2 → Type u_4)) × ρ.1.2) (fun ρ =>
        ρ.1.2 ρ.2) q286 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_2) × (ρ.2 → Type u_4)) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => ρ.2 → Type u_4) q89 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) q90) q180) q288 (fun i => ⟨⟨⟨PUnit.unit, q4 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))⟩, fun j => q14 (q20.run
        (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) j)⟩, q182 (q201.run i)⟩) (fun i => cast (itransport._proof_1
        ⟨⟨⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))⟩, q14 (q20.run
        (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))⟩, q146 (q148.run (q177.run (q181.run
        (q201.run i)))) (q182 (q201.run i))⟩, q202 i⟩) (q202 i)) q297 q296 :); have q299 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.mk._proof_1 J q90 q180 q288) _ q298 :); have q300 := (@Transfer.Prog.models_push q201.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type (max u_2 u_4)) × Type u_3) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q93 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u_2 u_4)) × Type u_3) (fun ρ => ρ.1.2 → ρ.2) (Arr q93 T) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type (max u_2 u_4)) (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u_2 u_4)) (GermKit.U.standard (Type (max u_2 u_4))) Transfer.Prog.empty q93) T) t)
        (IsInternal.pair g q180 q199) (fun i => ⟨⟨⟨PUnit.unit, (j : q4 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))) × q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run
        (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) j)⟩, q2 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))))⟩, q98 (q145.run
        (q148.run (q177.run (q181.run (q201.run i)))))⟩) (fun i => ⟨q182 (q201.run i), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run
        (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))⟩, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run (q201.run i)))))))) (q21 (q66.run (q97.run (q145.run (q148.run
        (q177.run (q181.run (q201.run i))))))) (q182 (q201.run i)))⟩, q146 (q148.run (q177.run (q181.run (q201.run i)))) (q182 (q201.run i))⟩, q202 i⟩) (q202 i)⟩) q285 q299 :); (Transfer.tr_eq _ _ (ieval (ieval q176 q180) q204) (ieval t
        (IsInternal.pair g q180 q199)) _ _ q261 (Transfer.Prog.rep_read _ _ _ _ _ q262 _ q300) :) :); (@Transfer.tr_all q181.stage q200 (fun i => q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))) (q21 (q66.run
        (q97.run (q145.run (q148.run (q177.run (q181.run i)))))) (q182 i))) (fun k => ieval (ieval q176 q180) (IsInternal.pair q25 q184 k) = ieval t (IsInternal.pair g q180 k)) (fun i k => q178 (q181.run i) (q182 i) ⟨q21 (q66.run (q97.run
        (q145.run (q148.run (q177.run (q181.run i)))))) (q182 i), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run
        (q181.run i)))))) (q182 i))⟩, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i)))))) (q182 i))⟩, q67 (q97.run (q145.run (q148.run
        (q177.run (q181.run i))))) (q182 i)⟩, k⟩) k⟩ = q98 (q145.run (q148.run (q177.run (q181.run i)))) ⟨q182 i, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))) (q21
        (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i)))))) (q182 i))⟩, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run (q181.run i))))))
        (q182 i))⟩, q146 (q148.run (q177.run (q181.run i))) (q182 i)⟩, k⟩) k⟩) q198 q302 :) :); (Transfer.tr_all _ _ (fun j => ∀ (k : Obj.El (ieval D (ieval r j))), ieval (ieval q176 j) (IsInternal.pair q25 (ieval r j) k) = ieval t
        (IsInternal.pair g j k)) (fun i j => ∀ (k : q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run i)))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run i))))) j)), q178 i j ⟨q21 (q66.run (q97.run (q145.run (q148.run
        (q177.run i))))) j, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run i)))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run i))))) j)⟩, q14 (q20.run (q66.run (q97.run
        (q145.run (q148.run (q177.run i)))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run i))))) j)⟩, q67 (q97.run (q145.run (q148.run (q177.run i)))) j⟩, k⟩) k⟩ = q98 (q145.run (q148.run (q177.run i))) ⟨j, cast
        (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run (q148.run (q177.run i)))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run i))))) j)⟩, q14 (q20.run (q66.run (q97.run (q145.run (q148.run
        (q177.run i)))))) (q21 (q66.run (q97.run (q145.run (q148.run (q177.run i))))) j)⟩, q146 (q148.run (q177.run i)) j⟩, k⟩) k⟩) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q102 q145) q148) q177) q304 :) :);
        (@Transfer.tr_ex q148.stage (Arr J q172) (fun i => q4 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run i)))))) → (x : q6 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run i))))))) × q14 (q20.run (q66.run (q97.run
        (q145.run (q148.run i))))) x → q2 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run i))))))) (fun s => ∀ (j : Obj.El J) (k : Obj.El (ieval D (ieval r j))), ieval (ieval s j) (IsInternal.pair q25 (ieval r j) k) = ieval t
        (IsInternal.pair g j k)) (fun i s => ∀ (j : q4 (q13.run (q20.run (q66.run (q97.run (q145.run (q148.run i))))))) (k : q14 (q20.run (q66.run (q97.run (q145.run (q148.run i))))) (q21 (q66.run (q97.run (q145.run (q148.run i)))) j)), s j
        ⟨q21 (q66.run (q97.run (q145.run (q148.run i)))) j, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run (q148.run i))))) (q21 (q66.run (q97.run (q145.run (q148.run i)))) j)⟩, q14 (q20.run (q66.run
        (q97.run (q145.run (q148.run i))))) (q21 (q66.run (q97.run (q145.run (q148.run i)))) j)⟩, q67 (q97.run (q145.run (q148.run i))) j⟩, k⟩) k⟩ = q98 (q145.run (q148.run i)) ⟨j, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q14 (q20.run
        (q66.run (q97.run (q145.run (q148.run i))))) (q21 (q66.run (q97.run (q145.run (q148.run i)))) j)⟩, q14 (q20.run (q66.run (q97.run (q145.run (q148.run i))))) (q21 (q66.run (q97.run (q145.run (q148.run i)))) j)⟩, q146
        (q148.run i) j⟩, k⟩) k⟩) q175 q306 :) :); have q309 := (@Transfer.tr_all q145.stage T (fun i => q2 (q13.run (q20.run (q66.run (q97.run (q145.run i)))))) (fun x => ∃ s, ∀ (j : Obj.El J) (k : Obj.El (ieval D (ieval r j))), ieval
        (ieval s j) (IsInternal.pair q25 (ieval r j) k) = ieval t (IsInternal.pair g j k)) (fun (i : ShelfModel.Sample) (x : q2 (q13.run (q20.run (q66.run (q97.run (q145.run i)))))) => ∃ (s : q4 (q13.run (q20.run (q66.run (q97.run
        (q145.run i))))) → (x : q6 (q13.run (q20.run (q66.run (q97.run (q145.run i)))))) × q14 (q20.run (q66.run (q97.run (q145.run i)))) x → q2 (q13.run (q20.run (q66.run (q97.run (q145.run i)))))), ∀ (j : q4 (q13.run (q20.run (q66.run
        (q97.run (q145.run i)))))) (k : q14 (q20.run (q66.run (q97.run (q145.run i)))) (q21 (q66.run (q97.run (q145.run i))) j)), s j ⟨q21 (q66.run (q97.run (q145.run i))) j, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q14 (q20.run (q66.run
        (q97.run (q145.run i)))) (q21 (q66.run (q97.run (q145.run i))) j)⟩, q14 (q20.run (q66.run (q97.run (q145.run i)))) (q21 (q66.run (q97.run (q145.run i))) j)⟩, q67 (q97.run (q145.run i)) j⟩, k⟩) k⟩ = q98 (q145.run i) ⟨j, cast
        (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q14 (q20.run (q66.run (q97.run (q145.run i)))) (q21 (q66.run (q97.run (q145.run i))) j)⟩, q14 (q20.run (q66.run (q97.run (q145.run i)))) (q21 (q66.run (q97.run
        (q145.run i))) j)⟩, q146 i j⟩, k⟩) k⟩) (@Rep.reidx _ _ _ T _ (@Rep.reidx _ _ _ T _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q20) q66) q97) q145) q308 :); have q312 := (fun (q310 : ShelfModel.Sample) => @q0 (q2 (q13.run (q20.run
        (q66.run (q97.run (q145.run q310)))))) _ _ _ _ (q67 (q97.run (q145.run q310))) (q98 (q145.run q310)) (q146 q310) :); (Transfer.doneBase q145.stage _ (Transfer.finish _ _ q309 q312) :) :);
        (Transfer.dischargeProof _ _ _ q101 _ q144 q314 :) :); (Transfer.discharge _ _ (Arr q93 T) _ _ q96 q315 :) :); (Transfer.dischargeProof _ _ _ q26 _ q65 q316 :) :); (Transfer.discharge _ _ q23 _ _ q19 q317 :) :);
        (Transfer.discharge _ _ q16 _ _ q12 q318 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q319 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1))
        (Type u_2)) q321 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_3 + 1)) (Type u_3)) q323 :)
      exact Transfer.doneClose _ _ q325); clear I J T r D g t; intro T J I D r capture t capture); intro x
  classical
  refine ⟨fun j p => if e : p.1 = r j then t ⟨j, e ▸ p.2⟩ else x, ?_⟩
  intro j k
  simp

variable {I : Obj} {α : I → Type v} {S : Space} [∀ i, Law (α i) S]
    {U : RSpace} [∀ i, RLaw (α i) U]

theorem Minted.maker (T : Obj.{3}) (ne : Nonempty T)
    (get : ∀ i, T → α i)
    (base : ∀ i (x : α i), Richly (fun _ : Probe.solo => x))
    (rich : ∀ {J : Obj.{3}} (r : J → I), IsInternal r → ∀ t : J → T, IsInternal t →
      Richly (fun j => get (r j) (t j)))
    (lift : ∀ {J : Obj.{3}} (r : J → I) (x : ∀ j, α (r j)),
      IsInternal r → Richly x → ∃ t : J → T, IsInternal t ∧ x = fun j => get (r j) (t j)) :
    Minted α := by
  refine ⟨⟨T,ne,get,fun r t hr => rich r hr t,?_⟩,lift⟩
  intro i x
  obtain ⟨t,_,e⟩ := lift (fun _ => i) _ (by (set_option backward.isDefEq.respectTransparency false in
                                             let q7 := Probe.solo.obj
                                             have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q33 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2
                                               (q4.run i)) (q6 : Rep q4.stage i q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q7 _ (fun i => PUnit.{4})
                                               (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage (Type 3) (PUnit.{4})) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
                                               (fun i => q2 (q4.run i)) q8 (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q27 := (fun (q11 : Obj.El (Arr q7 I)) (q12 : Reidx q4.stage)
                                               (q13 : (i : ShelfModel.Sample) → PUnit.{4} → q2 (q4.run (q12.run i))) (q14 : Rep q12.stage q11 q13) => have q25 := (fun (q15 : Obj.El q7) (q16 : Reidx q12.stage)
                                               (q17 : ShelfModel.Sample → PUnit.{4}) (q18 : Rep q16.stage q15 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q7 _ (fun i => PUnit.{4})
                                               (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage (Type 3) (PUnit.{4})) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
                                               (fun i => q2 (q4.run (q12.run (q16.run i)))) q19 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q7 I) _ q11 _
                                               (fun i => q13 (q16.run i)) q20 (Rep.reidx q14 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ q15 _ q17 q21 q18 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
                                               (@ieval._proof_1 q7 I q11 q15) _ q22 :); (Transfer.tr_eq _ _ _ (ieval q11 q15) _ _ (Rep.reidx (Rep.reidx q6 q12) q16) q23 :) :); (@Transfer.tr_all q12.stage q7 (fun i => PUnit.{4}) (fun i_1 =>
                                               i = ieval q11 i_1) (fun i i_1 => q5 (q12.run i) = q13 i i_1) (@Transfer.tr_std q12.stage (Type 3) (PUnit.{4})) q25 :) :); have q28 := (@Transfer.tr_ex q4.stage (Arr q7 I) (fun i =>
                                               PUnit.{4} → q2 (q4.run i)) (fun g => ∀ (i_1 : Obj.El q7), i = ieval g i_1) (fun i g => ∀ (i_1 : PUnit.{4}), q5 i = g i_1) q10 q27 :); have q31 := (fun (q29 : ShelfModel.Sample) =>
                                               @AutoInt.solve (PUnit.{4}) (q2 (q4.run q29)) (fun i => q5 q29) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q28 q31) :) :); (Transfer.discharge _ _ _ _ _ q3 q33 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q34 :)
                                             exact AutoInt.of_spec (Transfer.doneClose _ _ q36))) (base i x)
  exact ⟨_,(congrFun e (std .unit)).symm⟩

private theorem tupAux {I : Probe} {α : I → Type v} [∀ i, Law (α i) S] [∀ i, RLaw (α i) U]
    {D : I → Obj.{0}} [∀ i, Testable (D i)] (a : Minted α) (l : Legal D)
    (base : ∀ i (J : Obj.{3}) (x : J → α i), Petit x → Richly x) :
    Minted (fun i => {x : D i → α i // Legal x}) := by
  obtain ⟨a⟩ := a
  have d := l.internal
  refine Minted.maker (Extend D ⟶ᵢ a.T) ⟨iconst _ a.ne.some⟩
    (fun i t => ⟨fun k => a.get i (t (d.pair i k)), ?_⟩) ?_ ?_ ?_
  · have : IsInternal (fun k => d.pair i k) := d.pair_internal (by (set_option backward.isDefEq.respectTransparency false in
                                                                    exact @isInternal_const (D i) I.obj i)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                 exact IsInternal.boxed (@IsInternal.id (D i))))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     exact fun (q1 : Probe) => have q9 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El (D i)) (q5 : Plot q4) => have q6 := (@TokenRack.legal_get I.obj α S qi1 U qi2 a.toTokenRack q2 :);
       have q7 := (Plot.app q6 (@legal_auto _ _ _ (instAllLegalEl I.obj) i q2) :); have q8 := (Plot.app (@legal_ieval_const (Extend D) a.T t q2) (Plot.app (IsInternal.legal this q2) q5) :); (Plot.app q7 q8 :) :);
       (@plot_fun q1 (fun i_1 => Obj.El (D i)) (fun i_1 x => α i) (internalSpace Dyn) S (fun i_1 => instLawElInternalSpaceDyn (D i)) (fun i_1 x => qi1 i) (fun i_1 k => a.get i (ieval t (IsInternal.pair d i k))) q9 :))
  · rintro i ⟨x,lx⟩
    apply Richly.subtype
    apply Richly.tuple (by (set_option backward.isDefEq.respectTransparency false in
                            have q1 := @Scale.instSmallFixedOfFinite ⊥ _ (@Finite.of_fintype (PUnit.{4}) PUnit.fintype)
                            have q10 := fun (q2 : Probe) => have q8 := (fun (q3 : Probe) (q4 : Obj.El (Arr q3.obj q2.obj)) (q5 : Obj.El q3.obj → Obj.El Probe.solo.obj) (q6 : Plot q5) => @legal_auto _ _ _ (instAllLegalEl
                              (GermKit.U.standard Type)) (D i) q3 :); (@plot_fun q2 (fun i => Obj.El Probe.solo.obj) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn Probe.solo.obj) (fun i x =>
                                                                         instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i_1 i_2 => D i) q8 :)
                            exact @Legal.petit _ _ _ _ _ (@Scale.instTestableOfSmallBot _ q1) q10))
    intro J _ _ k _
    exact base _ _ _ (by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 _ _ _ _ qi2
                          have q5 := fun (q1 : Obj.El J) (q2 : Obj.El J) (q3 : k q1 ≍ k q2) => @Eq.ndrec (Obj.El (D i)) (k q1) (fun a' => x (k q1) ≍ x a') (@HEq.refl (α i) (x (k q1))) (k q2) (eq_of_heq q3)
                          have q6 := RichMeta.Knot.plug (OnKernel.all q5) (Petit.knotted qi2)
                          have q15 := fun (q7 : Probe) => have q13 := (fun (q8 : Probe) (q9 : Obj.El (Arr q8.obj q7.obj)) (q10 : Obj.El q8.obj → Obj.El J) (q11 : Plot q10) => Plot.app (lx q8) (Plot.app (Petit.legal qi2 q8) q11) :);
                            (@plot_fun q7 (fun i => Obj.El J) (fun i_1 x => α i) (internalSpace Dyn) S (fun i => instLawElInternalSpaceDyn J) (fun i_1 x => qi1 i) (fun i i_1 => x (k i_1)) q13 :)
                          exact Petit.of_knotted q6 q15))
  · have pair_int (J : Obj.{3}) (r : J → _) := @IsInternal.pair_internal _ _ d J r
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     have q62 := fun {q1 : Obj} (q2 : Obj.El q1 → Obj.El I.obj) (q3 : IsInternal q2) (q4 : Obj.El q1 → Obj.El (Arr (Extend D) a.T)) (q5 : IsInternal q4) => have q10 := (fun (q6 : Obj.El q1) (q7 : Obj.El q1) (q8 : q2 q6 ≍ q2 q7) => @Eq.ndrec
       (Obj.El I.obj) (q2 q6) (fun a' => D (q2 q6) ≍ D a') (@HEq.refl Obj (D (q2 q6))) (q2 q7) (eq_of_heq q8) :); have q12 := (@Boxed.petit _ _ (fun (q11 : Obj.El q1) => Probe.test I) _ (IsInternal.boxed q3)
       (@Knotted.const q1 Obj I.obj) :); have q13 := (RichMeta.Knot.plug (OnKernel.all q10) (Petit.knotted q12) :); have q22 := (fun (q14 : Probe) => have q20 := (fun (q15 : Probe) (q16 : Obj.El (Arr q15.obj q14.obj))
       (q17 : Obj.El q15.obj → Obj.El q1) (q18 : Plot q17) => Plot.app (l q15) (Plot.app (IsInternal.legal q3 q15) q18) :); (@plot_fun q14 (fun i => Obj.El q1) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
       instLawElInternalSpaceDyn q1) (fun i x => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i i_1 => D (q2 i_1)) q20 :) :); have q45 := (fun (q23 : Obj) (q24 : Obj.El q23 → Obj.El q1) (q25 : IsInternal q24)
       (q26 : (j : Obj.El q23) → Obj.El (D (q2 (q24 j)))) (q27 : Petit q26) => have q30 := (fun (q28 : Obj.El q23) => @ieval._proof_1 (Extend D) a.T (q4 (q24 q28)) (IsInternal.pair d (q2 (q24 q28)) (q26 q28)) :); have q35 := (fun
       (q31 : Obj.El q23) (q32 : Obj.El q23) (q33 : q2 (q24 q31) ≍ q2 (q24 q32)) => @Eq.ndrec (Obj.El I.obj) (q2 (q24 q31)) (fun a' => D (q2 (q24 q31)) ≍ D a') (@HEq.refl Obj (D (q2 (q24 q31)))) (q2 (q24 q32)) (eq_of_heq q33) :);
       have q37 := (@Boxed.petit _ _ (fun (q36 : Obj.El q23) => Probe.test I) _ (IsInternal.boxed (IsInternal.comp q3 q25)) (@Knotted.const q23 Obj I.obj) :); have q38 := (RichMeta.Knot.plug (OnKernel.all q35) (Petit.knotted q37) :);
       have q39 := (pair_int _ _ (IsInternal.comp q3 q25) (Petit.boxed q27 q38) :); have q40 := (@isInternal_const q23 (fixed (Option ((_ : (_ : PUnit.{1}) × Type 3) × Type 3))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ =>
       Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty (Extend D)) a.T) :); have q41 := (RichMeta.internal_push _ (fun ρ => ρ.1.2 → ρ.2) q40
       (IsInternal.boxed (IsInternal.comp q5 q25)) :); have q42 := (RichMeta.internal_push _ (fun ρ => ρ.1.1.2) q41 (IsInternal.boxed q39) :); have q43 := (@Boxed.internal _ _ (fun i => ieval (q4 (q24 i)) (IsInternal.pair d (q2 (q24 i))
       (q26 i))) (@RichMeta.boxed_read _ _ _ _ _ _ q30 q42) :); (TokenRack.rich _ _ _ (IsInternal.comp q3 q25) q43 :) :); have q46 := (@Richly.tuple _ _ (fun i k => α (q2 i)) S (fun i k => qi1 (q2 i)) U (fun i k => qi2 (q2 i)) (fun i k =>
       a.get (q2 i) (ieval (q4 i) (IsInternal.pair d (q2 i) k))) (Petit.of_knotted q13 q22) q45 :); have q60 := (fun (q47 : Obj.El q1) => have q55 := (IsInternal.pair_internal d (@isInternal_const (D (q2 q47)) I.obj (q2 q47))
       (IsInternal.boxed (@IsInternal.id (D (q2 q47)))) :); (fun (q48 : Probe) => have q57 := (fun (q49 : Probe) (q50 : Obj.El (Arr q49.obj q48.obj)) (q51 : Obj.El q49.obj → Obj.El (D (q2 q47))) (q52 : Plot q51) =>
       have q53 := (@TokenRack.legal_get I.obj α S qi1 U qi2 a.toTokenRack q49 :); have q54 := (@legal_auto _ _ _ (instAllLegalEl I.obj) (q2 q47) q49 :); have q56 := (Plot.app (@legal_ieval_const (Extend D) a.T (q4 q47) q49) (Plot.app
       (IsInternal.legal q55 q49) q52) :); (Plot.app (Plot.app q53 q54) q56 :) :); (@plot_fun q48 (fun i => Obj.El (D (q2 q47))) (fun i x => α (q2 q47)) (internalSpace Dyn) S (fun i => instLawElInternalSpaceDyn (D (q2 q47))) (fun i x => qi1
       (q2 q47)) (fun i k => a.get (q2 q47) (ieval (q4 q47) (IsInternal.pair d (q2 q47) k))) q57 :) :) :); (@Richly.subtype _ _ _ _ _ _ (fun i x => Legal x) _ q46 q60 :)
     exact @q62)
  · intro J r x hr hx
    obtain ⟨r,rfl⟩ := hr
    have g : IsInternal (fun j => D (r j)) := by (set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 J I.obj r) (@RichMeta.internal_push J _ _ _ _ _ (@isInternal_const J _ _) (@IsInternal.boxed J J _ (@IsInternal.id J)))
                                                  exact IsInternal.comp d (@Boxed.internal _ _ (ieval r) q1))
    have hk : Petit g.slot := by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1
                                  let q2 := Extend fun j => D (ieval r j)
                                  have q7 := fun (q3 : Obj.El q2) (q4 : Obj.El q2) (q5 : ieval r (index q3) ≍ ieval r (index q4)) => @Eq.ndrec (Obj.El I.obj) (ieval r (index q3)) (fun a' => D (ieval r (index q3)) ≍ D a') (@HEq.refl Obj (D
                                    (ieval r (index q3)))) (ieval r (index q4)) (eq_of_heq q5)
                                  have q10 := fun (q9 : Obj.El q2) => @ieval._proof_1 J I.obj r (index q9)
                                  have q11 := @RichMeta.boxed_read _ _ _ _ _ _ q10 (@RichMeta.internal_push q2 _ _ _ _ _ (@isInternal_const q2 _ _) (@IsInternal.boxed q2 J _ (@IsInternal.index_internal J _ g)))
                                  have q12 := @Boxed.petit _ _ (fun (q8 : Obj.El q2) => Probe.test I) (fun i => ieval r (index i)) q11 (@Knotted.const q2 Obj I.obj)
                                  have q13 := RichMeta.Knot.plug (OnKernel.all q7) (Petit.knotted q12)
                                  have q14 := @Boxed.knotted _ _ (fun (q1 : Obj.El q2) => qi1 (ieval r (index q1))) _ (IsInternal.boxed_slot g) q13
                                  have q16 := fun (q15 : Probe) => Boxed.legal (IsInternal.boxed_slot g) q15
                                  exact Petit.of_knotted q14 q16)
    have hh := (hx.subtype_val.pull _ g.index_internal).eval hk
    obtain ⟨t,⟨t,rfl⟩,e⟩ := a.lift _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := fun (q1 : Obj.El (Extend fun j => D (ieval r j))) => @ieval._proof_1 J I.obj r (index q1)
                                            have q3 := @RichMeta.boxed_read _ _ _ _ _ _ q2 (@RichMeta.internal_push _ _ _ _ _ _ (@isInternal_const _ _ _) (@IsInternal.boxed _ J _ (@IsInternal.index_internal J _ g)))
                                            exact @Boxed.internal _ _ (fun i => ieval r (index i)) q3)) hh
    obtain ⟨s,es⟩ := route d r g t a.ne.some
    refine ⟨s,by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2 _
                  have q1 := @RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 J (Arr (Extend D) a.T) s) (@RichMeta.internal_push J _ _ _ _ _ (@isInternal_const J _ _) (@IsInternal.boxed J J _ (@IsInternal.id J)))
                  exact @Boxed.internal _ _ (ieval s) q1),funext fun j => Subtype.ext (funext fun k => ?_)⟩
    dsimp only
    rw [es]
    have u := (g.forall_slot
      (fun j k => (x j).1 k = a.get (r j) (t (g.pair j k))))
    exact u.mpr (fun p => by rw [g.pair_slot]; exact congrFun e p) j k

/-- Minting legal tuples. The token is now a function-token (see tupAux
where we tag the position by the family index). Here's why we can encode
even an enormous rich family of tuples at once: tuple arity is testable,
so the universal tuple-index used in flattening is petit; thus flattening
gives a rich family. Encode by hypothesis; re-package into function-tokens. -/
theorem Minted.tuples [Testable I]
    (a : Minted α) (D : I → Obj.{0}) [∀ i, Testable (D i)] (l : Legal D)
    (base : ∀ i (J : Obj.{3}) (x : J → α i), Petit x → Richly x) :
    Minted (fun i => {x : D i → α i // Legal x}) :=
  Minted.of_probe fun _ r => tupAux (D := fun j => D (r j)) (a.pull (hf := by (set_option backward.isDefEq.respectTransparency false in
                                                                    rename_i qi1
                                                                    have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 qi1.obj q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q42 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) =>
                                                                      have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                      ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage r q10) =>
                                                                      have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                                                      (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q9.run i)) q12
                                                                      (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : Obj.El (Arr qi1.obj I)) (q16 : Reidx q9.stage)
                                                                      (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) => have q32 := (fun (q19 : Obj.El qi1.obj)
                                                                      (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _
                                                                      (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
                                                                      (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q9.run (q16.run
                                                                      (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr qi1.obj I) _ r _ (fun i =>
                                                                      q10 (q16.run (q20.run i))) q24 (Rep.reidx (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qi1.obj _ q19 _ q21 q25 q22 :);
                                                                      have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qi1.obj I r q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                                                      (Arr qi1.obj I) _ q15 _ (fun i => q17 (q20.run i)) q24 (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      ρ.1.1.2) qi1.obj _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qi1.obj I q15 q19) _ q29 :); (Transfer.tr_eq _ _ (ieval r q19)
                                                                      (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval r i = ieval q15 i) (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx
                                                                      (Rep.reidx q3 q9) q16) q32 :) :); have q35 := (@Transfer.tr_ex q9.stage (Arr qi1.obj I) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g =>
                                                                      ∀ (i : Obj.El qi1.obj), ieval r i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :); have q38 := (fun (q36 : ShelfModel.Sample) =>
                                                                      @AutoInt.solve (q2 (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _
                                                                      (Arr qi1.obj I) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q42 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q44 :)
                                                                    exact AutoInt.of_spec (Transfer.doneClose _ _ q46))) r) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                 rename_i qi1
                                                                                                                                 exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj))
                                                                                                                                   (q4 : Obj.El q2.obj → Obj.El qi1.obj) (q5 : Plot q4) => Plot.app (l q2) (Plot.app
                                                                                                                                   (@legal_ieval_const qi1.obj I r q2) q5) :);
                                                                                                                                   (@plot_fun q1 (fun i => Obj.El qi1.obj) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                                                                                      instLawElInternalSpaceDyn qi1.obj) (fun i x => instLawElInternalSpaceDyn (GermKit.U.standard Type))
                                                                                                                                      (fun i j => D (ieval r j)) q7 :)))
    (fun j => base (r j))

end OAI.NumberTheory.RankCircuits.NSA
