-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Shield.Stencil

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

/-- A monotone, 1-Lipschitz target depth as a function of deck index. -/
structure Profile (m : ℕˢ) where
  target : Line (fixed ℕ)
  bound (i) : target i ≤ m
  slope (i j) : target i ≤ target j + (i - j)

namespace Profile
variable {m : ℕˢ}

private lemma squeeze_std {L : Type} [Finite L] (m : ℕ) (index lo hi : L → ℕ)
    (slope : ∀ i j, lo i ≤ hi j + (index i - index j))
    (bound : ∀ i, lo i ≤ m) :
    ∃ p : ℕ → ℕ, (∀ k, p k ≤ m) ∧ (∀ i j, p i ≤ p j + (i-j)) ∧
      ∀ i, lo i ≤ p (index i) ∧ p (index i) ≤ hi i := by
  let := Fintype.ofFinite L
  let p (k : ℕ) := Finset.univ.sup fun i => lo i - (index i - k)
  have le (k : ℕ) (i) : lo i - (index i - k) ≤ p k :=
    Finset.le_sup (f := fun i => lo i - (index i - k)) (Finset.mem_univ _)
  refine ⟨p,fun k => Finset.sup_le (fun i _ => by have := bound i; omega),
    fun i j => Finset.sup_le (fun l _ => by have := le j l; omega),
    fun i => ⟨by simpa using le (index i) i,
      Finset.sup_le (fun j _ => by have := slope j i; omega)⟩⟩

lemma squeeze {L : NSA.Obj.{0}} [HFinite L] (index lo hi : Line L)
    (slope : ∀ i j, lo i ≤ hi j + (index i - index j))
    (bound : ∀ i, lo i ≤ m) :
    ∃ p : Profile m, ∀ i, lo i ≤ p.target (index i) ∧ p.target (index i) ≤ hi i := by
  obtain ⟨p,b,s,h⟩ : ∃ p : Line (fixed ℕ), (∀ k, p k ≤ m) ∧
      (∀ i j, p i ≤ p j + (i-j)) ∧ ∀ i, lo i ≤ p (index i) ∧ p (index i) ≤ hi i := by
    have fin := (inferInstance : HFinite L)
    (suffices q0 : ∀ {L : Type}, Finite L → ∀ (lo hi index : L → ℕ), (∀ (i j : L), lo i ≤ hi j + (index i - index j)) → ∀ {m : ℕ}, (∀ (i : L), lo i ≤ m) → ∃ (p : ℕ → ℕ), (∀ (k : ℕ), p k ≤ m) ∧ (∀ (i j : ℕ), p i ≤ p j + (i - j)) ∧ ∀ (i : L), lo i ≤ p
       (index i) ∧ p (index i) ≤ hi i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q37 := Arr L (fixed ℕ)
        have q182 := fun (q1 : ShelfModel.Stage) => have q180 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 L q2) => have q4 := (Transfer.tr_fact (IsHFinite L) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ L _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q179 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ L _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q7
          (@Transfer.tr_std q5.stage Type ℕ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q178 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run i)) → ℕ)
          (q12 : Rep q10.stage lo q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ L _ (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
          (Rep.reidx q3 q5) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q13 (@Transfer.tr_std q10.stage Type ℕ) :); have q15 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q177 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q16.run i))) → ℕ) (q18 : Rep q16.stage hi q17) => have q19 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ L _ (fun i => q2 (q5.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q16) :); have q20 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q19 (@Transfer.tr_std q16.stage Type ℕ) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q176 := (fun
          (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q16.run (q22.run i)))) → ℕ) (q24 : Rep q22.stage index q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q16) q22 :);
          have q61 := (fun (q26 : NSA.Obj.El L) (q27 : Reidx q22.stage) (q28 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q16.run (q22.run (q27.run i)))))) (q29 : Rep q27.stage q26 q28) =>
          have q59 : (∀ (q30 : NSA.Obj.El L) (q31 : Reidx q27.stage) (q32 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q16.run (q22.run (q27.run (q31.run i))))))), Rep q31.stage (α := fun (i : ShelfModel.Sample) => q2 (q5.run (q10.run
            (q16.run (q22.run (q27.run (q31.run i))))))) q30 q32 → Transfer.Tr q31.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℕ) × ℕ) (fun (ρ : (_ : (_ : Unit) × ℕ) × ℕ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ).snd (β := fun
            (ρ : Unit) => ℕ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : Unit) × ℕ) (fun (ρ : (_ : Unit) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push Unit (fun (ρ : Unit) => ℕ) (fixed ℕ) Transfer.Prog.empty
            (ieval lo q26)) (ieval hi q30 + (ieval index q26 - ieval index q30)))) fun (i : ShelfModel.Sample) => LE.le (α := ℕ) (Sigma.snd (β := fun (ρ : Unit) => ℕ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun
            (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q11 (q16.run (q22.run (q27.run (q31.run i)))) (q28 (q31.run i)))) (q17 (q22.run (q27.run (q31.run i))) (q32 i) + (q23 (q27.run (q31.run i)) (q28
            (q31.run i)) - q23 (q27.run (q31.run i)) (q32 i))))) : ℕ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q11 (q16.run (q22.run (q27.run
            (q31.run i)))) (q28 (q31.run i)))) (q17 (q22.run (q27.run (q31.run i))) (q32 i) + (q23 (q27.run (q31.run i)) (q28 (q31.run i)) - q23 (q27.run (q31.run i)) (q32 i)))) : ℕ)) := (fun (q30 : NSA.Obj.El L) (q31 : Reidx q27.stage)
          (q32 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q16.run (q22.run (q27.run (q31.run i))))))) (q33 : Rep q31.stage q30 q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ L _ (fun i =>
          q2 (q5.run (q10.run (q16.run (q22.run (q27.run (q31.run i))))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ L _ (@Rep.reidx _ _ _ L _ q25 q27) q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q34 (@Transfer.tr_std q31.stage Type ℕ) :); have q36 := (Rep.reidx (@Rep.reidx _ _ _ lo _ (@Rep.reidx _ _ _ lo _ (@Rep.reidx _ _ _ lo q11 q12 q16) q22) q27) q31 :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ lo _ (fun i => q11 (q16.run (q22.run (q27.run (q31.run i))))) q35 q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) L _ q26 _ (fun i => q28
          (q31.run i)) q38 (@Rep.reidx _ L _ q26 q28 q29 q31) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 L (fixed ℕ) lo q26) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (ieval lo q26) _ (fun i => q11 (q16.run (q22.run (q27.run (q31.run i)))) (q28 (q31.run i))) (@Transfer.Prog.models_empty q31.stage) q40 :); let q42 := (ieval index q26 - ieval index q30 :);
          have q43 := (@instAddHy._proof_1 ℕ instAddNat (ieval hi q30) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ hi _ (fun i => q17 (q22.run (q27.run (q31.run i)))) q35 (@Rep.reidx _ _ _ hi _
          (@Rep.reidx _ _ _ hi _ (@Rep.reidx _ _ _ hi q17 q18 q22) q27) q31) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) L _ q30 _ q32 q44 q33 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 L
          (fixed ℕ) hi q30) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval hi q30) _ (fun i => q17 (q22.run (q27.run (q31.run i))) (q32 i)) (@Transfer.Prog.models_empty q31.stage) q46 :);
          have q48 := (@instSubHy._proof_1 ℕ instSubNat (ieval index q26) (ieval index q30) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ index _ (fun i => q23 (q27.run (q31.run i))) q35 (@Rep.reidx _ _ _ index _
          (@Rep.reidx _ _ _ index q23 q24 q27) q31) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) L _ q26 _ (fun i => q28 (q31.run i)) q49 (Rep.reidx q29 q31) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 L (fixed ℕ) index q26) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval index q26) _ (fun i => q23 (q27.run (q31.run i)) (q28 (q31.run i)))
          (@Transfer.Prog.models_empty q31.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) L _ q30 _ q32 q49 q33 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 L (fixed ℕ) index q30) _ q53 :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval index q30) _ (fun i => q23 (q27.run (q31.run i)) (q32 i)) q52 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i => q23
          (q27.run (q31.run i)) (q28 (q31.run i)) - q23 (q27.run (q31.run i)) (q32 i)) q47 (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q55) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval hi q30 + q42) _ (fun i =>
          q17 (q22.run (q27.run (q31.run i))) (q32 i) + (q23 (q27.run (q31.run i)) (q28 (q31.run i)) - q23 (q27.run (q31.run i)) (q32 i))) q41 (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q56) :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q57 :) :); (@Transfer.tr_all q27.stage L (fun i => q2 (q5.run (q10.run (q16.run (q22.run (q27.run i)))))) (fun j => ieval lo q26 ≤ ieval hi j + (ieval index q26 - ieval index j)) (fun i j => q11 (q16.run (q22.run
          (q27.run i))) (q28 i) ≤ q17 (q22.run (q27.run i)) j + (q23 (q27.run i) (q28 i) - q23 (q27.run i) j)) (@Rep.reidx _ _ _ L _ q25 q27) q59 :) :); have q62 := (Transfer.tr_all _ _ (fun i =>
          ∀ (j : NSA.Obj.El L), ieval lo i ≤ ieval hi j + (ieval index i - ieval index j)) (fun i i_1 => ∀ (j : q2 (q5.run (q10.run (q16.run (q22.run i))))), q11 (q16.run (q22.run i)) i_1 ≤ q17
          (q22.run i) j + (q23 i i_1 - q23 i j)) q25 q61 :); have q175 := (fun (q63 : Reidx q22.stage) (q64 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q5.run (q10.run (q16.run (q22.run (q63.run i)))))), q11 (q16.run (q22.run
          (q63.run i))) i_1 ≤ q17 (q22.run (q63.run i)) j + (q23 (q63.run i) i_1 - q23 (q63.run i) j)) => have q173 := (fun (q65 : ShelfModel.Sample → ℕ) (q66 : Rep q63.stage m q65) => have q80 := (fun (q67 : NSA.Obj.El L)
          (q68 : Reidx q63.stage) (q69 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q16.run (q22.run (q63.run (q68.run i))))))) (q70 : Rep q68.stage q67 q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ L _ (fun i => q2 (q5.run (q10.run (q16.run (q22.run (q63.run (q68.run i))))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ _ _ L _ (@Rep.reidx _ _ _ L _ q25 q63) q68) :);
          have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q71 (@Transfer.tr_std q68.stage Type ℕ) :); have q73 := (Rep.reidx (@Rep.reidx _ _ _ lo _ (@Rep.reidx _ _ _ lo _
          (@Rep.reidx _ _ _ lo q11 q12 q16) q22) q63) q68 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ lo _ (fun i => q11 (q16.run (q22.run (q63.run (q68.run i))))) q72 q73 :);
          have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) L _ q67 _ q69 q74 q70 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 L (fixed ℕ) lo q67) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (ieval lo q67) _ (fun i => q11 (q16.run (q22.run (q63.run (q68.run i)))) (q69 i)) (@Transfer.Prog.models_empty q68.stage) q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q65
          (q68.run i)) q77 (Rep.reidx q66 q68) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q78 :) :); have q81 := (@Transfer.tr_all q63.stage L (fun i => q2 (q5.run (q10.run (q16.run (q22.run (q63.run i)))))) (fun i =>
          ieval lo i ≤ m) (fun i i_1 => q11 (q16.run (q22.run (q63.run i))) i_1 ≤ q65 i) (@Rep.reidx _ _ _ L _ q25 q63) q80 :); have q172 := (fun (q82 : Reidx q63.stage) (q83 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q5.run (q10.run (q16.run
          (q22.run (q63.run (q82.run i))))))), q11 (q16.run (q22.run (q63.run (q82.run i)))) i_1 ≤ q65 (q82.run i)) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
          (@Transfer.Prog.models_empty q82.stage) (@Transfer.tr_std q82.stage Type ℕ) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q84
          (@Transfer.tr_std q82.stage Type ℕ) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q140 := (Rep.reidx (@Rep.reidx _ _ _ lo _ (@Rep.reidx _ _ _ lo _
          (@Rep.reidx _ _ _ lo q11 q12 q16) q22) q63) q82 :); have q166 := (fun (q87 : NSA.Obj.El (Line (fixed ℕ))) (q88 : Reidx q82.stage) (q89 : ShelfModel.Sample → ℕ → ℕ) (q90 : Rep q88.stage q87 q89) => have q104 := (fun
          (q91 : NSA.Obj.El (fixed ℕ)) (q92 : Reidx q88.stage) (q93 : ShelfModel.Sample → ℕ) (q94 : Rep q92.stage q91 q93) => have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
          (@Transfer.Prog.models_empty q92.stage) (@Transfer.tr_std q92.stage Type ℕ) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q95
          (@Transfer.tr_std q92.stage Type ℕ) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _ q87 _ (fun i => q89 (q92.run i)) q96 (Rep.reidx q90 q92) :);
          have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q91 _ q93 q97 q94 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q87 q91) _ q98 :);
          have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q87 q91) _ (fun i => q89 (q92.run i) (q93 i)) (@Transfer.Prog.models_empty q92.stage) q99 :); have q101 := (Rep.reidx (Rep.reidx
          (Rep.reidx q66 q82) q88) q92 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q65 (q82.run (q88.run (q92.run i)))) q100 q101 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q102 :) :); have q105 := (@Transfer.tr_all q88.stage (fixed ℕ) (fun i => ℕ) (fun k => ieval q87 k ≤ m) (fun i k => q89 i k ≤ q65 (q82.run (q88.run i))) (@Transfer.tr_std q88.stage Type ℕ) q104 :);
          have q131 := (fun (q106 : NSA.Obj.El (fixed ℕ)) (q107 : Reidx q88.stage) (q108 : ShelfModel.Sample → ℕ) (q109 : Rep q107.stage q106 q108) => have q129 := (fun (q110 : NSA.Obj.El (fixed ℕ)) (q111 : Reidx q107.stage)
          (q112 : ShelfModel.Sample → ℕ) (q113 : Rep q111.stage q110 q112) => have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q111.stage)
          (@Transfer.tr_std q111.stage Type ℕ) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q114 (@Transfer.tr_std q111.stage Type ℕ) :);
          have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _ q87 _ (fun i => q89 (q107.run (q111.run i))) q115 (Rep.reidx (Rep.reidx q90 q107) q111) :); have q117 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) (fixed ℕ) _ q106 _ (fun i => q108 (q111.run i)) q116 (Rep.reidx q109 q111) :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q87 q106) _ q117 :);
          have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q87 q106) _ (fun i => q89 (q107.run (q111.run i)) (q108 (q111.run i))) (@Transfer.Prog.models_empty q111.stage) q118 :);
          have q120 := (@instAddHy._proof_1 ℕ instAddNat (ieval q87 q110) (q106 - q110) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q87 q110) _
          (@Transfer.Prog.models_push _ _ _ _ _ q110 _ q112 q116 q113) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q87 q110) _ (fun i => q89 (q107.run (q111.run i)) (q112 i))
          (@Transfer.Prog.models_empty q111.stage) q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q106 _ (fun i => q108 (q111.run i)) (@Transfer.Prog.models_empty q111.stage) (Rep.reidx q109 q111) :);
          have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q110 _ q112 q123 q113 :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q106 q110) _ q124 :);
          have q126 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q106 - q110) _ (fun i => q108 (q111.run i) - q112 i) q122 q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (ieval q87 q110 + (q106 - q110)) _ (fun i => q89 (q107.run (q111.run i)) (q112 i) + (q108 (q111.run i) - q112 i)) q119 (Transfer.Prog.rep_read _ _ _ _ _ q120 _ q126) :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q127 :) :); (@Transfer.tr_all q107.stage (fixed ℕ) (fun i => ℕ) (fun j => ieval q87 q106 ≤ ieval q87 j + (q106 - j)) (fun i j => q89 (q107.run i) (q108 i) ≤ q89 (q107.run i) j + (q108 i - j))
          (@Transfer.tr_std q107.stage Type ℕ) q129 :) :); have q132 := (Transfer.tr_all _ _ (fun i => ∀ (j : NSA.Obj.El (fixed ℕ)), ieval q87 i ≤ ieval q87 j + (i - j)) (fun i i_1 => ∀ (j : ℕ), q89 i i_1 ≤ q89 i j + (i_1 - j))
          (@Transfer.tr_std q88.stage Type ℕ) q131 :); have q156 := (Rep.reidx (@Rep.reidx _ _ _ hi _ (@Rep.reidx _ _ _ hi _ (@Rep.reidx _ _ _ hi q17 q18 q22) q63) q82) q88 :); have q163 := (fun (q133 : NSA.Obj.El L)
          (q134 : Reidx q88.stage) (q135 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q16.run (q22.run (q63.run (q82.run (q88.run (q134.run i))))))))) (q136 : Rep q134.stage q133 q135) => have q137 := (Rep.reidx (@Rep.reidx _ _ _ L _
          (@Rep.reidx _ _ _ L _ (@Rep.reidx _ _ _ L _ q25 q63) q82) q88) q134 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ L _ (fun i => q2 (q5.run (q10.run (q16.run (q22.run (q63.run (q82.run
          (q88.run (q134.run i))))))))) (@Transfer.Prog.models_empty q134.stage) q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q138
          (@Transfer.tr_std q134.stage Type ℕ) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ lo _ (fun i => q11 (q16.run (q22.run (q63.run (q82.run (q88.run (q134.run i))))))) q139 (Rep.reidx
          (Rep.reidx q140 q88) q134) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) L _ q133 _ q135 q141 q136 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 L (fixed ℕ) lo q133) _ q142 :);
          have q144 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval lo q133) _ (fun i => q11 (q16.run (q22.run (q63.run (q82.run (q88.run (q134.run i)))))) (q135 i)) (@Transfer.Prog.models_empty q134.stage) q143 :);
          have q145 := (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q87 (ieval index q133) :); have q146 := (Rep.reidx (@Rep.reidx _ _ _ index _ (@Rep.reidx _ _ _ index _ (@Rep.reidx _ _ _ index q23 q24 q63) q82) q88) q134 :);
          have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ index _ (fun i => q23 (q63.run (q82.run (q88.run (q134.run i))))) q139 q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) L _ q133 _ q135 q147 q136 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 L (fixed ℕ) index q133) _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q134.stage) (@Transfer.tr_std q134.stage Type ℕ) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q150
          (@Transfer.tr_std q134.stage Type ℕ) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _ q87 _ (fun i => q89 (q134.run i)) q151 (Rep.reidx q90 q134) :);
          have q153 := (@Transfer.Prog.models_push q134.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr
          (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) q87)
          (ieval index q133) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, q89 (q134.run i)⟩) (fun i => q23 (q63.run (q82.run (q88.run (q134.run i)))) (q135 i)) q152 q149 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q87
          (ieval index q133)) _ (fun i => q89 (q134.run i) (q23 (q63.run (q82.run (q88.run (q134.run i)))) (q135 i))) q144 (Transfer.Prog.rep_read _ _ _ _ _ q145 _ q153) :); have q155 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q154 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ hi _ (fun i => q17 (q22.run (q63.run (q82.run (q88.run (q134.run i)))))) q139 (Rep.reidx q156 q134) :);
          have q158 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) L _ q133 _ q135 q157 q136 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 L (fixed ℕ) hi q133) _ q158 :); have q160 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (ieval q87 (ieval index q133)) _ (fun i => q89 (q134.run i) (q23 (q63.run (q82.run (q88.run (q134.run i)))) (q135 i))) (@Transfer.Prog.models_empty q134.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q145 _ q153) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval hi q133) _ (fun i => q17 (q22.run (q63.run (q82.run (q88.run (q134.run i))))) (q135 i)) q160 q159 :);
          have q162 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q161 :); (Transfer.tr_and _ _ _ _ q155 q162 :) :); have q164 := (@Transfer.tr_all q88.stage L (fun i => q2 (q5.run (q10.run (q16.run (q22.run (q63.run (q82.run
          (q88.run i)))))))) (fun i => ieval lo i ≤ ieval q87 (ieval index i) ∧ ieval q87 (ieval index i) ≤ ieval hi i) (fun i i_1 => q11 (q16.run (q22.run (q63.run (q82.run (q88.run i))))) i_1 ≤ q89 i (q23 (q63.run (q82.run
          (q88.run i))) i_1) ∧ q89 i (q23 (q63.run (q82.run (q88.run i))) i_1) ≤ q17 (q22.run (q63.run (q82.run (q88.run i)))) i_1) (@Rep.reidx _ _ _ L _ (@Rep.reidx _ _ _ L _ (@Rep.reidx _ _ _ L _ q25 q63) q82) q88) q163 :);
          (Transfer.tr_and _ _ _ _ q105 (Transfer.tr_and _ _ _ _ q132 q164) :) :); have q167 := (@Transfer.tr_ex q82.stage (Line (fixed ℕ)) (fun i => ℕ → ℕ) (fun p => (∀ (k : NSA.Obj.El (fixed ℕ)), ieval p k ≤ m) ∧ (∀ (i j : NSA.Obj.El
          (fixed ℕ)), ieval p i ≤ ieval p j + (i - j)) ∧ ∀ (i : NSA.Obj.El L), ieval lo i ≤ ieval p (ieval index i) ∧ ieval p (ieval index i) ≤ ieval hi i) (fun i p => (∀ (k : ℕ), p k ≤ q65
          (q82.run i)) ∧ (∀ (i j : ℕ), p i ≤ p j + (i - j)) ∧ ∀ (i_1 : q2 (q5.run (q10.run (q16.run (q22.run (q63.run (q82.run i))))))), q11 (q16.run (q22.run (q63.run (q82.run i)))) i_1 ≤ p (q23 (q63.run (q82.run i)) i_1) ∧ p (q23 (q63.run
          (q82.run i)) i_1) ≤ q17 (q22.run (q63.run (q82.run i))) i_1) q86 q166 :); have q170 := (fun (q168 : ShelfModel.Sample) => have q169 := (q6 (q10.run (q16.run (q22.run (q63.run (q82.run q168))))) :); (q0 q169 _ _ _ (q64
          (q82.run q168)) (q83 q168) :) :); (Transfer.doneBase q82.stage _ (Transfer.finish _ _ q167 q170) :) :); (Transfer.dischargeProof _ _ _ bound _ q81 q172 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q63.stage Type ℕ) q173 :) :); (Transfer.dischargeProof _ _ _ slope _ q62 q175 :) :); (Transfer.discharge _ _ (Line L) _ _ q21 q176 :) :); (Transfer.discharge _ _ (Line L) _ _ q15 q177 :) :);
          (Transfer.discharge _ _ (Line L) _ _ q9 q178 :) :); (Transfer.dischargeProof _ _ _ fin _ q4 q179 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q180 :)
        exact Transfer.doneClose _ _ q182); rename_i qc0; clear m squeeze L qc0 index lo hi slope bound fin; intro L fin lo hi index slope m bound)
    let := fin
    exact squeeze_std _ _ _ _ slope bound
  exact ⟨⟨p,b,s⟩,h⟩

variable (p : Profile m)

lemma mono : ∀ i j, i ≤ j → p.target i ≤ p.target j := by
  have h := p.slope
  (suffices q0 : ∀ (capture : ℕ → ℕ), (∀ (i j : ℕ), capture i ≤ capture j + (i - j)) → ∀ (i j : ℕ), i ≤ j → capture i ≤ capture j from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := p.target
      have q66 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
        have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q2 (@Transfer.tr_std q1 Type ℕ) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :);
        have q64 := (fun (q5 : ShelfModel.Sample → ℕ → ℕ) (q6 : Rep q1 q7 q5) => have q33 := (fun (q8 : NSA.Obj.El (fixed ℕ)) (q9 : Reidx q1) (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q9.stage q8 q10) => have q31 := (fun (q12 : NSA.Obj.El
        (fixed ℕ)) (q13 : Reidx q9.stage) (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q13.stage q12 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
        (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type ℕ) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q16
        (@Transfer.tr_std q13.stage Type ℕ) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _ q7 _ (fun i => q5 (q9.run (q13.run i))) q17 (Rep.reidx (Rep.reidx q6 q9) q13) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q8 _ (fun i => q10 (q13.run i)) q18 (Rep.reidx q11 q13) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q7 q8) _ q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q7 q8) _ (fun i => q5 (q9.run (q13.run i)) (q10 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) q20 :); have q22 := (@instAddHy._proof_1 ℕ instAddNat
        (ieval q7 q12) (q8 - q12) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q7 q12) _ (@Transfer.Prog.models_push _ _ _ _ _ q12 _ q14 q18 q15) :); have q24 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (ieval q7 q12) _ (fun i => q5 (q9.run (q13.run i)) (q14 i)) (@Transfer.Prog.models_empty q13.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q10 (q13.run i))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q11 q13) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ q14 q25 q15 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instSubHy._proof_1 ℕ instSubNat q8 q12) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q8 - q12) _ (fun i => q10 (q13.run i) - q14 i) q24 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (ieval q7 q12 + (q8 - q12)) _ (fun i => q5 (q9.run (q13.run i)) (q14 i) + (q10 (q13.run i) - q14 i)) q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q28) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :) :);
        (@Transfer.tr_all q9.stage (fixed ℕ) (fun i => ℕ) (fun j => ieval q7 q8 ≤ ieval q7 j + (q8 - j)) (fun i j => q5 (q9.run i) (q10 i) ≤ q5 (q9.run i) j + (q10 i - j)) (@Transfer.tr_std q9.stage Type ℕ) q31 :) :);
        have q34 := (Transfer.tr_all _ _ (fun i => ∀ (j : NSA.Obj.El (fixed ℕ)), ieval q7 i ≤ ieval q7 j + (i - j)) (fun i i_1 => ∀ (j : ℕ), q5 i i_1 ≤ q5 i j + (i_1 - j)) (@Transfer.tr_std q1 Type ℕ) q33 :); have q63 := (fun
        (q35 : Reidx q1) (q36 : ∀ (i : ShelfModel.Sample) (i_1 j : ℕ), q5 (q35.run i) i_1 ≤ q5 (q35.run i) j + (i_1 - j)) => have q59 := (fun (q37 : NSA.Obj.El (fixed ℕ)) (q38 : Reidx q35.stage) (q39 : ShelfModel.Sample → ℕ)
        (q40 : Rep q38.stage q37 q39) => have q57 := (fun (q41 : NSA.Obj.El (fixed ℕ)) (q42 : Reidx q38.stage) (q43 : ShelfModel.Sample → ℕ) (q44 : Rep q42.stage q41 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q37 _ (fun i => q39 (q42.run i)) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q40 q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q41 _ q43 q45 q44 :);
        have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q42.stage)
        (@Transfer.tr_std q42.stage Type ℕ) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q48 (@Transfer.tr_std q42.stage Type ℕ) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _ q7 _ (fun i => q5 (q35.run (q38.run (q42.run i)))) q49 (Rep.reidx (Rep.reidx (Rep.reidx q6 q35) q38) q42) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q37 _ (fun i => q39 (q42.run i)) q50 (Rep.reidx q40 q42) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ)
        (fixed ℕ) q7 q37) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q7 q37) _ (fun i => q5 (q35.run (q38.run (q42.run i))) (q39 (q42.run i))) (@Transfer.Prog.models_empty q42.stage) q52 :);
        have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q7 q41) _ (@Transfer.Prog.models_push _ _ _ _ _ q41 _ q43 q50 q44) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (ieval q7 q41) _ (fun i => q5 (q35.run (q38.run (q42.run i))) (q43 i)) q53 q54 :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); (Transfer.tr_arrow _ _ _ _ q47 q56 :) :); (Transfer.tr_all _ _ (fun j =>
        q37 ≤ j → ieval q7 q37 ≤ ieval q7 j) (fun i j => q39 i ≤ j → q5 (q35.run (q38.run i)) (q39 i) ≤ q5 (q35.run (q38.run i)) j) (@Transfer.tr_std q38.stage Type ℕ) q57 :) :); have q60 := (Transfer.tr_all _ _ (fun i => ∀ (j : NSA.Obj.El
        (fixed ℕ)), i ≤ j → ieval q7 i ≤ ieval q7 j) (fun i i_1 => ∀ (j : ℕ), i_1 ≤ j → q5 (q35.run i) i_1 ≤ q5 (q35.run i) j) (@Transfer.tr_std q35.stage Type ℕ) q59 :); have q62 := (Transfer.finish _ _ q60 (fun
        (q61 : ShelfModel.Sample) => q0 _ (q36 q61)) :); (Transfer.doneBase q35.stage _ q62 :) :); (Transfer.dischargeProof _ _ _ h _ q34 q63 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q4 q64 :)
      exact Transfer.doneClose _ _ q66); clear h; intro capture h)
  intro i j _
  have := h i j
  omega

def lowTime (m n : ℕˢ) : Line (fixed ℕ) :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ → ℕ) (fun ρ i => (i * ((delta% (delta% ρ.1).2) + 1) + (delta% ρ.2) - 1) / (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) n) (Line (fixed ℕ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q9 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ) (fun ρ i =>
         (i * (ρ.1.2 + 1) + ρ.2 - 1) / ρ.2) _ (Line (fixed ℕ)) _ q7 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
         (@Transfer.tr_std q1 Type ℕ)) (@Transfer.tr_std q1 Type ℕ))) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
       exact Transfer.doneClose _ _ q13))

def highTime (m n : ℕˢ) : Line (fixed ℕ) :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ → ℕ) (fun ρ i => ((i + 1) * ((delta% (delta% ρ.1).2) + 1) - 1) / (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) n) (Line (fixed ℕ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q9 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ) (fun ρ i =>
         ((i + 1) * (ρ.1.2 + 1) - 1) / ρ.2) _ (Line (fixed ℕ)) _ q7 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
         (@Transfer.tr_std q1 Type ℕ)) (@Transfer.tr_std q1 Type ℕ))) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
       exact Transfer.doneClose _ _ q13))

variable {n : ℕˢ} (hn : 0 < n)

def bucket (n : ℕˢ) : Line (fixed ℕ) :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × (ℕ → ℕ)) × ℕ) × ℕ) (fun ρ => ℕ → ℕ) (fun ρ i => (delta% (delta% (delta% ρ.1).1).2) i * (delta% (delta% ρ.1).2) / ((delta% ρ.2) + 1)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × (ℕ → ℕ)) × ℕ)
    (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × (ℕ → ℕ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) Transfer.Prog.empty (delta% p.1)) n) m) (Line (fixed ℕ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
         have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q2 (@Transfer.tr_std q1 Type ℕ) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :);
         have q19 := (fun (q5 : ShelfModel.Sample → ℕ → ℕ) (q6 : Rep q1 p.target q5) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ p.target _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q17 := (fun
         (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 n q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q7 q11 q8 :); have q15 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q1 m q9) =>
         have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q9 q12 q10 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ) (fun ρ i => ρ.1.1.2 i * ρ.1.2 / (ρ.2 + 1)) _ (Line (fixed ℕ)) _ q13 q4 :);
         (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :);
         (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q4 q19 :)
       exact Transfer.doneClose _ _ q21))

def low (hn : 0 < n) : Stencil where
  n := n
  bucket := p.bucket n
  time := lowTime m n
  bucket_mono := by
    intro i j e
    have h := p.mono _ _ e
    (suffices q0 : ∀ (capture : ℕ → ℕ), ∀ ⦃x11 : ℕ⦄, ∀ ⦃x12 : ℕ⦄, (capture x11 ≤ capture x12) → ∀ {x14 : ℕ}, ∀ {x15 : ℕ}, @LE.le ℕ Nat.instPreorder.toLE ((fun i => capture i * x14 / (x15 + 1)) x11) ((fun i =>
       capture i * x14 / (x15 + 1)) x12) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q22 := bucket p n
        have q43 := fun (q23 : ShelfModel.Stage) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q23) (@Transfer.tr_std q23 Type ℕ) :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q24 (@Transfer.tr_std q23 Type ℕ) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :);
          have q41 := (fun (q27 : ShelfModel.Sample → ℕ → ℕ) (q28 : Rep q23 p.target q27) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ p.target _ q27 (@Transfer.Prog.models_empty q23) q28 :);
          have q39 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q23 n q29) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q29 q33 q30 :); have q37 := (fun (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q23 m q31) =>
          have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q31 q34 q32 :); have q36 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ) (fun ρ i => ρ.1.1.2 i * ρ.1.2 / (ρ.2 + 1)) _ (Line (fixed ℕ)) _ q35 q26 :);
          (Transfer.doneBase q23 _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type ℕ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type ℕ) q39 :) :);
          (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q26 q41 :)
        have q71 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
          have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q2 (@Transfer.tr_std q1 Type ℕ) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :);
          have q69 := (fun (q5 : ShelfModel.Sample → ℕ → ℕ) (q6 : Rep q1 p.target q5) => have q67 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 i q7) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ)
          (fixed ℕ) p.target i) _ (@Transfer.Prog.models_push q1 _ _ _ _ i _ q7 (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q5 q3 q6) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval p.target i) _ (fun i =>
          q5 i (q7 i)) (@Transfer.Prog.models_empty q1) q11 :); have q65 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q1 j q9) => have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) p.target j) _
          (@Transfer.Prog.models_push q1 _ _ _ _ j _ q9 (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q5 q3 q6) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval p.target j) _ (fun i => q5 i (q9 i)) q12 q13 :);
          have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q64 := (fun (q16 : Reidx q1) (q17 : ∀ (i : ShelfModel.Sample), q5 (q16.run i) (q7 (q16.run i)) ≤ q5 (q16.run i) (q9 (q16.run i))) =>
          have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ p.target _ (fun i => q5 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q6 q16) :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage Type ℕ) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed ℕ) _ (fun i => ℕ) q48 (@Transfer.tr_std q16.stage Type ℕ) :); have q62 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q16.stage n q18) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ n _ q18 q44 q19 :); have q60 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q16.stage m q20) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q20 q45 q21 :);
          have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q46 :); have q50 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ))
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) q22 (fun i =>
          ⟨⟨PUnit.unit, ℕ⟩, ℕ⟩) (fun i i_1 => q5 (q16.run i) i_1 * q18 i / (q20 i + 1)) q49 q47 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ i _ (fun i => q7 (q16.run i)) q50 (Rep.reidx q8 q16) :);
          have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q22 i) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q22 i) _ (fun i => q5 (q16.run i) (q7
          (q16.run i)) * q18 i / (q20 i + 1)) (@Transfer.Prog.models_empty q16.stage) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q22 j) _ (@Transfer.Prog.models_push _ _ _ _ _ j _ _ q50
          (@Rep.reidx q1 _ _ j q9 q10 q16)) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q22 j) _ (fun i => q5 (q16.run i) (q9 (q16.run i)) * q18 i / (q20 i + 1)) q53 q54 :);
          have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); have q58 := (fun (q57 : ShelfModel.Sample) => @q0 _ _ _ (q17 q57) (q18 q57) (q20 q57) :); (Transfer.doneBase q16.stage _
          (Transfer.finish _ _ q56 q58) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type ℕ) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type ℕ) q62 :) :);
          (Transfer.dischargeProof _ _ _ h _ q15 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :) :);
          (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q4 q69 :)
        exact Transfer.doneClose _ _ q71); rename_i qc0; clear m p n qc0 low hn i j e h; intro capture i j h n m); beta_reduce; gcongr
  time_mono := by intro i j e; (suffices q0 : ∀ ⦃x9 : ℕ⦄, ∀ ⦃x10 : ℕ⦄, (@LE.le ℕ Nat.instPreorder.toLE x9 x10) → ∀ {x12 : ℕ}, ∀ {x13 : ℕ}, @LE.le ℕ Nat.instPreorder.toLE ((fun i => (i * (x12 + 1) + x13 - 1) / x13) x9) ((fun i =>
                                  (i * (x12 + 1) + x13 - 1) / x13) x10) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let q15 := lowTime m n
                                   have q28 := fun (q16 : ShelfModel.Stage) => have q26 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q16 m q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q17
                                     (@Transfer.Prog.models_empty q16) q18 :); have q24 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q16 n q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q19 q21 q20 :);
                                     have q23 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ) (fun ρ i => (i * (ρ.1.2 + 1) + ρ.2 - 1) / ρ.2) _ (Line (fixed ℕ)) _ q22 (@Transfer.Prog.rep_readType q16 _ _ _ _
                                     (@Transfer.Prog.models_push q16 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q16 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16) (@Transfer.tr_std q16 Type ℕ)) (@Transfer.tr_std q16 Type ℕ))) :);
                                     (Transfer.doneBase q16 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q26 :)
                                   have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q49 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q4 q6 q5 :);
                                     have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q48 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) =>
                                     have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type ℕ) :);
                                     have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q32 (@Transfer.tr_std q9.stage Type ℕ) :); have q46 := (fun (q11 : ShelfModel.Sample → ℕ)
                                     (q12 : Rep q9.stage m q11) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q44 := (fun (q13 : ShelfModel.Sample → ℕ)
                                     (q14 : Rep q9.stage n q13) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q13 q29 q14 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q30 :);
                                     have q34 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                     (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) q15 (fun i => ⟨⟨PUnit.unit, ℕ⟩, ℕ⟩) (fun i i_1 =>
                                     (i_1 * (q11 i + 1) + q13 i - 1) / q13 i) q33 q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ i _ (fun i => q2 (q9.run i)) q34 (Rep.reidx q3 q9) :);
                                     have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q15 i) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q15 i) _ (fun i => (q2
                                     (q9.run i) * (q11 i + 1) + q13 i - 1) / q13 i) (@Transfer.Prog.models_empty q9.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q15 j) _
                                     (@Transfer.Prog.models_push _ _ _ _ _ j _ _ q34 (@Rep.reidx q1 _ _ j q4 q5 q9)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q15 j) _ (fun i => (q4
                                     (q9.run i) * (q11 i + 1) + q13 i - 1) / q13 i) q37 q38 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q42 := (fun (q41 : ShelfModel.Sample) => @q0 _ _ (q10 q41)
                                     (q11 q41) (q13 q41) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q40 q42) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q44 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q46 :) :); (Transfer.dischargeProof _ _ _ e _ q8 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q1 Type ℕ) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q51 :)
                                   exact Transfer.doneClose _ _ q53); rename_i qc0; clear m p n qc0 low hn i j e; intro i j e m n); beta_reduce; gcongr
  bound i := by
    have h := p.bound i
    (suffices q0 : ∀ (capture : ℕ → ℕ), ∀ (x9 : ℕ), ∀ {x10 : ℕ}, (capture x9 ≤ x10) → ∀ {x12 : ℕ}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x12) → (fun i => capture i * x12 / (x10 + 1)) x9 < x12 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q24 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) (bucket p n) i
        have q45 := fun (q25 : ShelfModel.Stage) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q25) (@Transfer.tr_std q25 Type ℕ) :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q26 (@Transfer.tr_std q25 Type ℕ) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :);
          have q43 := (fun (q29 : ShelfModel.Sample → ℕ → ℕ) (q30 : Rep q25 p.target q29) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ p.target _ q29 (@Transfer.Prog.models_empty q25) q30 :);
          have q41 := (fun (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q25 n q31) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q31 q35 q32 :); have q39 := (fun (q33 : ShelfModel.Sample → ℕ) (q34 : Rep q25 m q33) =>
          have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q33 q36 q34 :); have q38 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ) (fun ρ i => ρ.1.1.2 i * ρ.1.2 / (ρ.2 + 1)) _ (Line (fixed ℕ)) _ q37 q28 :);
          (Transfer.doneBase q25 _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℕ) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℕ) q41 :) :);
          (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q28 q43 :)
        have q70 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
          have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q2 (@Transfer.tr_std q1 Type ℕ) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :);
          have q68 := (fun (q5 : ShelfModel.Sample → ℕ → ℕ) (q6 : Rep q1 p.target q5) => have q66 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 i q7) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ)
          (fixed ℕ) p.target i) _ (@Transfer.Prog.models_push q1 _ _ _ _ i _ q7 (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q5 q3 q6) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval p.target i) _ (fun i =>
          q5 i (q7 i)) (@Transfer.Prog.models_empty q1) q11 :); have q64 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q1 m q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q9 q12 q10 :);
          have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q63 := (fun (q15 : Reidx q1) (q16 : ∀ (i : ShelfModel.Sample), q5 (q15.run i) (q7 (q15.run i)) ≤ q9 (q15.run i)) =>
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage ℕ 0) :); have q61 := (fun (q17 : ShelfModel.Sample → ℕ)
          (q18 : Rep q15.stage n q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q17 q19 q18 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q60 := (fun
          (q22 : Reidx q15.stage) (q23 : ∀ (i : ShelfModel.Sample), 0 < q17 (q22.run i)) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ p.target _ (fun i => q5 (q15.run (q22.run i)))
          (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q6 q15) q22) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q17 (q22.run i)) q46 (Rep.reidx q18 q22) :);
          have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q9 (q15.run (q22.run i))) q47 (Rep.reidx (Rep.reidx q10 q15) q22) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q45) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage Type ℕ) :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q50 (@Transfer.tr_std q22.stage Type ℕ) :); have q52 := (@Transfer.Prog.models_push q22.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) (bucket p n) (fun i => ⟨⟨PUnit.unit, ℕ⟩, ℕ⟩) (fun i i_1 => q5 (q15.run (q22.run i)) i_1 * q17 (q22.run i) / (q9 (q15.run (q22.run i)) + 1)) q51 q49 :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ i _ (fun i => q7 (q15.run (q22.run i))) q52 (Rep.reidx (Rep.reidx q8 q15) q22) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval
          (bucket p n) i) _ (fun i => q5 (q15.run (q22.run i)) (q7 (q15.run (q22.run i))) * q17 (q22.run i) / (q9 (q15.run (q22.run i)) + 1)) (@Transfer.Prog.models_empty q22.stage) (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q53) :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q17 (q22.run i)) q54 (Rep.reidx q18 q22) :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q55 :); have q58 := (fun
          (q57 : ShelfModel.Sample) => q0 _ _ (q16 (q22.run q57)) (q23 q57) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q56 q58) :) :); (Transfer.dischargeProof _ _ _ hn _ q21 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q15.stage Type ℕ) q61 :) :); (Transfer.dischargeProof _ _ _ h _ q14 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q66 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q4 q68 :)
        exact Transfer.doneClose _ _ q70); rename_i qc0; clear m p n qc0 low hn i h; intro capture i m h n hn)
    rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm n]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hn

def high (hn : 0 < n) : Stencil :=
  { p.low hn with
    time := highTime m n
    time_mono := by intro i j e; (suffices q0 : ∀ ⦃x10 : ℕ⦄, ∀ ⦃x11 : ℕ⦄, (@LE.le ℕ Nat.instPreorder.toLE x10 x11) → ∀ {x13 : ℕ}, ∀ {x14 : ℕ}, @LE.le ℕ Nat.instPreorder.toLE ((fun i => ((i + 1) * (x13 + 1) - 1) / x14) x10) ((fun i =>
                                    ((i + 1) * (x13 + 1) - 1) / x14) x11) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let q15 := highTime m n
                                     have q28 := fun (q16 : ShelfModel.Stage) => have q26 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q16 m q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q17
                                       (@Transfer.Prog.models_empty q16) q18 :); have q24 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q16 n q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q19 q21 q20 :);
                                       have q23 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ) (fun ρ i => ((i + 1) * (ρ.1.2 + 1) - 1) / ρ.2) _ (Line (fixed ℕ)) _ q22 (@Transfer.Prog.rep_readType q16 _ _ _ _
                                       (@Transfer.Prog.models_push q16 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q16 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16) (@Transfer.tr_std q16 Type ℕ))
                                       (@Transfer.tr_std q16 Type ℕ))) :); (Transfer.doneBase q16 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q24 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q26 :)
                                     have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q49 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q4 q6 q5 :);
                                       have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q48 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) =>
                                       have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type ℕ) :);
                                       have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q32 (@Transfer.tr_std q9.stage Type ℕ) :); have q46 := (fun (q11 : ShelfModel.Sample → ℕ)
                                       (q12 : Rep q9.stage m q11) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q44 := (fun (q13 : ShelfModel.Sample → ℕ)
                                       (q14 : Rep q9.stage n q13) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q13 q29 q14 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q30 :);
                                       have q34 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                       (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) q15 (fun i => ⟨⟨PUnit.unit, ℕ⟩, ℕ⟩) (fun i i_1 =>
                                       ((i_1 + 1) * (q11 i + 1) - 1) / q13 i) q33 q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ i _ (fun i => q2 (q9.run i)) q34 (Rep.reidx q3 q9) :);
                                       have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q15 i) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q15 i) _ (fun i => ((q2
                                       (q9.run i) + 1) * (q11 i + 1) - 1) / q13 i) (@Transfer.Prog.models_empty q9.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q15 j) _
                                       (@Transfer.Prog.models_push _ _ _ _ _ j _ _ q34 (@Rep.reidx q1 _ _ j q4 q5 q9)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q15 j) _ (fun i => ((q4
                                       (q9.run i) + 1) * (q11 i + 1) - 1) / q13 i) q37 q38 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q42 := (fun (q41 : ShelfModel.Sample) => @q0 _ _ (q10 q41)
                                       (q11 q41) (q13 q41) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q40 q42) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q44 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q46 :) :); (Transfer.dischargeProof _ _ _ e _ q8 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q1 Type ℕ) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q51 :)
                                     exact Transfer.doneClose _ _ q53); rename_i qc0; clear qc0 high i j e; intro i j e m n); beta_reduce; gcongr }

lemma below (i) : (p.low hn).depth i ≤ p.target i := by
  change lowTime m n (p.bucket n i) ≤ p.target i
  have aux (k m n : ℕ) (h : 0 < n) : (k*n/(m+1)*(m+1) + n-1)/n ≤ k := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h, Nat.succ_mul]
    have := Nat.div_mul_le_self (k*n) (m+1)
    omega
  (suffices q0 : ∀ {x7 : ℕ}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x7) → ∀ {m : ℕ} (capture : ℕ → ℕ) (i : ℕ), (fun i => (i * (m + 1) + x7 - 1) / x7) ((fun i => capture i * x7 / (m + 1)) i) ≤ capture i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q18 := ieval (bucket p n) i
      have q19 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) (lowTime m n) q18
      have q32 := fun (q20 : ShelfModel.Stage) => have q30 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q20 m q21) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q21 (@Transfer.Prog.models_empty q20) q22 :);
        have q28 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q20 n q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q23 q25 q24 :); have q27 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ) (fun ρ i =>
        (i * (ρ.1.2 + 1) + ρ.2 - 1) / ρ.2) _ (Line (fixed ℕ)) _ q26 (@Transfer.Prog.rep_readType q20 _ _ _ _ (@Transfer.Prog.models_push q20 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q20 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q20) (@Transfer.tr_std q20 Type ℕ)) (@Transfer.tr_std q20 Type ℕ))) :); (Transfer.doneBase q20 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℕ) q28 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℕ) q30 :)
      have q37 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) (bucket p n) i
      have q58 := fun (q38 : ShelfModel.Stage) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q38) (@Transfer.tr_std q38 Type ℕ) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q39 (@Transfer.tr_std q38 Type ℕ) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :);
        have q56 := (fun (q42 : ShelfModel.Sample → ℕ → ℕ) (q43 : Rep q38 p.target q42) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ p.target _ q42 (@Transfer.Prog.models_empty q38) q43 :);
        have q54 := (fun (q44 : ShelfModel.Sample → ℕ) (q45 : Rep q38 n q44) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q44 q48 q45 :); have q52 := (fun (q46 : ShelfModel.Sample → ℕ) (q47 : Rep q38 m q46) =>
        have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q46 q49 q47 :); have q51 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ) (fun ρ i => ρ.1.1.2 i * ρ.1.2 / (ρ.2 + 1)) _ (Line (fixed ℕ)) _ q50 q41 :);
        (Transfer.doneBase q38 _ q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type ℕ) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type ℕ) q54 :) :);
        (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q41 q56 :)
      have q79 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q77 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q76 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q7.stage)
        (@Transfer.tr_std q7.stage Type ℕ) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q11 (@Transfer.tr_std q7.stage Type ℕ) :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q74 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage m q9) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q9
        (@Transfer.Prog.models_empty q7.stage) q10 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run i)) q33 (Rep.reidx q3 q7) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q32) _ q34 :); have q36 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) (lowTime m n) (fun i => ⟨⟨PUnit.unit, ℕ⟩, ℕ⟩) (fun i i_1 => (i_1 * (q9 i + 1) + q2
        (q7.run i) - 1) / q2 (q7.run i)) q12 q35 :); have q72 := (fun (q14 : ShelfModel.Sample → ℕ → ℕ) (q15 : Rep q7.stage p.target q14) => have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _
        (@Transfer.Prog.models_push _ _ _ _ _ m _ q9 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p.target _ q14 (@Transfer.Prog.models_empty q7.stage) q15) (Rep.reidx q3 q7)) q10) :);
        have q60 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) (bucket p n) (fun i => ⟨⟨PUnit.unit, ℕ⟩, ℕ⟩) (fun i i_1 => q14 i i_1 * q2 (q7.run i) / (q9 i + 1)) q12 q59 :);
        have q70 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q7.stage i q16) => have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ i _ q16 q60 q17 :); have q62 := (@Transfer.Prog.models_push q7.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) (lowTime m n)) q18 (fun i =>
        ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, fun i_1 => (i_1 * (q9 i + 1) + q2 (q7.run i) - 1) / q2 (q7.run i)⟩) (fun i => q14 i (q16 i) * q2 (q7.run i) / (q9 i + 1)) q36 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q61) :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (lowTime m n) q18) _ (fun i => (q14 i (q16 i) * q2 (q7.run i) / (q9 i + 1) * (q9 i + 1) + q2 (q7.run i) - 1) / q2 (q7.run i))
        (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q62) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) p.target i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ q16
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ q14 q12 q15) q17) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval p.target i) _ (fun i => q14 i (q16 i)) q63 q64 :); have q66 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q65 :); have q68 := (fun (q67 : ShelfModel.Sample) => @q0 _ (q8 q67) (q9 q67) (q14 q67) (q16 q67) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q66 q68) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q7.stage Type ℕ) q70 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q13 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q74 :) :);
        (Transfer.dischargeProof _ _ _ hn _ q6 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :)
      exact Transfer.doneClose _ _ q79); clear m p n hn below i; intro n hn m capture i)
  exact aux _ _ _ hn

lemma above (i) : p.target i ≤ (p.high hn).depth i := by
  change p.target i ≤ highTime m n (p.bucket n i)
  have aux (k m n : ℕ) (h : 0 < n) : k ≤ ((k*n/(m+1)+1)*(m+1)-1)/n := by
    rw [Nat.le_div_iff_mul_le h]
    have := (Nat.div_lt_iff_lt_mul (show 0 < m+1 by omega)).mp
      (Nat.lt_succ_self (k*n/(m+1)))
    rw [Nat.succ_eq_add_one] at this
    omega
  (suffices q0 : ∀ {x7 : ℕ}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x7) → ∀ (capture : ℕ → ℕ) (i : ℕ) {m : ℕ}, capture i ≤ (fun i => ((i + 1) * (m + 1) - 1) / x7) ((fun i => capture i * x7 / (m + 1)) i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q20 := ieval (bucket p n) i
      have q21 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) (highTime m n) q20
      have q34 := fun (q22 : ShelfModel.Stage) => have q32 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q22 m q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q23 (@Transfer.Prog.models_empty q22) q24 :);
        have q30 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : Rep q22 n q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q25 q27 q26 :); have q29 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ) (fun ρ i =>
        ((i + 1) * (ρ.1.2 + 1) - 1) / ρ.2) _ (Line (fixed ℕ)) _ q28 (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q22 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q22) (@Transfer.tr_std q22 Type ℕ)) (@Transfer.tr_std q22 Type ℕ))) :); (Transfer.doneBase q22 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℕ) q30 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℕ) q32 :)
      have q39 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) (bucket p n) i
      have q60 := fun (q40 : ShelfModel.Stage) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q40) (@Transfer.tr_std q40 Type ℕ) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q41 (@Transfer.tr_std q40 Type ℕ) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :);
        have q58 := (fun (q44 : ShelfModel.Sample → ℕ → ℕ) (q45 : Rep q40 p.target q44) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ p.target _ q44 (@Transfer.Prog.models_empty q40) q45 :);
        have q56 := (fun (q46 : ShelfModel.Sample → ℕ) (q47 : Rep q40 n q46) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q46 q50 q47 :); have q54 := (fun (q48 : ShelfModel.Sample → ℕ) (q49 : Rep q40 m q48) =>
        have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q48 q51 q49 :); have q53 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ) (fun ρ i => ρ.1.1.2 i * ρ.1.2 / (ρ.2 + 1)) _ (Line (fixed ℕ)) _ q52 q43 :);
        (Transfer.doneBase q40 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type ℕ) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type ℕ) q56 :) :);
        (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q43 q58 :)
      have q79 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q77 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q76 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q7.stage)
        (@Transfer.tr_std q7.stage Type ℕ) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q9 (@Transfer.tr_std q7.stage Type ℕ) :); have q11 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q74 := (fun (q12 : ShelfModel.Sample → ℕ → ℕ) (q13 : Rep q7.stage p.target q12) => have q72 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q7.stage i q14) =>
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) p.target i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ q14 (@Transfer.Prog.models_push _ _ _ _ _ _ _ q12 q10 q13) q15) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval p.target i) _ (fun i => q12 i (q14 i)) (@Transfer.Prog.models_empty q7.stage) q18 :); have q70 := (fun (q16 : ShelfModel.Sample → ℕ)
        (q17 : Rep q7.stage m q16) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q16 (@Transfer.Prog.models_empty q7.stage) q17 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
        q2 (q7.run i)) q35 (Rep.reidx q3 q7) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q36 :); have q38 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ))
        (fixed ℕ)) (highTime m n) (fun i => ⟨⟨PUnit.unit, ℕ⟩, ℕ⟩) (fun i i_1 => ((i_1 + 1) * (q16 i + 1) - 1) / q2 (q7.run i)) q10 q37 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _
        (@Transfer.Prog.models_push _ _ _ _ _ m _ q16 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p.target _ q12 (@Transfer.Prog.models_empty q7.stage) q13) (Rep.reidx q3 q7)) q17) :);
        have q62 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) (bucket p n) (fun i => ⟨⟨PUnit.unit, ℕ⟩, ℕ⟩) (fun i i_1 => q12 i i_1 * q2 (q7.run i) / (q16 i + 1)) q10 q61 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ i _ q14 q62 q15 :); have q64 := (@Transfer.Prog.models_push q7.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) (highTime m n)) q20 (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, fun i_1 => ((i_1 + 1) * (q16 i + 1) - 1) / q2 (q7.run i)⟩)
        (fun i => q12 i (q14 i) * q2 (q7.run i) / (q16 i + 1)) q38 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q63) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (highTime m n) q20) _ (fun i => ((q12 i
        (q14 i) * q2 (q7.run i) / (q16 i + 1) + 1) * (q16 i + 1) - 1) / q2 (q7.run i)) q19 (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q64) :); have q66 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q65 :); have q68 := (fun
        (q67 : ShelfModel.Sample) => @q0 _ (q8 q67) (q12 q67) (q14 q67) (q16 q67) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q66 q68) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q70 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q72 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q11 q74 :) :); (Transfer.dischargeProof _ _ _ hn _ q6 q76 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :)
      exact Transfer.doneClose _ _ q79); clear m p n hn above i; intro n hn capture i m)
  exact aux _ _ _ hn

lemma cross (i j) :
    (p.low hn).depth i ≤ (p.high hn).depth j + (i-j) :=
  (p.below hn i).trans ((p.slope i j).trans
    (by have h := p.above hn j; (suffices q0 : ∀ (capture : ℕ → ℕ), ∀ (x9 : ℕ), ∀ (x10 : ℕ → ℕ), ∀ (x11 : ℕ → ℕ), (capture x9 ≤ x10 (x11 x9)) → ∀ (x13 : ℕ), @LE.le ℕ Nat.instPreorder.toLE (capture x9 + (x13 - x9)) (x10
                                   (x11 x9) + (x13 - x9)) from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    let q14 := ieval p.target j
                                    let q16 := ieval (high p hn).bucket j
                                    have q17 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) ((high p hn).time) q16
                                    have q18 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) ((high p hn).bucket) j
                                    let q22 := Stencil.depth (high p hn) j
                                    let q29 := i - j
                                    have q64 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1)
                                      (@Transfer.tr_std q1 Type ℕ) :); have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q2 (@Transfer.tr_std q1 Type ℕ) :);
                                      have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :); have q62 := (fun (q5 : ShelfModel.Sample → ℕ → ℕ) (q6 : Rep q1 p.target q5) => have q60 := (fun (q7 : ShelfModel.Sample → ℕ)
                                      (q8 : Rep q1 j q7) => have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) p.target j) _ (@Transfer.Prog.models_push q1 _ _ _ _ j _ q7
                                      (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q5 q3 q6) q8) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q5 i (q7 i)) (@Transfer.Prog.models_empty q1) q13 :);
                                      have q58 := (fun (q9 : ShelfModel.Sample → ℕ → ℕ) (q10 : Rep q1 (high p hn).time q9) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _
                                      ((high p hn).time) _ q9 q3 q10 :); have q56 := (fun (q11 : ShelfModel.Sample → ℕ → ℕ) (q12 : Rep q1 (high p hn).bucket q11) => have q19 := (Transfer.Prog.rep_read _ _ _ _ _ q18 _
                                      (@Transfer.Prog.models_push q1 _ _ _ _ j _ q7 (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q11 q3 q12) q8) :); have q21 := (@Transfer.Prog.models_push q1
                                      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ))
                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ))
                                      (high p hn).time) q16 (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, q9 i⟩) (fun i => q11 i (q7 i)) q20 q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun i => q9 i (q11 i
                                      (q7 i))) q15 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q21) :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q55 := (fun (q25 : Reidx q1)
                                      (q26 : ∀ (i : ShelfModel.Sample), q5 (q25.run i) (q7 (q25.run i)) ≤ q9 (q25.run i) (q11 (q25.run i) (q7 (q25.run i)))) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage Type ℕ) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q30 (@Transfer.tr_std q25.stage Type ℕ) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _ p.target _
                                      (fun i => q5 (q25.run i)) q31 (Rep.reidx q6 q25) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ j _ (fun i => q7 (q25.run i)) q32 (Rep.reidx q8 q25) :);
                                      have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) p.target j) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q5 (q25.run i)
                                      (q7 (q25.run i))) (@Transfer.Prog.models_empty q25.stage) q34 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ q18 _ (@Transfer.Prog.models_push _ _ _ _ _ j _ _
                                      (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q31 (@Rep.reidx q1 _ _ _ q11 q12 q25)) (Rep.reidx q8 q25)) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _
                                      ((high p hn).time) _ (fun i => q9 (q25.run i)) q31 (Rep.reidx q10 q25) :); have q44 := (@Transfer.Prog.models_push q25.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
                                      ρ.1.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                      (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) (high p hn).time) q16 (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, q9
                                      (q25.run i)⟩) (fun i => q11 (q25.run i) (q7 (q25.run i))) q43 q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun i => q9 (q25.run i) (q11 (q25.run i) (q7 (q25.run i))))
                                      (@Transfer.Prog.models_empty q25.stage) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q44) :); have q53 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q25.stage i q27) =>
                                      have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q27 (@Transfer.Prog.models_empty q25.stage) q28 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i =>
                                      q7 (q25.run i)) q36 (Rep.reidx q8 q25) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat i j) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                      (fixed ℕ) _ q29 _ (fun i => q27 i - q7 (q25.run i)) q35 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q14 q29) _ q39 :);
                                      have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q14 + q29) _ (fun i => q5 (q25.run i) (q7 (q25.run i)) + (q27 i - q7 (q25.run i))) (@Transfer.Prog.models_empty q25.stage) q40 :);
                                      have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => q27 i - q7 (q25.run i)) q45 q38 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (@instAddHy._proof_1 ℕ instAddNat q22 q29) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q22 + q29) _ (fun i => q9 (q25.run i) (q11 (q25.run i) (q7
                                      (q25.run i))) + (q27 i - q7 (q25.run i))) q41 q47 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q48 :); have q51 := (fun (q50 : ShelfModel.Sample) => q0 _ _ _ _ (q26 q50)
                                      (q27 q50) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q49 q51) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℕ) q53 :) :);
                                      (Transfer.dischargeProof _ _ _ h _ q24 q55 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q4 q56 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q4 q58 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q60 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q4 q62 :)
                                    exact Transfer.doneClose _ _ q64); clear i j h; intro capture j capture capture h i); omega))

lemma width (i : HFin n) :
    ((p.high hn).atTime i : ℝˢ) ≤ ((p.low hn).atTime i : ℝˢ) + ((m : ℝˢ)+1) / n := by
  change (highTime m n (hval i) : ℝˢ) ≤ (lowTime m n (hval i) : ℝˢ) + _
  (suffices q0 : ∀ {x6 : ℕ}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x6) → ∀ {x8 : ℕ}, ∀ (x9 : Fin x6), @LE.le ℝ _ (Nat.cast ((fun i => ((i + 1) * (x8 + 1) - 1) / x6) x9.val)) (Nat.cast ((fun i =>
     (i * (x8 + 1) + x6 - 1) / x6) x9.val) + (Nat.cast x8 + 1) / Nat.cast x6) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q16 := ieval (highTime m n) (hval i)
      have q17 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) (highTime m n) (hval i)
      have q30 := fun (q18 : ShelfModel.Stage) => have q28 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q18 m q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q19 (@Transfer.Prog.models_empty q18) q20 :);
        have q26 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q18 n q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q21 q23 q22 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ) (fun ρ i =>
        ((i + 1) * (ρ.1.2 + 1) - 1) / ρ.2) _ (Line (fixed ℕ)) _ q24 (@Transfer.Prog.rep_readType q18 _ _ _ _ (@Transfer.Prog.models_push q18 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q18) (@Transfer.tr_std q18 Type ℕ)) (@Transfer.tr_std q18 Type ℕ))) :); (Transfer.doneBase q18 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℕ) q26 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℕ) q28 :)
      let q43 := fixed ℝ
      let q45 := ieval (lowTime m n) (hval i)
      let q46 : (Hy ℝ) := hnatCast q45
      let q47 : (Hy ℝ) := hnatCast m + 1
      let q48 := q47 / hnatCast n
      have q49 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) (lowTime m n) (hval i)
      have q62 := fun (q50 : ShelfModel.Stage) => have q60 := (fun (q51 : ShelfModel.Sample → ℕ) (q52 : Rep q50 m q51) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q51 (@Transfer.Prog.models_empty q50) q52 :);
        have q58 := (fun (q53 : ShelfModel.Sample → ℕ) (q54 : Rep q50 n q53) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q53 q55 q54 :); have q57 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ) (fun ρ i =>
        (i * (ρ.1.2 + 1) + ρ.2 - 1) / ρ.2) _ (Line (fixed ℕ)) _ q56 (@Transfer.Prog.rep_readType q50 _ _ _ _ (@Transfer.Prog.models_push q50 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q50 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q50) (@Transfer.tr_std q50 Type ℕ)) (@Transfer.tr_std q50 Type ℕ))) :); (Transfer.doneBase q50 _ q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type ℕ) q58 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type ℕ) q60 :)
      have q69 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q47 (hnatCast n)
      have q70 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast m) 1
      have q91 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q89 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q88 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q86 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage m q9) => have q85 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Fin (q2
        (q7.run (q13.run i)))) (q15 : Rep q13.stage i q14) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q9 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q10 q13) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run (q13.run i))) q31 (Rep.reidx (Rep.reidx q3 q7) q13) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q32 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type ℕ) :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q34 (@Transfer.tr_std q13.stage Type ℕ) :); have q36 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr
        (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ))
        (highTime m n) (fun i => ⟨⟨PUnit.unit, ℕ⟩, ℕ⟩) (fun i i_1 => ((i_1 + 1) * (q9 (q13.run i) + 1) - 1) / q2 (q7.run (q13.run i))) q35 q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run
        (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q14 q37 q15 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 n i) _ q38 :); have q40 := (@Transfer.Prog.models_push q13.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
        (fixed ℕ)) (fixed ℕ)) (highTime m n)) (hval i) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, fun i_1 => ((i_1 + 1) * (q9 (q13.run i) + 1) - 1) / q2 (q7.run (q13.run i))⟩) (fun i => (q14 i).val) q36 q39 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => (((q14 i).val + 1) * (q9 (q13.run i) + 1) - 1) / q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q40) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q16) _ q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ (hnatCast q16) _
        (fun i => Nat.cast ((((q14 i).val + 1) * (q9 (q13.run i) + 1) - 1) / q2 (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) q42 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q32 :);
        have q64 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) (lowTime m n) (fun i => ⟨⟨PUnit.unit, ℕ⟩, ℕ⟩) (fun i i_1 => (i_1 * (q9 (q13.run i) + 1) + q2 (q7.run
        (q13.run i)) - 1) / q2 (q7.run (q13.run i))) q35 q63 :); have q65 := (@Transfer.Prog.models_push q13.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) (lowTime m n)) (hval i) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, fun i_1 => (i_1 * (q9 (q13.run i) + 1) + q2 (q7.run (q13.run i)) - 1) / q2 (q7.run (q13.run i))⟩) (fun i =>
        (q14 i).val) q64 q39 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q45 _ (fun i => ((q14 i).val * (q9 (q13.run i) + 1) + q2 (q7.run (q13.run i)) - 1) / q2 (q7.run (q13.run i)))
        (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q65) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q45) _ q66 :); have q68 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q43 _ q46 _ (fun i => Nat.cast (((q14 i).val * (q9 (q13.run i) + 1) + q2 (q7.run (q13.run i)) - 1) / q2 (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) q67 :);
        have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q31 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ (hnatCast m) _ (fun i => Nat.cast (q9 (q13.run i)))
        (@Transfer.Prog.models_empty q13.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ 1 _ (fun i => 1) q72 (@Transfer.tr_std q13.stage ℝ 1) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ q47 _
        (fun i => Nat.cast (q9 (q13.run i)) + 1) (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q73) :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q37 :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ (hnatCast n) _ (fun i => Nat.cast (q2 (q7.run (q13.run i)))) q74 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ q48 _ (fun i => (Nat.cast (q9
        (q13.run i)) + 1) / Nat.cast (q2 (q7.run (q13.run i)))) q68 (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q76) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q46 q48) _ q77 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ (q46 + q48) _ (fun i => Nat.cast (((q14 i).val * (q9 (q13.run i) + 1) + q2 (q7.run (q13.run i)) - 1) / q2 (q7.run (q13.run i))) + (Nat.cast (q9 (q13.run i)) + 1) / Nat.cast
        (q2 (q7.run (q13.run i)))) q44 q78 :); have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q79 :); have q83 := (fun (q81 : ShelfModel.Sample) => @q0 _ (q8 (q13.run q81)) (q9 (q13.run q81)) (q14 q81) :);
        (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q80 q83) :) :); (Transfer.discharge _ _ (HFin n) _ _ q12 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q86 :) :);
        (Transfer.dischargeProof _ _ _ hn _ q6 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q89 :)
      exact Transfer.doneClose _ _ q91); clear m p n hn width i; intro n hn m i)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), sub_mul, sub_le_iff_le_add']
  beta_reduce
  norm_cast
  have := Nat.div_mul_le_self ((i.val+1)*(m+1)-1) n
  have := (Nat.div_lt_iff_lt_mul hn).mp
    (Nat.lt_succ_self ((i.val*(m+1) + n-1)/n))
  rw [Nat.succ_mul] at this
  have := Nat.succ_mul i.val (m+1)
  rw [Nat.succ_eq_add_one] at this
  omega
