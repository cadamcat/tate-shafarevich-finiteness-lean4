-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Road

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

namespace Core
open Finset

theorem shift {U : Type} [Finite U] (A B L R : Finset U)
    (ab : ∀ i, i ∈ A → i ∉ B) (lr : ∀ i, i ∈ L → i ∉ R)
    (al : A.card = L.card) (br : B.card = R.card) :
    ∃ p : Equiv.Perm U, A.map p.toEmbedding = L ∧ B.map p.toEmbedding = R ∧
      (∀ i, i ∉ A → i ∉ B → i ∉ L → i ∉ R → p i = i) := by
  classical
  let a : A ≃ L := Fintype.equivOfCardEq (by simpa)
  let b : B ≃ R := Fintype.equivOfCardEq (by simpa)
  let f i := if m : i ∈ A then (a ⟨i,m⟩).val
    else if n : i ∈ B then (b ⟨i,n⟩).val else i
  obtain ⟨p,k⟩ := extend (fun i => i ∈ A ∨ i ∈ B ∨ (i ∉ L ∧ i ∉ R)) f (by
    intro i j hi hj
    have x (i : A) := (a i).property
    have y (i : B) := (b i).property
    unfold f
    split_ifs <;> intro e
    all_goals
      first
      | exact congr_arg Subtype.val (a.injective (Subtype.ext e))
      | exact congr_arg Subtype.val (b.injective (Subtype.ext e))
      | grind)
  refine ⟨p, eq_of_subset_of_card_le ?_ (by simp [al]),
    eq_of_subset_of_card_le ?_ (by simp [br]), ?_⟩
  · intro i m; obtain ⟨j,n,rfl⟩ := mem_map.mp m
    simp [k j (.inl n),f,n]
  · intro i m; obtain ⟨j,n,rfl⟩ := mem_map.mp m
    have e : j ∉ A := fun m => ab j m n
    simp [k j (.inr (.inl n)),f,n,e]
  · intro i n s l r; rw [k i (.inr (.inr ⟨l,r⟩))]; simp [f,n,s]

end Core

def apart (A B : Mask) := ∀ i, i ∈ A → i ∉ B

theorem shift (A B L R : Mask) (ab : apart A B) (lr : apart L R)
    (al : HFinset.card A = HFinset.card L)
    (br : HFinset.card B = HFinset.card R) :
    ∃ p, himage p A = L ∧ himage p B = R ∧
      ∀ i, i ∉ A → i ∉ B → i ∉ L → i ∉ R → p i = i := by
  unfold apart at *
  (suffices q0 : ∀ (capture : ℕ) (A B : Finset (Fin capture)), (∀ i ∈ A, i ∉ B) → ∀ (L R : Finset (Fin capture)), (∀ i ∈ L, i ∉ R) → Finset.card A = Finset.card L → Finset.card B = Finset.card R → ∃ p, Finset.map
     (Equiv.toEmbedding p) A = L ∧ Finset.map (Equiv.toEmbedding p) B = R ∧ ∀ i ∉ A, i ∉ B → i ∉ L → i ∉ R → DFunLike.coe p i = i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q24 := HFinset Col
      have q155 := fun (q1 : ShelfModel.Stage) => have q153 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q152 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q9.run i)))) (q11 : Rep q9.stage A q10) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q2 q3 q9))) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12 :); have q151 := (fun (q14 : Reidx q9.stage) (q15 : (i : ShelfModel.Sample) → Finset
        (Fin (q2 (q9.run (q14.run i))))) (q16 : Rep q14.stage B q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q9.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
        (Rep.reidx q3 q9) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q32 := (fun (q19 : NSA.Obj.El Col) (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q14.run
        (q20.run i))))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q14.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q9) q14) q20))) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q24 _ A _ (fun i => q10 (q14.run (q20.run i))) q23 (Rep.reidx (Rep.reidx q11 q14) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) Col _ q19 _ q21 q25 q22 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q24 _ B _ (fun i => q15 (q20.run i)) q23
        (Rep.reidx q16 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q29 :); (Transfer.tr_arrow _ _ _ _ q27
        (Transfer.tr_not _ _ q30) :) :); have q33 := (Transfer.tr_all Col _ (fun i => i ∈ A → i ∉ B) (fun i i_1 => i_1 ∈ q10 (q14.run i) → i_1 ∉ q15 i) q18 q32 :); have q150 := (fun (q34 : Reidx q14.stage)
        (q35 : ∀ (i : ShelfModel.Sample), ∀ i_1 ∈ q10 (q14.run (q34.run i)), i_1 ∉ q15 (q34.run i)) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q14.run (q34.run i)))))
        (@Transfer.Prog.models_empty q34.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q9) q14) q34))) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q36 :); have q149 := (fun (q38 : Reidx q34.stage) (q39 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q9.run (q14.run (q34.run
        (q38.run i))))))) (q40 : Rep q38.stage L q39) => have q41 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q14) q34) q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q9.run (q14.run
        (q34.run (q38.run i))))) (@Transfer.Prog.models_empty q38.stage) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2
        (q9.run (q14.run (q34.run (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage) q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q44 :); have q148 := (fun (q46 : Reidx q38.stage)
        (q47 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q9.run (q14.run (q34.run (q38.run (q46.run i)))))))) (q48 : Rep q46.stage R q47) => have q63 := (fun (q49 : NSA.Obj.El Col) (q50 : Reidx q46.stage)
        (q51 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q14.run (q34.run (q38.run (q46.run (q50.run i)))))))) (q52 : Rep q50.stage q49 q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q9.run
        (q14.run (q34.run (q38.run (q46.run (q50.run i))))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q41 q46) q50) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q14.run (q34.run (q38.run (q46.run (q50.run i)))))))) (@Transfer.Prog.models_empty q50.stage) q54 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q24 _ L _ (fun i => q39 (q46.run (q50.run i))) q55 (@Rep.reidx _ _ _ L _ (@Rep.reidx _ _ _ L q39 q40 q46) q50) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) Col _ q49 _ q51 q56 q52 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q24 _ R _ (fun i => q47 (q50.run i)) q55
        (@Rep.reidx _ _ _ R q47 q48 q50) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q49 _ q51 q59 q52 :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q60 :); (Transfer.tr_arrow _ _ _ _ q58
        (Transfer.tr_not _ _ q61) :) :); have q64 := (Transfer.tr_all Col _ (fun i => i ∈ L → i ∉ R) (fun i i_1 => i_1 ∈ q39 (q46.run i) → i_1 ∉ q47 i) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ q41 q46))) q63 :); have q147 := (fun (q65 : Reidx q46.stage) (q66 : ∀ (i : ShelfModel.Sample), ∀ i_1 ∈ q39 (q46.run (q65.run i)), i_1 ∉ q47
        (q65.run i)) => have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q9.run (q14.run (q34.run (q38.run (q46.run (q65.run i))))))) (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q41 q46) q65) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q14.run (q34.run
        (q38.run (q46.run (q65.run i)))))))) (@Transfer.Prog.models_empty q65.stage) q68 :); have q70 := (Rep.reidx (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (Rep.reidx q11 q14) q34) q38) q46) q65 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q24 _ A _ (fun i => q10 (q14.run (q34.run (q38.run (q46.run (q65.run i)))))) q69 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.card._proof_1 Col A) _ q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 Col L) _ (@Transfer.Prog.models_push _ _ _ q24 _ L _ _ q69 (@Rep.reidx _ _ _ L _
        (@Rep.reidx _ _ _ L q39 q40 q46) q65)) :); have q74 := (Transfer.tr_eq _ _ (HFinset.card A) (HFinset.card L) _ _ q72 q73 :); have q80 := (Rep.reidx (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _
        (@Rep.reidx _ _ _ B q15 q16 q34) q38) q46) q65 :); have q146 := (fun (q75 : Reidx q65.stage) (q76 : ∀ (i : ShelfModel.Sample), Finset.card (q10 (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run i))))))) = Finset.card (q39
        (q46.run (q65.run (q75.run i))))) => have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q9.run (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run i))))))))
        (@Transfer.Prog.models_empty q75.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q41 q46) q65) q75) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q77 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run i))))))))) (@Transfer.Prog.models_empty q75.stage) q78 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q24 _ B _ (fun i => q15 (q34.run (q38.run (q46.run (q65.run (q75.run i)))))) q79 (Rep.reidx q80 q75) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.card._proof_1 Col B) _ q81 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 Col R) _ (@Transfer.Prog.models_push _ _ _ q24 _ R _ _ q79 (@Rep.reidx _ _ _ R _
        (@Rep.reidx _ _ _ R q47 q48 q65) q75)) :); have q84 := (Transfer.tr_eq _ _ (HFinset.card B) (HFinset.card R) _ _ q82 q83 :); have q145 := (fun (q85 : Reidx q75.stage) (q86 : ∀ (i : ShelfModel.Sample), Finset.card (q15 (q34.run
        (q38.run (q46.run (q65.run (q75.run (q85.run i))))))) = Finset.card (q47 (q65.run (q75.run (q85.run i))))) => have q87 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q41 q46) q65) q75) q85 :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q9.run (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run i))))))))) (@Transfer.Prog.models_empty q85.stage) q87 :);
        have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run
        (q85.run i)))))))))) (@Transfer.Prog.models_empty q85.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run
        (q85.run i)))))))))) q90 q89 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q91 :); have q101 := (Rep.reidx (@Rep.reidx _ _ _ L _ (@Rep.reidx _ _ _ L _ (@Rep.reidx _ _ _ L q39 q40 q46) q65) q75) q85 :);
        have q138 := (fun (q93 : NSA.Obj.El (HPerm Col)) (q94 : Reidx q85.stage) (q95 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run (q94.run i)))))))))) ≃ Fin (q2 (q9.run (q14.run
        (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run (q94.run i))))))))))) (q96 : Rep q94.stage q93 q95) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q14.run (q34.run (q38.run
        (q46.run (q65.run (q75.run (q85.run (q94.run i))))))))))) (@Transfer.Prog.models_empty q94.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q94.stage)
        (@Rep.reidx _ _ _ _ _ q87 q94))) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm Col) _ q93 _ q95 q97 q96 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q24 _ A _ (fun i => q10 (q14.run
        (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run (q94.run i))))))))) q98 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ q70 q75) q85) q94) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _
        (@himage._proof_1 Col q93 A) _ q99 :); have q102 := (Transfer.tr_eq _ _ (himage q93 A) _ _ _ q100 (Rep.reidx q101 q94) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 Col q93 B) _
        (@Transfer.Prog.models_push _ _ _ q24 _ B _ _ q98 (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (Rep.reidx q80 q75) q85) q94)) :); have q104 := (Rep.reidx (@Rep.reidx _ _ _ R _ (@Rep.reidx _ _ _ R _
        (@Rep.reidx _ _ _ R q47 q48 q65) q75) q85) q94 :); have q105 := (Transfer.tr_eq _ _ (himage q93 B) _ _ _ q103 q104 :); have q135 := (fun (q106 : NSA.Obj.El Col) (q107 : Reidx q94.stage) (q108 : (i : ShelfModel.Sample) → Fin (q2
        (q9.run (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run (q94.run (q107.run i)))))))))))) (q109 : Rep q107.stage q106 q108) => have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2
        (q9.run (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run (q94.run (q107.run i))))))))))) (@Transfer.Prog.models_empty q107.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q87 q94) q107) :);
        have q111 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run
        (q94.run (q107.run i)))))))))))) (@Transfer.Prog.models_empty q107.stage) q111 :); have q113 := (Rep.reidx (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ q70 q75) q85) q94) q107 :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q24 _ A _ (fun i => q10 (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run (q94.run (q107.run i)))))))))) q112 q113 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q106 _ q108 q114 q109 :); have q116 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) q24 _ B _ (fun i => q15 (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run (q94.run (q107.run i))))))))) q112 (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (Rep.reidx q80 q75) q85) q94) q107) :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q106 _ q108 q117 q109 :); have q119 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) q24 _ L _ (fun i => q39 (q46.run (q65.run (q75.run (q85.run (q94.run (q107.run i))))))) q112 (@Rep.reidx _ _ _ L _ (Rep.reidx q101 q94) q107) :); have q121 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) Col _ q106 _ q108 q120 q109 :); have q122 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q24 _ R _ (fun i => q47 (q65.run (q75.run (q85.run
        (q94.run (q107.run i)))))) q112 (@Rep.reidx _ _ _ R _ q104 q107) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q106 _ q108 q123 q109 :); have q125 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run (q94.run (q107.run i)))))))))))) q112 q111 :);
        have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv Col Col) _ q93 _ (fun i => q95 (q107.run i)) q126 (Rep.reidx q96 q107) :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Col _ q106 _ q108 q127 q109 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 Col Col q93 q106) _ q128 :); have q130 := (Transfer.tr_eq _ _ (HEquiv.eval q93 q106) _ _ _ q129 q109 :);
        have q131 := (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q125) q130 :); have q132 := (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q122) q131 :); have q133 := (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q119) q132 :);
        (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q116) q133 :) :); have q136 := (Transfer.tr_all Col _ (fun i => i ∉ A → i ∉ B → i ∉ L → i ∉ R → HEquiv.eval q93 i = i) (fun i i_1 => i_1 ∉ q10 (q14.run (q34.run (q38.run (q46.run
        (q65.run (q75.run (q85.run (q94.run i)))))))) → i_1 ∉ q15 (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run (q94.run i))))))) → i_1 ∉ q39 (q46.run (q65.run (q75.run (q85.run (q94.run i))))) → i_1 ∉ q47 (q65.run (q75.run (q85.run
        (q94.run i)))) → DFunLike.coe (q95 i) i_1 = i_1) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q94.stage) (@Rep.reidx _ _ _ _ _ q87 q94))) q135 :);
        (Transfer.tr_and _ _ _ _ q102 (Transfer.tr_and _ _ _ _ q105 q136) :) :); have q139 := (@Transfer.tr_ex q85.stage (HPerm Col) (fun i => Fin (q2 (q9.run (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run i))))))))) ≃ Fin
        (q2 (q9.run (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run i)))))))))) (fun p => himage p A = L ∧ himage p B = R ∧ ∀ i ∉ A, i ∉ B → i ∉ L → i ∉ R → HEquiv.eval p i = i) (fun i p => Finset.map (Equiv.toEmbedding p)
        (q10 (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run i)))))))) = q39 (q46.run (q65.run (q75.run (q85.run i)))) ∧ Finset.map (Equiv.toEmbedding p) (q15 (q34.run (q38.run (q46.run (q65.run (q75.run
        (q85.run i))))))) = q47 (q65.run (q75.run (q85.run i))) ∧ ∀ i_1 ∉ q10 (q14.run (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run i))))))), i_1 ∉ q15 (q34.run (q38.run (q46.run (q65.run (q75.run (q85.run i)))))) → i_1 ∉ q39
        (q46.run (q65.run (q75.run (q85.run i)))) → i_1 ∉ q47 (q65.run (q75.run (q85.run i))) → DFunLike.coe p i_1 = i_1) q92 q138 :); have q143 := (fun (q140 : ShelfModel.Sample) => have q141 := (q35 (q38.run (q46.run (q65.run (q75.run
        (q85.run q140))))) :); (q0 _ _ _ q141 _ _ (q66 (q75.run (q85.run q140))) (q76 (q85.run q140)) (q86 q140) :) :); (Transfer.doneBase q85.stage _ (Transfer.finish _ _ q139 q143) :) :);
        (Transfer.dischargeProof _ _ _ br _ q84 q145 :) :); (Transfer.dischargeProof _ _ _ al _ q74 q146 :) :); (Transfer.dischargeProof _ _ _ lr _ q64 q147 :) :); (Transfer.discharge _ _ Mask _ _ q45 q148 :) :);
        (Transfer.discharge _ _ Mask _ _ q37 q149 :) :); (Transfer.dischargeProof _ _ _ ab _ q33 q150 :) :); (Transfer.discharge _ _ Mask _ _ q13 q151 :) :); (Transfer.discharge _ _ Mask _ _ q8 q152 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q153 :)
      exact Transfer.doneClose _ _ q155); clear A B L R ab lr al br; intro capture A B ab L R lr al br)
  exact Core.shift A B L R ab lr al br

/-- Deck rectangle setup: S vs T, A vs B, to shift second pair away. -/
structure Shape (S T A B : Mask) : Prop where
  s : S ⊆ deck
  t : T ⊆ deck
  a : A ⊆ deck
  b : B ⊆ deck
  ab : apart A B
  clearS : ∀ i ∈ S, i ∉ A ∧ i ∉ B
  clearT : ∀ i ∈ T, i ∉ A ∧ i ∉ B

/-- Transport toggles from deck to today's retirement blocks. -/
theorem Shape.shift {S T A B} (e : Shape S T A B) (i : Time) (w b) :
    let C := road (hval i+1) w b
    ∃ p : HPerm Col, (∀ j, j ∈ past (hval i) → p j = j) ∧
    himage p (S ∪ C) = S ∪ C ∧ himage p (T ∪ C) = T ∪ C ∧
    ∃ k, himage p A = left (hval i) k ∧ himage p B = rhs (hval i) k := by
  intro C
  let n := hval i
  have l : n < rounds := by unfold n; (suffices q0 : ∀ (capture : ℕ) (i : Fin capture), i.val < capture from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2
                                            (q4.run i))) (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                            (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ i _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds i) _ q8 :);
                                            have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                            ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) =>
                                            q0 (q2 (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                          exact Transfer.doneClose _ _ q20); clear i C n; intro capture i); exact i.isLt
  have nl : n+1 ≤ rounds := by (suffices q0 : ∀ (capture : ℕ), ∀ (x13 : Fin capture), (x13.val < capture) → @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x13.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) capture from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q26 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                                     (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                     have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ i _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds i) _ q8 :);
                                     have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                     (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11 :); have q25 := (fun (q13 : Reidx q4.stage)
                                     (q14 : ∀ (i : ShelfModel.Sample), (q5 (q13.run i)).val < q2 (q4.run (q13.run i))) => have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _
                                     (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q4) q13)) (@Rep.reidx _ _ _ i q5 q6 q13)) :);
                                     have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => (q5 (q13.run i)).val) (@Transfer.Prog.models_empty q13.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                     (fixed ℕ) _ 1 _ (fun i => 1) q16 (@Transfer.tr_std q13.stage ℕ 1) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q17 :);
                                     have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => (q5 (q13.run i)).val + 1) (@Transfer.Prog.models_empty q13.stage) q18 :); have q20 := (Transfer.Prog.models_push _
                                     (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run (q13.run i))) q19 (Rep.reidx (Rep.reidx q3 q4) q13) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q23 := (fun
                                     (q22 : ShelfModel.Sample) => q0 _ _ (q14 q22) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.dischargeProof _ _ _ l _ q12 q25 :) :); (Transfer.discharge _ _ Time _ _
                                     (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q26 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
                                   exact Transfer.doneClose _ _ q30); clear i C n l; intro capture i l); omega
  have size (D : Mask) (d : D ⊆ deck) : ∃ j : Size, HFinset.card D = hval j := by
    have v := deck_card
    (suffices q0 : ∀ (capture : ℕ), ∀ (x17 : Finset (Fin capture)), ∀ (x18 : Finset (Fin capture)), (∀ ⦃i : Fin capture⦄, i ∈ x17 → i ∈ x18) → ∀ (x20 : ℕ), (Finset.card x18 = x20) → @Exists (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x20 (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) (fun j => Finset.card x17 = j.val) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q42 := short + 1
        have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
          have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q71 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run i)))) (q10 : Rep q8.stage D q9) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :); have q70 := (fun (q13 : Reidx q8.stage)
          (q14 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run (q13.run i))))) (q15 : Rep q13.stage deck q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q8.run (q13.run i)))
          (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q8) q13) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q29 := (fun (q18 : NSA.Obj.El Col) (q19 : Reidx q13.stage)
          (q20 : (i : ShelfModel.Sample) → Fin (q2 (q8.run (q13.run (q19.run i))))) (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run
          (q13.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
          (Rep.reidx q3 q8) q13) q19))) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Col) _ D _ (fun i => q9 (q13.run (q19.run i))) q22 (Rep.reidx (Rep.reidx q10 q13) q19) :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q18 _ q20 q23 q21 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
          (HFinset Col) _ deck _ (fun i => q14 (q19.run i)) q22 (Rep.reidx q15 q19) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q18 _ q20 q26 q21 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2 ∈ ρ.1.2) _ _ q27 :); (Transfer.tr_arrow _ _ _ _ q25 q28 :) :); have q30 := (Transfer.tr_all Col _ (fun ⦃i⦄ => i ∈ D → i ∈ deck) (fun i ⦃i_1⦄ => i_1 ∈ q9 (q13.run i) → i_1 ∈ q14 i) q17 q29 :); have q69 := (fun
          (q31 : Reidx q13.stage) (q32 : ∀ (i : ShelfModel.Sample) ⦃i_1 : Fin (q2 (q8.run (q13.run (q31.run i))))⦄, i_1 ∈ q9 (q13.run (q31.run i)) → i_1 ∈ q14 (q31.run i)) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run (q13.run (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q13) q31))) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Col) _ deck _ (fun i => q14 (q31.run i)) q35
          (Rep.reidx q15 q31) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 Col deck) _ q36 :); have q67 := (fun (q33 : ShelfModel.Sample → ℕ) (q34 : Rep q31.stage short q33) => have q38 := (Transfer.tr_eq _ _
          (HFinset.card deck) _ _ _ q37 q34 :); have q66 := (fun (q39 : Reidx q31.stage) (q40 : ∀ (i : ShelfModel.Sample), Finset.card (q14 (q31.run (q39.run i))) = q33 (q39.run i)) => have q41 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat short 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ _ q33 q34 q39))
          (@Transfer.tr_std _ ℕ _)) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i => q33 (q39.run i) + 1) (@Transfer.Prog.models_empty q39.stage) q41 :); have q44 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q43 :); have q61 := (fun (q45 : NSA.Obj.El Size) (q46 : Reidx q39.stage) (q47 : (i : ShelfModel.Sample) → Fin (q33 (q39.run (q46.run i)) + 1)) (q48 : Rep q46.stage q45 q47) =>
          have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q8.run (q13.run (q31.run (q39.run (q46.run i)))))) (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q13) q31) q39) q46) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run (q13.run (q31.run (q39.run (q46.run i))))))) (@Transfer.Prog.models_empty q46.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
          (HFinset Col) _ D _ (fun i => q9 (q13.run (q31.run (q39.run (q46.run i))))) q51 (@Rep.reidx _ _ _ D _ (@Rep.reidx _ _ _ D _ (@Rep.reidx _ _ _ D _ (Rep.reidx q10 q13) q31) q39) q46) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.card._proof_1 Col D) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i => q33 (q39.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx
          (Rep.reidx q34 q39) q46) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q54 (@Transfer.tr_std q46.stage ℕ 1) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat short 1) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i => q33 (q39.run (q46.run i)) + 1) (@Transfer.Prog.models_empty q46.stage) q56 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q42) _ q45 _ q47 q57 q48 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q42 q45) _ q58 :); (Transfer.tr_eq _ _ (HFinset.card D)
          (hval q45) _ _ q53 q59 :) :); have q62 := (@Transfer.tr_ex q39.stage Size (fun i => Fin (q33 (q39.run i) + 1)) (fun j => HFinset.card D = hval j) (fun i j => Finset.card (q9 (q13.run (q31.run (q39.run i)))) = j.val) q44 q61 :);
          have q64 := (fun (q63 : ShelfModel.Sample) => q0 _ _ _ (q32 (q39.run q63)) _ (q40 q63) :); (Transfer.doneBase q39.stage _ (Transfer.finish _ _ q62 q64) :) :); (Transfer.dischargeProof _ _ _ v _ q38 q66 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31.stage Type ℕ) q67 :) :); (Transfer.dischargeProof _ _ _ d _ q30 q69 :) :); (Transfer.discharge _ _ Mask _ _ q12 q70 :) :); (Transfer.discharge _ _ Mask _ _ q7 q71 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q72 :)
        exact Transfer.doneClose _ _ q74); clear D d v; intro capture D capture d capture v)
    exact ⟨⟨_,(Finset.card_le_card d).trans_lt (by omega)⟩,rfl⟩
  obtain ⟨s,sa⟩ := size _ e.a
  obtain ⟨r,rb⟩ := size _ e.b
  let k := ipair s r
  obtain ⟨p,a,g,f⟩ := Kayak.shift A B _ _ e.ab (blocks n k).2.2
    (by rw [(blocks_card l k).1]; simpa [k]) (by rw [(blocks_card l k).2]; simpa [k])
  have fixed j (na : j ∉ A) (nb : j ∉ B)
      (np : j ∉ past (n+1) \ past n) : p j = j :=
    f j na nb (fun m => np ((blocks n k).1 m)) (fun m => np ((blocks n k).2.1 m))
  have imm (D : Mask) (d : D ⊆ deck) (c : ∀ j ∈ D, j ∉ A ∧ j ∉ B) :
      himage p (D ∪ C) = D ∪ C := by
    have x : ∀ j ∈ D ∪ C, p j = j := by
      intro j m
      rcases HFinset.mem_union.mp m with u|u
      · exact fixed j (c j u).1 (c j u).2 (fun h => deck_clear (d u) _ (HFinset.mem_sdiff.mp h).1)
      · obtain ⟨v,z⟩ := clear_road nl u
        exact fixed j (fun h => v (e.a h)) (fun h => v (e.b h))
          (fun h => z (HFinset.mem_sdiff.mp h).1)
    (suffices q0 : ∀ (capture : ℕ), ∀ (x29 : Finset (Fin capture)), ∀ (x30 : Finset (Fin capture)), ∀ (x31 : Fin capture ≃ Fin capture), (∀ (j : Fin capture), (@Membership.mem (Fin capture) (Finset (Fin capture)) _ (@Union.union (Finset
       (Fin capture)) (@Finset.instUnion (Fin capture) (fun a b => Classical.propDecidable (a = b))) x29 x30) j) → DFunLike.coe x31 j = j) → @Eq (Finset (Fin capture)) (@Finset.map (Fin capture) (Fin capture) (Equiv.toEmbedding x31)
       (@Union.union (Finset (Fin capture)) (@Finset.instUnion (Fin capture) (fun a b => Classical.propDecidable (a = b))) x29 x30)) (@Union.union (Finset (Fin capture)) (@Finset.instUnion (Fin capture) (fun a b => Classical.propDecidable
       (a = b))) x29 x30) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q32 := HFinset Col
        have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
          have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q62 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run i)))) (q10 : Rep q8.stage D q9) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :); have q61 := (fun (q13 : Reidx q8.stage)
          (q14 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run (q13.run i))))) (q15 : Rep q13.stage (road (hval i + 1) w b) q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ cols _ (fun i => q2 (q8.run
          (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q8) q13) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin
          (q2 (q8.run (q13.run i)))) q18 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q19 :); have q60 := (fun (q21 : Reidx q13.stage) (q22 : (i : ShelfModel.Sample) → Fin (q2 (q8.run (q13.run
          (q21.run i)))) ≃ Fin (q2 (q8.run (q13.run (q21.run i))))) (q23 : Rep q21.stage p q22) => have q44 := (fun (q24 : NSA.Obj.El Col) (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → Fin (q2 (q8.run (q13.run (q21.run
          (q25.run i)))))) (q27 : Rep q25.stage q24 q26) => have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q13) q21) q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ cols _ (fun i => q2 (q8.run
          (q13.run (q21.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run (q13.run (q21.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q32 _ D _ (fun i => q9
          (q13.run (q21.run (q25.run i)))) q31 (@Rep.reidx _ _ _ D _ (@Rep.reidx _ _ _ D _ (@Rep.reidx _ _ _ D q9 q10 q13) q21) q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q32 _ C _ (fun i => q14 (q21.run
          (q25.run i))) q33 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q14 q15 q21) q25) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 Col D C) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
          Finset ρ.2) q32 _ (D ∪ C) _ (fun (x64 : ShelfModel.Sample) => @Union.union (Finset (Fin (q2 (q8.run (q13.run (q21.run (q25.run x64))))))) (@Finset.instUnion (Fin (q2 (q8.run (q13.run (q21.run (q25.run x64)))))) (fun a b =>
          Classical.propDecidable (a = b))) (q9 (q13.run (q21.run (q25.run x64)))) (q14 (q21.run (q25.run x64)))) q31 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q24 _ q26 q36 q27 :);
          have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run (q13.run (q21.run
          (q25.run i)))))) q31 q30 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv Col Col) _ p _ (fun i => q22 (q25.run i)) q39 (Rep.reidx q23 q25) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) Col _ q24 _ q26 q40 q27 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 Col Col p q24) _ q41 :); have q43 := (Transfer.tr_eq _ _ (HEquiv.eval p q24) _ _ _ q42 q27 :);
          (Transfer.tr_arrow _ _ _ _ q38 q43 :) :); have q45 := (Transfer.tr_all Col _ (fun j => j ∈ D ∪ C → HEquiv.eval p j = j) (fun (x54 : ShelfModel.Sample) => fun (j : Fin (q2 (q8.run (q13.run (q21.run x54))))) => (@Membership.mem (Fin
          (q2 (q8.run (q13.run (q21.run x54))))) (Finset (Fin (q2 (q8.run (q13.run (q21.run x54)))))) _ (@Union.union (Finset (Fin (q2 (q8.run (q13.run (q21.run x54)))))) (@Finset.instUnion (Fin (q2 (q8.run (q13.run (q21.run x54)))))
          (fun a b => Classical.propDecidable (a = b))) (q9 (q13.run (q21.run x54))) (q14 (q21.run x54))) j) → DFunLike.coe (q22 x54) j = j) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q13) q21))) q44 :); have q59 := (fun (q46 : Reidx q21.stage) (q47 : ∀ (x56 : ShelfModel.Sample), ∀ (j : Fin (q2 (q8.run (q13.run (q21.run
          (q46.run x56)))))), (@Membership.mem (Fin (q2 (q8.run (q13.run (q21.run (q46.run x56)))))) (Finset (Fin (q2 (q8.run (q13.run (q21.run (q46.run x56))))))) _ (@Union.union (Finset (Fin (q2 (q8.run (q13.run (q21.run
          (q46.run x56))))))) (@Finset.instUnion (Fin (q2 (q8.run (q13.run (q21.run (q46.run x56)))))) (fun a b => Classical.propDecidable (a = b))) (q9 (q13.run (q21.run (q46.run x56)))) (q14 (q21.run (q46.run x56)))) j) → DFunLike.coe
          (q22 (q46.run x56)) j = j) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run (q13.run (q21.run (q46.run i)))))) (@Transfer.Prog.models_empty q46.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q13) q21) q46))) :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm Col) _ p _ (fun i => q22 (q46.run i)) q48 (@Rep.reidx _ _ _ p q22 q23 q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q32 _ D _ (fun i =>
          q9 (q13.run (q21.run (q46.run i)))) q48 (@Rep.reidx _ _ _ D _ (@Rep.reidx _ _ _ D _ (@Rep.reidx _ _ _ D q9 q10 q13) q21) q46) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q32 _ C _ (fun i => q14 (q21.run
          (q46.run i))) q50 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q14 q15 q21) q46) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 Col D C) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
          Finset ρ.1.2) q32 _ (D ∪ C) _ (fun (x62 : ShelfModel.Sample) => @Union.union (Finset (Fin (q2 (q8.run (q13.run (q21.run (q46.run x62))))))) (@Finset.instUnion (Fin (q2 (q8.run (q13.run (q21.run (q46.run x62)))))) (fun a b =>
          Classical.propDecidable (a = b))) (q9 (q13.run (q21.run (q46.run x62)))) (q14 (q21.run (q46.run x62)))) q49 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 Col p (D ∪ C)) _ q53 :);
          have q55 := (Transfer.tr_eq _ _ (himage p (D ∪ C)) _ _ _ q54 q52 :); have q57 := (fun (q56 : ShelfModel.Sample) => q0 _ _ _ _ (q47 q56) :); (Transfer.doneBase q46.stage _ (Transfer.finish _ _ q55 q57) :) :);
          (Transfer.dischargeProof _ _ _ x _ q45 q59 :) :); (Transfer.discharge _ _ (HPerm Col) _ _ q20 q60 :) :); (Transfer.discharge _ _ Mask _ _ q12 q61 :) :); (Transfer.discharge _ _ Mask _ _ q7 q62 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :)
        exact Transfer.doneClose _ _ q65); clear p a g f fixed D d c x; intro capture D capture p x)
    exact Finset.eq_of_subset_of_card_le (by
      intro j m
      obtain ⟨i,u,rfl⟩ := Finset.mem_map.mp m
      simpa only [Equiv.coe_toEmbedding,x i u] using u)
      (by simp)
  exact ⟨p,fun j h => fixed j (fun m => deck_clear (e.a m) _ h)
    (fun m => deck_clear (e.b m) _ h) (fun m => (HFinset.mem_sdiff.mp m).2 h),
    imm S e.s e.clearS, imm T e.t e.clearT,k,a,g⟩
