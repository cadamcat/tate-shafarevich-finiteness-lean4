-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

namespace FiniteEnum

section
variable {A : Type*} (s : Finset A)

abbrev Seq := Fin s.card
def equiv : Seq s ≃ s := s.equivFin.symm
def emb : Seq s ↪ A := ⟨fun i => equiv s i,Subtype.val_injective.comp (equiv s).injective⟩

theorem emb_mem (i) : emb s i ∈ s := (equiv s i).2
theorem hits {a} (h : a ∈ s) : ∃ i, emb s i = a :=
  ⟨(equiv s).symm ⟨a,h⟩, by simp [emb]⟩
end

variable {I : Obj} (s : HFinset I)

def idx : Obj.{0} := Transfer.Prog.readType ((ρ : ((_ : PUnit.{1}) × Type _)) × Finset (delta% ρ.2)) (fun ρ => Seq (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Finset (delta% ρ.2)) (HFinset I)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) s)
def atIdx : idx s ⟶ᵢ I := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type _) × Finset (delta% ρ.2)) (fun ρ => Seq (delta% ρ.2) → (delta% (delta% ρ.1).2)) (fun ρ i => DFunLike.coe (emb (delta% ρ.2)) i) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type _) (fun ρ => Finset (delta% ρ.2)) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) s) (Arr (idx s) I) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q14 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i)))
                                 (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                 have q8 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Seq ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _
                                 (fun ρ => Type) (GermKit.U.standard Type) _ (idx s) _ (fun i => Seq (q5 i)) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                 (Type _)) _ I _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (@Transfer.Prog.fits q4.stage
                                 ((ρ : (_ : PUnit.{1}) × Type _) × Finset ρ.2) (fun ρ => Seq ρ.2 → ρ.1.2) (fun ρ i => DFunLike.coe (emb ρ.2) i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Finset ρ.2) (HFinset I)
                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) s) (Arr (idx s) I) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q12 :);
                                 (Transfer.doneBase q4.stage _ q13 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                                 (@Transfer.Prog.models_empty q1) q3)) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q16 :)
                               exact Transfer.doneClose _ _ q18))

instance : HFinite (idx s) := by (suffices q0 : ∀ {I : Type u_1} (s : Finset I), Finite (Seq s) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q15 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                       (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i))
                                       (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _
                                       (fun ρ => Seq ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (idx s) _ (fun i => Seq (q5 i)) (@Transfer.Prog.models_empty q4.stage) q9 :);
                                       have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q10 :); have q13 := (fun (q12 : ShelfModel.Sample) => @q0 (q2 (q4.run q12)) (q5 q12) :); have q14 := (Transfer.finish _ _
                                       (Transfer.tr_fact (IsHFinite (idx s)) _ q11) q13 :); (Transfer.doneBase q4.stage _ q14 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                       (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q17 :)
                                     exact Transfer.doneClose _ _ q19); clear I s instHFiniteIdx; intro I s); infer_instance
instance (G : Scale) [G.Light s] : G.Small (idx s) := by
  have e : hcard (idx s) = HFinset.card s := by (suffices q0 : ∀ {I : Type u_1} (s : Finset I), Nat.card (Seq s) = Finset.card s from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q17 := (fun (q4 : Reidx q1)
                                                      (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
                                                      (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q5 q7 q6 :);
                                                      have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Seq ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (idx s) _ (fun i => Seq
                                                      (q5 i)) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (idx s)) _ q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (@HFinset.card._proof_1 I s) _ q8 :); have q13 := (Transfer.tr_eq _ _ (hcard (idx s)) (HFinset.card s) _ _ q11 q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => @q0 (q2 (q4.run q14))
                                                      (q5 q14) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q13 q15) :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q19 :)
                                                    exact Transfer.doneClose _ _ q21); rename_i qc0; clear I s instSmallIdxOfLight qc0; intro I s); simp [Seq]
  exact ⟨inferInstance, e.symm ▸ G.light_mod s⟩

theorem inj : Function.Injective (atIdx s) := by
  intro i j; (suffices q0 : ∀ {I : Type u_1} (s : Finset I) ⦃i j : Seq s⦄, (fun i => DFunLike.coe (emb s) i) i = (fun i => DFunLike.coe (emb s) i) j → i = j from (by
                 set_option backward.isDefEq.respectTransparency false in
                 let q13 := idx s
                 have q42 := fun (q25 : ShelfModel.Stage) => have q40 := (fun (q26 : ShelfModel.Sample → Type u_1) (q27 : Rep q25 I q26) => have q38 := (fun (q28 : Reidx q25) (q29 : (i : ShelfModel.Sample) → Finset (q26 (q28.run i)))
                   (q30 : Rep q28.stage s q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q26 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q27 q28) :);
                   have q32 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q29 q31 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Seq ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                   Type) (GermKit.U.standard Type) _ q13 _ (fun i => Seq (q29 i)) (@Transfer.Prog.models_empty q28.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i =>
                   q26 (q28.run i)) q34 (Rep.reidx q27 q28) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (@Transfer.Prog.fits q28.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2)
                   (fun ρ => Seq ρ.2 → ρ.1.2) (fun ρ i => DFunLike.coe (emb ρ.2) i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
                   (Type u_1)) Transfer.Prog.empty I) s) (Arr q13 I) (fun i => ⟨⟨PUnit.unit, q26 (q28.run i)⟩, q29 i⟩) q32 q36 :); (Transfer.doneBase q28.stage _ q37 :) :); (Transfer.discharge _ _ (HFinset I) _ _
                   (@Transfer.Prog.rep_readType q25 _ _ _ _ (@Transfer.Prog.models_push q25 (PUnit.{1}) _ _ _ I _ q26 (@Transfer.Prog.models_empty q25) q27)) q38 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type (u_1 + 1)) (Type u_1)) q40 :)
                 have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q57 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i)))
                   (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                   have q8 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Seq ρ.2) _ _ q8 :); have q56 := (fun (q10 : Reidx q4.stage)
                   (q11 : (i : ShelfModel.Sample) → Seq (q5 (q10.run i))) (q12 : Rep q10.stage i q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q10.run i)))
                   (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q10.run i)) q14 (Rep.reidx q6 q10) :);
                   have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Seq ρ.2) _ _ q15 :); have q55 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Seq (q5 (q10.run (q17.run i)))) (q19 : Rep q17.stage j q18) =>
                   have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx
                   (Rep.reidx q3 q4) q10) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q10.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q6 q10) q17) :);
                   have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Seq ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => Seq (q5 (q10.run (q17.run i))))
                   (@Transfer.Prog.models_empty q17.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q10.run (q17.run i)))) q23 (Rep.reidx (Rep.reidx
                   (Rep.reidx q3 q4) q10) q17) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q21 :); have q44 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : PUnit.{1}) × Type) × Type u_1) (fun ρ =>
                   ρ.1.2 → ρ.2) (Arr q13 I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q13) I)
                   (atIdx s) (fun i => ⟨⟨PUnit.unit, Seq (q5 (q10.run (q17.run i)))⟩, q2 (q4.run (q10.run (q17.run i)))⟩) (fun i i_1 => DFunLike.coe (emb (q5 (q10.run (q17.run i)))) i_1) q24 q43 :); have q45 := (Transfer.Prog.models_push _
                   (fun ρ => ρ.1.1.2) q13 _ i _ (fun i => q11 (q17.run i)) q44 (Rep.reidx q12 q17) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q13 I (atIdx s) i) _ q45 :); have q47 := (Transfer.Prog.models_push _
                   (fun ρ => ρ.1.1.2) q13 _ j _ q18 q44 q19 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q13 I (atIdx s) j) _ q47 :); have q49 := (Transfer.tr_eq _ _ (ieval (atIdx s) i) (ieval
                   (atIdx s) j) _ _ q46 q48 :); have q50 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q12 q17) q19 :); have q53 := (fun (q51 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q17.run q51)))) (q5 (q10.run (q17.run q51))) (q11
                   (q17.run q51)) (q18 q51) :); have q54 := (Transfer.finish _ _ (Transfer.tr_arrow _ _ _ _ q49 q50) q53 :); (Transfer.doneBase q17.stage _ q54 :) :); (Transfer.discharge _ _ q13 _ _ q16 q55 :) :);
                   (Transfer.discharge _ _ q13 _ _ q9 q56 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                   (@Transfer.Prog.models_empty q1) q3)) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q59 :)
                 exact Transfer.doneClose _ _ q61); clear I s inj i j; intro I s i j); exact fun h => (emb s).injective h

theorem mem (i) : atIdx s i ∈ s := by (suffices q0 : ∀ {I : Type u_1} (s : Finset I) (i : Seq s), (fun i => DFunLike.coe (emb s) i) i ∈ s from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q13 := idx s
                                          have q36 := fun (q19 : ShelfModel.Stage) => have q34 := (fun (q20 : ShelfModel.Sample → Type u_1) (q21 : Rep q19 I q20) => have q32 := (fun (q22 : Reidx q19) (q23 : (i : ShelfModel.Sample) → Finset
                                            (q20 (q22.run i))) (q24 : Rep q22.stage s q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q20 (q22.run i))
                                            (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q21 q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q23 q25 q24 :);
                                            have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Seq ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => Seq (q23 i))
                                            (@Transfer.Prog.models_empty q22.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q20 (q22.run i)) q28
                                            (Rep.reidx q21 q22) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q31 := (@Transfer.Prog.fits q22.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2)
                                            (fun ρ => Seq ρ.2 → ρ.1.2) (fun ρ i => DFunLike.coe (emb ρ.2) i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                            Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) s) (Arr q13 I) (fun i => ⟨⟨PUnit.unit, q20 (q22.run i)⟩, q23 i⟩) q26 q30 :); (Transfer.doneBase q22.stage _ q31 :) :);
                                            (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q19 _ _ _ _ (@Transfer.Prog.models_push q19 (PUnit.{1}) _ _ _ I _ q20 (@Transfer.Prog.models_empty q19) q21)) q32 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type (u_1 + 1)) (Type u_1)) q34 :)
                                          have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q48 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                            (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i))
                                            (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _
                                            (fun ρ => Seq ρ.2) _ _ q8 :); have q47 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Seq (q5 (q10.run i))) (q12 : Rep q10.stage i q11) => have q14 := (Transfer.Prog.models_push _
                                            (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                            have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q10.run i)) q14 (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                            Seq ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => Seq (q5 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q16 :);
                                            have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q10.run i))) q17 (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                            have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q15 :); have q38 := (@Transfer.Prog.models_push q10.stage ((_ : (_ : PUnit.{1}) × Type) × Type u_1) (fun ρ =>
                                            ρ.1.2 → ρ.2) (Arr q13 I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                            (GermKit.U.standard Type) Transfer.Prog.empty q13) I) (atIdx s) (fun i => ⟨⟨PUnit.unit, Seq (q5 (q10.run i))⟩, q2 (q4.run (q10.run i))⟩) (fun i i_1 => DFunLike.coe (emb (q5
                                            (q10.run i))) i_1) q18 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q13 _ i _ q11 q38 q12 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q13 I
                                            (atIdx s) i) _ q39 :); have q41 := (@Transfer.Prog.models_push q10.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1)
                                            (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) s) (ieval (atIdx s) i) (fun i => ⟨⟨PUnit.unit, q2 (q4.run
                                            (q10.run i))⟩, q5 (q10.run i)⟩) (fun i => DFunLike.coe (emb (q5 (q10.run i))) (q11 i)) q15 q40 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q41 :); have q45 := (fun
                                            (q43 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run q43))) (q5 (q10.run q43)) (q11 q43) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q42 q45) :) :);
                                            (Transfer.discharge _ _ q13 _ _ q9 q47 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                                            (@Transfer.Prog.models_empty q1) q3)) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q50 :)
                                          exact Transfer.doneClose _ _ q52); clear I s mem i; intro I s i); exact emb_mem ..

theorem cover {a} (h : a ∈ s) : ∃ i, atIdx s i = a := by (suffices q0 : ∀ {I : Type u_1} (s : Finset I) {a : I}, a ∈ s → ∃ i, (fun i => DFunLike.coe (emb s) i) i = a from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             let q20 := idx s
                                                             have q47 := fun (q30 : ShelfModel.Stage) => have q45 := (fun (q31 : ShelfModel.Sample → Type u_1) (q32 : Rep q30 I q31) => have q43 := (fun (q33 : Reidx q30)
                                                               (q34 : (i : ShelfModel.Sample) → Finset (q31 (q33.run i))) (q35 : Rep q33.stage s q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                                               (Type u_1)) _ I _ (fun i => q31 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q32 q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
                                                               (HFinset I) _ s _ q34 q36 q35 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Seq ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                               (GermKit.U.standard Type) _ q20 _ (fun i => Seq (q34 i)) (@Transfer.Prog.models_empty q33.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                               (GermKit.U.standard (Type u_1)) _ I _ (fun i => q31 (q33.run i)) q39 (Rep.reidx q32 q33) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :);
                                                               have q42 := (@Transfer.Prog.fits q33.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => Seq ρ.2 → ρ.1.2) (fun ρ i => DFunLike.coe (emb ρ.2) i) (Transfer.Prog.push
                                                               ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) s)
                                                               (Arr q20 I) (fun i => ⟨⟨PUnit.unit, q31 (q33.run i)⟩, q34 i⟩) q37 q41 :); (Transfer.doneBase q33.stage _ q42 :) :); (Transfer.discharge _ _ (HFinset I) _ _
                                                               (@Transfer.Prog.rep_readType q30 _ _ _ _ (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ I _ q31 (@Transfer.Prog.models_empty q30) q32)) q43 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type (u_1 + 1)) (Type u_1)) q45 :)
                                                             have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q60 := (fun (q4 : Reidx q1)
                                                               (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q58 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run
                                                               (q7.run i))) (q9 : Rep q7.stage a q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q7.run i)))
                                                               (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5
                                                               (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ a _ q8 q11 q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                               ρ.2 ∈ ρ.1.2) _ _ q12 :); have q57 := (fun (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample), q8 (q14.run i) ∈ q5 (q7.run (q14.run i))) =>
                                                               have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q7.run (q14.run i))))
                                                               (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _
                                                               (fun i => q5 (q7.run (q14.run i))) q16 (Rep.reidx (Rep.reidx q6 q7) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Seq ρ.2) _ _ q17 :); have q53 := (fun
                                                               (q19 : Obj.El q20) (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → Seq (q5 (q7.run (q14.run (q21.run i))))) (q23 : Rep q21.stage q19 q22) => have q24 := (Rep.reidx
                                                               (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) q21 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run
                                                               (q7.run (q14.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5
                                                               (q7.run (q14.run (q21.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q14) q21) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Seq ρ.2) _ _ q26 :);
                                                               have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => Seq (q5 (q7.run (q14.run (q21.run i)))))
                                                               (@Transfer.Prog.models_empty q21.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q7.run
                                                               (q14.run (q21.run i))))) q28 q24 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q26 :); have q49 := (@Transfer.Prog.models_push q21.stage
                                                               ((_ : (_ : PUnit.{1}) × Type) × Type u_1) (fun ρ => ρ.1.2 → ρ.2) (Arr q20 I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1))
                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q20) I) (atIdx s) (fun i => ⟨⟨PUnit.unit, Seq (q5 (q7.run (q14.run
                                                               (q21.run i))))⟩, q2 (q4.run (q7.run (q14.run (q21.run i))))⟩) (fun i i_1 => DFunLike.coe (emb (q5 (q7.run (q14.run (q21.run i))))) i_1) q29 q48 :);
                                                               have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q19 _ q22 q49 q23 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 I
                                                               (atIdx s) q19) _ q50 :); (Transfer.tr_eq _ _ (ieval (atIdx s) q19) _ _ _ q51 (Rep.reidx (Rep.reidx q9 q14) q21) :) :); have q54 := (@Transfer.tr_ex q14.stage q20 (fun i => Seq
                                                               (q5 (q7.run (q14.run i)))) (fun i => ieval (atIdx s) i = a) (fun i i_1 => DFunLike.coe (emb (q5 (q7.run (q14.run i)))) i_1 = q8 (q14.run i)) q18 q53 :);
                                                               have q56 := (Transfer.finish _ _ q54 (fun (q55 : ShelfModel.Sample) => q0 _ (q15 q55)) :); (Transfer.doneBase q14.stage _ q56 :) :);
                                                               (Transfer.dischargeProof _ _ _ h _ q13 q57 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q58 :) :); (Transfer.discharge _ _ (HFinset I) _ _
                                                               (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q60 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q62 :)
                                                             exact Transfer.doneClose _ _ q64); clear I s cover a h; intro I s a h); exact hits s h
