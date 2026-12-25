-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Unique

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open Classical

def spark {F : Frame} (v : V F) (j : (letters F).Key) : Assign (temper v j) :=
  Pi.single j (.id _)

@[simp] theorem spark_self {F : Frame} (v : V F) (j : (letters F).Key) :
    spark v j j = .id _ := by simp [spark]

variable {z : Input} {ω : Oracle.Eye}

/-- Free assignment on one variable. -/
def coal (v : Mode z) (j : Key (abc z)) : Firing (fuel v j) := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Alphabet.Key (letters (delta% (delta% ρ.1).2))) (fun ρ => Assign (temper
  (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => spark (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Alphabet.Key (letters (delta% (delta% ρ.1).2))) (keys
  (abc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) j) (firings (fuel v j)) (by
                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                    have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q23 := (fun (q4 : Reidx q1)
                                                                      (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                                      (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q7 :);
                                                                      have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :);
                                                                      have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q9 :); have q21 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Alphabet.Key
                                                                      (letters (q2 (q4.run (q11.run i))))) (q13 : Rep q11.stage j q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
                                                                      (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V)
                                                                      (modes z) _ v _ (fun i => q5 (q11.run i)) q14 (@Rep.reidx _ _ _ v q5 q6 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) (keys
                                                                      (abc z)) _ j _ q12 q15 q13 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v j) _ q16 :); have q18 := (@Transfer.Prog.models_push q11.stage
                                                                      ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                      (fixed Frame) Transfer.Prog.empty z.f) (fuel v j) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run i))⟩) (fun i => temper (q5 (q11.run i)) (q12 i)) q14 q17 :);
                                                                      have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q18 :); have q20 := (@Transfer.Prog.fits q11.stage
                                                                      ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Alphabet.Key (letters ρ.1.2)) (fun ρ => Assign (temper ρ.1.2 ρ.2)) (fun ρ => spark ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                      ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key (letters ρ.1.2)) (keys (abc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                                                                      Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) j) (firings (fuel v j)) (fun i => ⟨⟨⟨PUnit.unit, q2
                                                                      (q4.run (q11.run i))⟩, q5 (q11.run i)⟩, q12 i⟩) q16 q19 :); (Transfer.doneBase q11.stage _ q20 :) :); (Transfer.discharge _ _ (keys (abc z)) _ _ q10 q21 :) :);
                                                                      (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                                      (@Transfer.Prog.models_empty q1) q3)) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q25 :)
                                                                    exact Transfer.doneClose _ _ q27))

theorem free_coal (ω : Oracle.Eye) (v : Mode z) {j} (h : (stock z).OpenKey j) :
    (coal v j).Free ω v {j} := by
  have a := mirror_fuel ω v h
  refine ⟨a,⟨a.ready,fun i k => ?_⟩,fun q b => ?_⟩
  · by_cases e : i = j
    · subst i
      rw [show (coal v j).send v j = Link.refl _ from by (suffices q0 : ∀ (capture : Frame), ∀ (x9 : Option capture.K.V), ∀ {x10 : Alphabet.Key (letters capture)}, @Eq (Slab.Hom (temper x9 x10) (temper x9 x10)) (spark x9 x10 x10)
                                                            (AddMonoidHom.id (temper x9 x10).A) from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             let q14 := fuel v j
                                                             have q44 := fun (q20 : ShelfModel.Stage) => have q42 := (fun (q21 : ShelfModel.Sample → Frame) (q22 : Rep q20 z.f q21) => have q40 := (fun (q23 : Reidx q20)
                                                               (q24 : (i : ShelfModel.Sample) → Option (q21 (q23.run i)).K.V) (q25 : Rep q23.stage v q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
                                                               (abc z) _ (fun i => letters (q21 (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _
                                                               (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx q20 _ _ z.f q21 q22 q23))) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               Alphabet.Key ρ.2) _ _ q26 :); have q38 := (fun (q28 : Reidx q23.stage) (q29 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q21 (q23.run (q28.run i)))))
                                                               (q30 : Rep q28.stage j q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q21 (q23.run (q28.run i)))
                                                               (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q22 q23) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q24
                                                               (q28.run i)) q31 (@Rep.reidx _ _ _ v q24 q25 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) (keys (abc z)) _ j _ q29 q32 q30 :);
                                                               have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v j) _ q33 :); have q35 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab
                                                               (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q14 (fun i => ⟨PUnit.unit, q21 (q23.run
                                                               (q28.run i))⟩) (fun i => temper (q24 (q28.run i)) (q29 i)) q31 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q35 :);
                                                               have q37 := (@Transfer.Prog.fits q28.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Alphabet.Key (letters ρ.1.2)) (fun ρ => Assign (temper ρ.1.2 ρ.2)) (fun ρ =>
                                                               spark ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key (letters ρ.1.2)) (keys (abc z)) (Transfer.Prog.push
                                                               ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) j) (firings q14) (fun i =>
                                                               ⟨⟨⟨PUnit.unit, q21 (q23.run (q28.run i))⟩, q24 (q28.run i)⟩, q29 i⟩) q33 q36 :); (Transfer.doneBase q28.stage _ q37 :) :); (Transfer.discharge _ _ (keys
                                                               (abc z)) _ _ q27 q38 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q20 _ _ _ _ (@Transfer.Prog.models_push q20 (PUnit.{1}) _ _ _ z.f _ q21
                                                               (@Transfer.Prog.models_empty q20) q22)) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 2) Frame) q42 :)
                                                             have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q57 := (fun (q4 : Reidx q1)
                                                               (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i =>
                                                               q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q7 :);
                                                               have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :);
                                                               have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q9 :); have q55 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Alphabet.Key (letters
                                                               (q2 (q4.run (q11.run i))))) (q13 : Rep q11.stage j q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run i)))
                                                               (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5
                                                               (q11.run i)) q15 (@Rep.reidx _ _ _ v q5 q6 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) (keys (abc z)) _ j _ q12 q16 q13 :);
                                                               have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v j) _ q17 :); have q19 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab
                                                               (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q14 (fun i => ⟨PUnit.unit, q2 (q4.run
                                                               (q11.run i))⟩) (fun i => temper (q5 (q11.run i)) (q12 i)) q15 q18 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q17 :);
                                                               have q46 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings q14)
                                                               (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                               (fixed Frame) Transfer.Prog.empty z.f) q14) (coal v j) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, temper (q5 (q11.run i)) (q12 i)⟩) (fun i => spark (q5 (q11.run i))
                                                               (q12 i)) q19 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.1.2)) (keys (abc z)) _ j _ q12 q46 q13 :);
                                                               have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.send._proof_1 z q14 (coal v j) v j) _ q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
                                                               (@Link.refl._proof_1 z q14) _ q19 :); have q50 := (Transfer.tr_eq _ (fun i => Slab.Hom (temper (q5 (q11.run i)) (q12 i)) (temper (q5 (q11.run i)) (q12 i))) (Firing.send
                                                               (coal v j) v j) (Link.refl q14) _ _ q48 q49 :); have q53 := (fun (q51 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run q51))) (q5 (q11.run q51)) (q12 q51) :);
                                                               (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q50 q53) :) :); (Transfer.discharge _ _ (keys (abc z)) _ _ q10 q55 :) :); (Transfer.discharge _ _ (modes z) _ _
                                                               (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q57 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q59 :)
                                                             exact Transfer.doneClose _ _ q61); clear v j h a k; intro capture v j); simp]
      exact a
    · rw [show (coal v j).send v i = 0 from by (suffices q0 : ∀ (capture : Frame), ∀ (x11 : Alphabet.Key (letters capture)), ∀ {x12 : Alphabet.Key (letters capture)}, (¬x11 = x12) → ∀ (x14 : Option capture.K.V), @Eq (Slab.Hom
                                                  (temper x14 x12) (temper x14 x11)) (spark x14 x12 x11) 0 from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   let q11 := keys (abc z)
                                                   have q25 := @Firing.send._proof_1 z (fuel v j) (coal v j) v i
                                                   have q55 := fun (q32 : ShelfModel.Stage) => have q53 := (fun (q33 : ShelfModel.Sample → Frame) (q34 : Rep q32 z.f q33) => have q51 := (fun (q35 : Reidx q32)
                                                     (q36 : (i : ShelfModel.Sample) → Option (q33 (q35.run i)).K.V) (q37 : Rep q35.stage v q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _
                                                     (fun i => letters (q33 (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _
                                                     (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx q32 _ _ z.f q33 q34 q35))) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     Alphabet.Key ρ.2) _ _ q38 :); have q50 := (fun (q40 : Reidx q35.stage) (q41 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q33 (q35.run (q40.run i))))) (q42 : Rep q40.stage j q41) =>
                                                     have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q33 (q35.run (q40.run i))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx
                                                     (Rep.reidx q34 q35) q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q36 (q40.run i)) q43 (@Rep.reidx _ _ _ v q36 q37 q40) :);
                                                     have q45 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) q11 _ j _ q41 q44 q42 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v j) _ q45 :);
                                                     have q47 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                     (fixed Frame) Transfer.Prog.empty z.f) (fuel v j) (fun i => ⟨PUnit.unit, q33 (q35.run (q40.run i))⟩) (fun i => temper (q36 (q40.run i)) (q41 i)) q43 q46 :);
                                                     have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q47 :); have q49 := (@Transfer.Prog.fits q40.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Alphabet.Key
                                                     (letters ρ.1.2)) (fun ρ => Assign (temper ρ.1.2 ρ.2)) (fun ρ => spark ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key
                                                     (letters ρ.1.2)) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                     (fixed Frame) Transfer.Prog.empty z.f) v) j) (firings (fuel v j)) (fun i => ⟨⟨⟨PUnit.unit, q33 (q35.run (q40.run i))⟩, q36 (q40.run i)⟩, q41 i⟩) q45 q48 :);
                                                     (Transfer.doneBase q40.stage _ q49 :) :); (Transfer.discharge _ _ q11 _ _ q39 q50 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q32 _ _ _ _
                                                     (@Transfer.Prog.models_push q32 (PUnit.{1}) _ _ _ z.f _ q33 (@Transfer.Prog.models_empty q32) q34)) q51 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 2) Frame) q53 :)
                                                   have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                     (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q6 :);
                                                     have q70 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2 (q8.run i)))) (q10 : Rep q8.stage i q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _
                                                     (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q8))) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     Alphabet.Key ρ.2) _ _ q12 :); have q69 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2 (q8.run (q14.run i))))) (q16 : Rep q14.stage j q15) =>
                                                     have q17 := (Transfer.tr_not _ _ (@Transfer.tr_eq _ q11 _ i j _ q15 (@Rep.reidx _ q11 _ i q9 q10 q14) q16) :); have q68 := (fun (q18 : Reidx q14.stage)
                                                     (q19 : ∀ (i : ShelfModel.Sample), ¬q9 (q14.run (q18.run i)) = q15 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q8.run
                                                     (q14.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q18) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     Option ρ.2.K.V) _ _ q20 :); have q67 := (fun (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → Option (q2 (q8.run (q14.run (q18.run (q22.run i))))).K.V)
                                                     (q24 : Rep q22.stage v q23) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q18) q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                     (fixed Frame) _ z.f _ (fun i => q2 (q8.run (q14.run (q18.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Option ρ.2.K.V) (modes z) _ v _ q23 q27 q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) q11 _ j _ (fun i => q15 (q18.run (q22.run i))) q28
                                                     (Rep.reidx (@Rep.reidx _ q11 _ j q15 q16 q18) q22) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v j) _ q29 :); have q31 := (@Transfer.Prog.models_push q22.stage
                                                     ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (fuel v j)
                                                     (fun i => ⟨PUnit.unit, q2 (q8.run (q14.run (q18.run (q22.run i))))⟩) (fun i => temper (q23 i) (q15 (q18.run (q22.run i)))) q27 q30 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (Transfer.doneClose _ _ q55) _ q29 :); have q57 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2)
                                                     (firings (fuel v j)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                     (fixed Frame) Transfer.Prog.empty z.f) (fuel v j)) (coal v j) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q14.run (q18.run (q22.run i))))⟩, temper (q23 i) (q15 (q18.run (q22.run i)))⟩) (fun i =>
                                                     spark (q23 i) (q15 (q18.run (q22.run i)))) q31 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.1.2)) q11 _ i _ (fun i => q9 (q14.run (q18.run
                                                     (q22.run i)))) q57 (@Rep.reidx _ q11 _ i _ (@Rep.reidx _ q11 _ i _ (@Rep.reidx _ q11 _ i q9 q10 q14) q18) q22) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key
                                                     (letters ρ.1.2)) q11 _ i _ (fun i => q9 (q14.run (q18.run (q22.run i)))) q28 (@Rep.reidx _ q11 _ i _ (@Rep.reidx _ q11 _ i _ (@Rep.reidx _ q11 _ i q9 q10 q14) q18) q22) :);
                                                     have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v i) _ q59 :); have q61 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                                     (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C)))
                                                     (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (fuel v j)) (fuel v i) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q14.run (q18.run
                                                     (q22.run i))))⟩, temper (q23 i) (q15 (q18.run (q22.run i)))⟩) (fun i => temper (q23 i) (q9 (q14.run (q18.run (q22.run i))))) q31 q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (@Link.instZero._proof_1 z (fuel v j) (fuel v i)) _ q61 :); have q63 := (Transfer.tr_eq _ (fun i => Slab.Hom (temper (q23 i) (q15 (q18.run (q22.run i)))) (temper (q23 i) (q9 (q14.run
                                                     (q18.run (q22.run i)))))) (Firing.send (coal v j) v i) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q58) q62 :); have q65 := (fun (q64 : ShelfModel.Sample) => q0 _ _ (q19 (q22.run q64))
                                                     (q23 q64) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q63 q65) :) :); (Transfer.discharge _ _ (modes z) _ _ q21 q67 :) :); (Transfer.dischargeProof _ _ _ e _ q17 q68 :) :);
                                                     (Transfer.discharge _ _ q11 _ _ q13 q69 :) :); (Transfer.discharge _ _ q11 _ _ q7 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q71 :)
                                                   exact Transfer.doneClose _ _ q73); clear v j h a i k e; intro capture i j e v); exact Pi.single_eq_of_ne e _]
      exact Link.sink_zero a.ready (mirror_fuel ω v k).ready
  · refine ⟨_,b.2 j h,?_⟩
    (suffices qqq0 : ∀ (capture : Frame) {j : Alphabet.Key (letters capture)} {y : Slab (W := Catalog.Slot (g := capture.g) (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))} (v : Option capture.K.V) (q : Assign y)
       (j_1 : Alphabet.Key (letters capture)), Membership.mem (γ := Finset (Alphabet.Key (letters capture))) {j} j_1 → Assign.pre (spark v j) (q j) j_1 = q j_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1
        let qq11 := keys (abc z)
        have qq35 := @Firing.pre._proof_1 z (fuel v j) qqi1 (coal v j) (Firing.send q v j)
        have qq65 := fun (qq42 : ShelfModel.Stage) => have qq63 := (fun (qq43 : ShelfModel.Sample → Frame) (qq44 : Rep qq42 z.f qq43) => have qq61 := (fun (qq45 : Reidx qq42) (qq46 : (i : ShelfModel.Sample) → Option (qq43 (qq45.run i)).K.V)
          (qq47 : Rep qq45.stage v qq46) => have qq48 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (qq43 (qq45.run i))) (@Transfer.Prog.models_empty qq45.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty qq45.stage) (@Rep.reidx qq42 _ _ z.f qq43 qq44 qq45))) :);
          have qq49 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq48 :); have qq60 := (fun (qq50 : Reidx qq45.stage) (qq51 : (i : ShelfModel.Sample) → Alphabet.Key (letters (qq43 (qq45.run (qq50.run i)))))
          (qq52 : Rep qq50.stage j qq51) => have qq53 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq43 (qq45.run (qq50.run i))) (@Transfer.Prog.models_empty qq50.stage) (Rep.reidx
          (Rep.reidx qq44 qq45) qq50) :); have qq54 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => qq46 (qq50.run i)) qq53 (@Rep.reidx _ _ _ v qq46 qq47 qq50) :);
          have qq55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) qq11 _ j _ qq51 qq54 qq52 :); have qq56 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v j) _ qq55 :);
          have qq57 := (@Transfer.Prog.models_push qq50.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
          (fuel v j) (fun i => ⟨PUnit.unit, qq43 (qq45.run (qq50.run i))⟩) (fun i => temper (qq46 (qq50.run i)) (qq51 i)) qq53 qq56 :); have qq58 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq57 :);
          have qq59 := (@Transfer.Prog.fits qq50.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Alphabet.Key (letters ρ.1.2)) (fun ρ => Assign (temper ρ.1.2 ρ.2)) (fun ρ => spark ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key (letters ρ.1.2)) qq11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) v) j) (firings (fuel v j)) (fun i => ⟨⟨⟨PUnit.unit, qq43 (qq45.run (qq50.run i))⟩, qq46 (qq50.run i)⟩, qq51 i⟩) qq55 qq58 :); (Transfer.doneBase qq50.stage _ qq59 :) :);
          (Transfer.discharge _ _ qq11 _ _ qq49 qq60 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType qq42 _ _ _ _ (@Transfer.Prog.models_push qq42 (PUnit.{1}) _ _ _ z.f _ qq43
          (@Transfer.Prog.models_empty qq42) qq44)) qq61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq42 (Type 2) Frame) qq63 :)
        have qq88 := fun (qq1 : ShelfModel.Stage) => have qq86 := (fun (qq2 : ShelfModel.Sample → Frame) (qq3 : Rep qq1 z.f qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq4 :); have qq6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters
          (qq2 i)) (@Transfer.Prog.models_empty qq1) qq5 :); have qq7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq6 :); have qq85 := (fun (qq8 : Reidx qq1) (qq9 : (i : ShelfModel.Sample) → Alphabet.Key (letters (qq2
          (qq8.run i)))) (qq10 : Rep qq8.stage j qq9) => have qq83 := (fun (qq12 : Reidx qq8.stage) (qq13 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq2 (qq8.run (qq12.run i))).C))) (qq14 : Rep qq12.stage qqi1 qq13) =>
          have qq15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq8.run (qq12.run i))) (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx (Rep.reidx qq3 qq8) qq12) :);
          have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => Option ρ.2.K.V) _ _ qq15 :); have qq82 := (fun (qq17 : Reidx qq12.stage) (qq18 : (i : ShelfModel.Sample) → Option (qq2 (qq8.run (qq12.run (qq17.run i)))).K.V)
          (qq19 : Rep qq17.stage v qq18) => have qq20 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq8) qq12) qq17 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq8.run (qq12.run
          (qq17.run i)))) (@Transfer.Prog.models_empty qq17.stage) qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ qqi1 _ (fun i => qq13 (qq17.run i)) qq21
          (@Rep.reidx _ _ _ qqi1 qq13 qq14 qq17) :); have qq23 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq22 :); have qq80 := (fun (qq24 : Reidx qq17.stage) (qq25 : (i : ShelfModel.Sample) → Assign (qq13 (qq17.run
          (qq24.run i)))) (qq26 : Rep qq24.stage q qq25) => have qq27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (qq2 (qq8.run (qq12.run (qq17.run (qq24.run i))))))
          (@Transfer.Prog.models_empty qq24.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty qq24.stage)
          (@Rep.reidx _ _ _ z.f _ qq20 qq24))) :); have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq27 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq11 _
          (fun i => Alphabet.Key (letters (qq2 (qq8.run (qq12.run (qq17.run (qq24.run i))))))) (@Transfer.Prog.models_empty qq24.stage) qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) qq11 _ j _ (fun i => qq9 (qq12.run
          (qq17.run (qq24.run i)))) qq29 (@Rep.reidx _ qq11 _ j _ (@Rep.reidx _ qq11 _ j _ (@Rep.reidx _ qq11 _ j qq9 qq10 qq12) qq17) qq24) :); have qq31 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.instSingletonEl._proof_1 qq11 j) _ qq30 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq8.run (qq12.run (qq17.run (qq24.run i)))))
          (@Transfer.Prog.models_empty qq24.stage) (Rep.reidx qq20 qq24) :); have qq33 := (@Transfer.Prog.models_push qq24.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (HFinset qq11)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) ({j}) (fun i => ⟨PUnit.unit, qq2 (qq8.run (qq12.run (qq17.run (qq24.run i))))⟩) (fun i => {qq9 (qq12.run (qq17.run
          (qq24.run i)))}) qq32 qq31 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ qqi1 _ (fun i => qq13 (qq17.run (qq24.run i))) qq33 (@Rep.reidx _ _ _ qqi1 _
          (@Rep.reidx _ _ _ qqi1 qq13 qq14 qq17) qq24) :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => qq18 (qq24.run i)) qq32 (@Rep.reidx _ _ _ v qq18 qq19 qq24) :); have qq37 := (Rep.reidx
          (@Rep.reidx _ qq11 _ j _ (@Rep.reidx _ qq11 _ j qq9 qq10 qq12) qq17) qq24 :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) qq11 _ j _ (fun i => qq9 (qq12.run (qq17.run
          (qq24.run i)))) qq36 qq37 :); have qq39 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v j) _ qq38 :); have qq40 := (@Transfer.Prog.models_push qq24.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (fuel v j) (fun i => ⟨PUnit.unit, qq2 (qq8.run (qq12.run (qq17.run (qq24.run i))))⟩) (fun i => temper (qq18
          (qq24.run i)) (qq9 (qq12.run (qq17.run (qq24.run i))))) qq32 qq39 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ qqi1 _ (fun i => qq13 (qq17.run (qq24.run i))) qq40
          (@Rep.reidx _ _ _ qqi1 _ (@Rep.reidx _ _ _ qqi1 qq13 qq14 qq17) qq24) :); have qq66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq65) _ qq38 :); have qq67 := (@Transfer.Prog.models_push qq24.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.1.2) (firings (fuel v j)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (fuel v j)) qqi1) (coal v j) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq8.run (qq12.run (qq17.run (qq24.run i))))⟩, temper (qq18 (qq24.run i)) (qq9
          (qq12.run (qq17.run (qq24.run i))))⟩, qq13 (qq17.run (qq24.run i))⟩) (fun i => spark (qq18 (qq24.run i)) (qq9 (qq12.run (qq17.run (qq24.run i))))) qq41 qq66 :); have qq68 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (beds z) _ qqi1 _ (fun i => qq13 (qq17.run (qq24.run i))) qq32 (@Rep.reidx _ _ _ qqi1 _ (@Rep.reidx _ _ _ qqi1 qq13 qq14 qq17) qq24) :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2)
          (firings qqi1) _ q _ qq25 qq68 qq26 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.1.2)) qq11 _ j _ (fun i => qq9 (qq12.run (qq17.run (qq24.run i)))) qq69 qq37 :);
          have qq71 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.send._proof_1 z qqi1 q v j) _ qq70 :); have qq72 := (@Transfer.Prog.models_push qq24.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Assign ρ.1.2) (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links qqi1 (fuel v j)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.1.2) (firings (fuel v j)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) (fuel v j)) qqi1) (coal v j)) (Firing.send q v j) (fun i => ⟨⟨⟨⟨PUnit.unit, qq2 (qq8.run (qq12.run (qq17.run (qq24.run i))))⟩, temper (qq18 (qq24.run i)) (qq9 (qq12.run (qq17.run
          (qq24.run i))))⟩, qq13 (qq17.run (qq24.run i))⟩, spark (qq18 (qq24.run i)) (qq9 (qq12.run (qq17.run (qq24.run i))))⟩) (fun i => qq25 i (qq9 (qq12.run (qq17.run (qq24.run i))))) qq67 qq71 :);
          have qq73 := (@Transfer.Prog.models_push qq24.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.2) (firings qqi1) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2)))
          (HFinset qq11) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) {j}) qqi1) (Firing.pre (coal v j) (Firing.send q v j)) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq8.run (qq12.run (qq17.run
          (qq24.run i))))⟩, {qq9 (qq12.run (qq17.run (qq24.run i)))}⟩, qq13 (qq17.run (qq24.run i))⟩) (fun i => Assign.pre (spark (qq18 (qq24.run i)) (qq9 (qq12.run (qq17.run (qq24.run i))))) (qq25 i (qq9 (qq12.run (qq17.run
          (qq24.run i)))))) qq34 (Transfer.Prog.rep_read _ _ _ _ _ qq35 _ qq72) :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.1.2) (firings qqi1) _ q _ qq25 qq73 qq26 :); have qq75 := (Transfer.Prog.tr_readProp _
          (fun ρ => ∀ j ∈ ρ.1.1.1.2, ρ.1.2 j = ρ.2 j) _ _ qq74 :); have qq78 := (fun (qq76 : ShelfModel.Sample) => @qqq0 (qq2 (qq8.run (qq12.run (qq17.run (qq24.run qq76))))) (qq9 (qq12.run (qq17.run (qq24.run qq76)))) (qq13 (qq17.run
          (qq24.run qq76))) (qq18 (qq24.run qq76)) (qq25 qq76) :); have qq79 := (Transfer.finish (Firing.Agree {j} (Firing.pre (coal v j) (Firing.send q v j)) q) _ qq75 qq78 :); (Transfer.doneBase qq24.stage _ qq79 :) :);
          (Transfer.discharge _ _ (firings qqi1) _ _ qq23 qq80 :) :); (Transfer.discharge _ _ (modes z) _ _ qq16 qq82 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ z.f qq2 qq3 qq8))) qq83 :) :); (Transfer.discharge _ _ qq11 _ _ qq7 qq85 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Frame) qq86 :)
        exact Transfer.doneClose _ _ qq88); rename_i qqc0; clear v j h a qqc0 q b; intro capture j _ v q); intro k m; obtain rfl := Finset.mem_singleton.mp m
    simp [Assign.pre]

theorem single_support {a : Target (abc z)} {j : Key (abc z)} {x : Expr a}
    (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Key (letters (delta% ρ.2))) × (letters (delta% (delta% ρ.1).2)).Target) × Alphabet.Expr (letters (delta% (delta% (delta% ρ.1).1).2)) (delta% ρ.2))
      (fun ρ => ∃ c, (delta% ρ.2) = DFinsupp.single (delta% (delta% (delta% ρ.1).1).2) c) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Key (letters (delta% ρ.2))) × (letters (delta% (delta% ρ.1).2)).Target) (fun ρ =>
      Alphabet.Expr (letters (delta% (delta% (delta% ρ.1).1).2)) (delta% ρ.2)) (exprs a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Key (letters (delta% ρ.2))) (fun ρ => (letters (delta% (delta% ρ.1).2)).Target) (targets
      (abc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Key (letters (delta% ρ.2))) (keys (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) j) a) x))) :
    x.support ≤ {j} := by
  (suffices q0 : ∀ (capture : Frame), ∀ {x7 : Alphabet.Key (letters capture)}, ∀ {x8 : (letters capture).Target}, ∀ {x9 : Alphabet.Expr (letters capture) x8}, (∃ c, x9 = DFinsupp.single x7 c) → ∀ ⦃i : Alphabet.Key
     (letters capture)⦄, (@Membership.mem (Alphabet.Key (letters capture)) (Finset (Alphabet.Key (letters capture))) _ (@DFinsupp.support (Alphabet.Key (letters capture)) (fun k => (letters capture).Coef k.tag x8) _ (fun (x12 : Alphabet.Key
     (letters capture)) => @NegZeroClass.toZero ((letters capture).Coef x12.tag x8) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef x12.tag x8) (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef x12.tag x8)
     (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef x12.tag x8) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef x12.tag x8) ((letters capture).group x12.tag x8)))))) (fun (x12 : Alphabet.Key
     (letters capture)) => fun (x13 : (letters capture).Coef x12.tag x8) => @instDecidableNot (@Eq ((letters capture).Coef x12.tag x8) x13 (@OfNat.ofNat ((letters capture).Coef x12.tag x8) (nat_lit 0) (@Zero.toOfNat0
     ((letters capture).Coef x12.tag x8) (@NegZeroClass.toZero ((letters capture).Coef x12.tag x8) (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef x12.tag x8) (@SubtractionMonoid.toSubNegZeroMonoid
     ((letters capture).Coef x12.tag x8) (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef x12.tag x8) (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef x12.tag x8) ((letters capture).group x12.tag x8)))))))))
     (@propDecidable (@Eq ((letters capture).Coef x12.tag x8) x13 (@OfNat.ofNat ((letters capture).Coef x12.tag x8) (nat_lit 0) (@Zero.toOfNat0 ((letters capture).Coef x12.tag x8) (@NegZeroClass.toZero ((letters capture).Coef x12.tag x8)
     (@SubNegZeroMonoid.toNegZeroClass ((letters capture).Coef x12.tag x8) (@SubtractionMonoid.toSubNegZeroMonoid ((letters capture).Coef x12.tag x8) (@SubtractionCommMonoid.toSubtractionMonoid ((letters capture).Coef x12.tag x8)
     (@AddCommGroup.toDivisionAddCommMonoid ((letters capture).Coef x12.tag x8) ((letters capture).group x12.tag x8))))))))))) x9) i) → @Membership.mem (Alphabet.Key (letters capture)) (Finset (Alphabet.Key (letters capture))) _
     ({x7}) i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed Alphabet
      let q12 := keys (abc z)
      let q18 := targets (abc z)
      have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 i))
        (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q7 :); have q63 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2 (q9.run i))))
        (q11 : Rep q9.stage j q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6
        (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q9))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q13 :);
        have q62 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → (letters (q2 (q9.run (q15.run i)))).Target) (q17 : Rep q15.stage a q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
        (fun i => q2 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q19 :); have q21 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q18 _ a _ q16 q21 q17 :);
        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q22 :); have q61 := (fun (q24 : Reidx q15.stage) (q25 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q2 (q9.run (q15.run (q24.run i))))) (q16
        (q24.run i))) (q26 : Rep q24.stage x q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q15.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q9) q15) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.2)) q12 _ j _ (fun i => q10 (q15.run (q24.run i))) q27 (@Rep.reidx _ q12 _ j _ (@Rep.reidx _ q12 _ j q10 q11 q15) q24) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => (letters ρ.1.2).Target) q18 _ a _ (fun i => q16 (q24.run i)) q28 (Rep.reidx q17 q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr (letters ρ.1.1.2) ρ.2)
        (exprs a) _ x _ q25 q29 q26 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ c, ρ.2 = DFinsupp.single ρ.1.1.2 c) _ _ q30 :); have q60 := (fun (q32 : Reidx q24.stage) (q33 : ∀ (i : ShelfModel.Sample), ∃ c, q25
        (q32.run i) = DFinsupp.single (q10 (q15.run (q24.run (q32.run i)))) c) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run (q15.run (q24.run (q32.run i))))))
        (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q9) q15) q24) q32))) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q34 :); have q56 := (fun (q36 : Obj.El q12) (q37 : Reidx q32.stage)
        (q38 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2 (q9.run (q15.run (q24.run (q32.run (q37.run i)))))))) (q39 : Rep q37.stage q36 q38) => have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q24) q32) q37)) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q6 _ (abc z) _ (fun i => letters (q2 (q9.run (q15.run (q24.run (q32.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) q40 :);
        have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q12 _ (fun i => Alphabet.Key (letters (q2 (q9.run (q15.run
        (q24.run (q32.run (q37.run i)))))))) (@Transfer.Prog.models_empty q37.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q18 _ a _ (fun i => q16 (q24.run (q32.run (q37.run i)))) q41 (@Rep.reidx _ q18 _ a _
        (@Rep.reidx _ q18 _ a _ (Rep.reidx q17 q24) q32) q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs a) _ x _ (fun i => q25 (q32.run (q37.run i))) q44 (Rep.reidx
        (@Rep.reidx _ _ _ x q25 q26 q32) q37) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@Expr.support._proof_1 (abc z) a x) _ q45 :); have q47 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Type 1) (fun ρ =>
        Finset ρ.2) (HFinset q12) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q12) (Expr.support x) (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q9.run (q15.run (q24.run (q32.run
        (q37.run i)))))))⟩) (fun (i : ShelfModel.Sample) => @DFinsupp.support (Alphabet.Key (letters (q2 (q9.run (q15.run (q24.run (q32.run (q37.run i)))))))) (fun k => (letters (q2 (q9.run (q15.run (q24.run (q32.run
        (q37.run i))))))).Coef k.tag (q16 (q24.run (q32.run (q37.run i))))) _ _ (fun (x54 : Alphabet.Key (letters (q2 (q9.run (q15.run (q24.run (q32.run (q37.run i)))))))) => fun (x55 : (letters (q2 (q9.run (q15.run (q24.run (q32.run
        (q37.run i))))))).Coef x54.tag (q16 (q24.run (q32.run (q37.run i))))) => @instDecidableNot (x55 = 0) (propDecidable (x55 = 0))) (q25 (q32.run (q37.run i)))) q43 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) q12 _ q36 _ q38 q47 q39 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q48 :); have q50 := (Rep.reidx (@Rep.reidx _ q12 _ j _ (@Rep.reidx _ q12 _ j _
        (@Rep.reidx _ q12 _ j q10 q11 q15) q24) q32) q37 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q12 _ j _ (fun i => q10 (q15.run (q24.run (q32.run (q37.run i))))) q43 q50 :);
        have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q12 j) _ q51 :); have q53 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset q12)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q12) ({j}) (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q9.run (q15.run (q24.run (q32.run (q37.run i)))))))⟩) (fun i =>
        {q10 (q15.run (q24.run (q32.run (q37.run i))))}) q43 q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q12 _ q36 _ q38 q53 q39 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q54 :);
        (Transfer.tr_arrow _ _ _ _ q49 q55 :) :); have q57 := (@Transfer.tr_all q32.stage q12 (fun i => Alphabet.Key (letters (q2 (q9.run (q15.run (q24.run (q32.run i))))))) (fun ⦃i : Obj.El q12⦄ => i ∈ Expr.support x → Membership.mem
        (γ := Obj.El (HFinset q12)) {j} i) (fun (i : ShelfModel.Sample) => fun ⦃x44 : Alphabet.Key (letters (q2 (q9.run (q15.run (q24.run (q32.run i))))))⦄ => (@Membership.mem (Alphabet.Key (letters (q2 (q9.run (q15.run (q24.run
        (q32.run i))))))) (Finset (Alphabet.Key (letters (q2 (q9.run (q15.run (q24.run (q32.run i)))))))) _ (@DFinsupp.support (Alphabet.Key (letters (q2 (q9.run (q15.run (q24.run (q32.run i))))))) (fun k => (letters (q2 (q9.run (q15.run
        (q24.run (q32.run i)))))).Coef k.tag (q16 (q24.run (q32.run i)))) _ _ (fun (x45 : Alphabet.Key (letters (q2 (q9.run (q15.run (q24.run (q32.run i))))))) => fun (x46 : (letters (q2 (q9.run (q15.run (q24.run
        (q32.run i)))))).Coef x45.tag (q16 (q24.run (q32.run i)))) => @instDecidableNot (x46 = 0) (propDecidable (x46 = 0))) (q25 (q32.run i))) x44) → @Membership.mem (Alphabet.Key (letters (q2 (q9.run (q15.run (q24.run (q32.run i)))))))
        (Finset (Alphabet.Key (letters (q2 (q9.run (q15.run (q24.run (q32.run i)))))))) _ ({q10 (q15.run (q24.run (q32.run i)))}) x44) q35 q56 :); have q59 := (Transfer.finish _ _ q57 (fun (q58 : ShelfModel.Sample) => q0 _ (q33 q58)) :);
        (Transfer.doneBase q32.stage _ q59 :) :); (Transfer.dischargeProof _ _ _ h _ q31 q60 :) :); (Transfer.discharge _ _ (exprs a) _ _ q23 q61 :) :); (Transfer.discharge _ _ q18 _ _ q14 q62 :) :);
        (Transfer.discharge _ _ q12 _ _ q8 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q64 :)
      exact Transfer.doneClose _ _ q66); clear a j x h; intro capture j a x h); obtain ⟨_,rfl⟩ := h
  intro i
  by_cases e : i = j <;> simp [e]; exact fun h => (e h.symm).elim

theorem good_single {a : Target (abc z)} {j} (h : (stock z).OpenKey j) {x : Expr a}
    (l : x.support ≤ {j}) : (stock z).Good x :=
  ⟨(stock z).fits_down ⟨inferInstance,by simpa⟩ l,fun _ _ _ => trivial⟩

def sparks (v : Mode z) (j : Key (abc z)) (g k : Guard (abc z)) :=
  Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Alphabet.Key (letters (delta% (delta% ρ.1).2))) × Finset (Alphabet.Claim (letters (delta% (delta% (delta% ρ.1).1).2)))) × Finset
    (Alphabet.Claim (letters (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) (fun ρ => Test.pull (Assign.panel (spark (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (delta% (delta% (delta% ρ.1).1).2).tag.r.code ≤ Test.pull (Assign.panel (spark (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) (delta% (delta% (delta% ρ.1).1).2).tag.r.code) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Alphabet.Key (letters
    (delta% (delta% ρ.1).2))) × Finset (Alphabet.Claim (letters (delta% (delta% (delta% ρ.1).1).2)))) (fun ρ => Finset (Alphabet.Claim (letters (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) (HFinset (claims (abc z))) (Transfer.Prog.push
    ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Alphabet.Key (letters (delta% (delta% ρ.1).2))) (fun ρ => Finset (Alphabet.Claim (letters (delta% (delta% (delta% ρ.1).1).2)))) (HFinset (claims (abc z)))
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Alphabet.Key (letters (delta% (delta% ρ.1).2))) (keys (abc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V)
    (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) j) k) g)

/-- Recoverability on variable's own source implies knowledge. -/
theorem sparks_knows {j} (h : (stock z).OpenKey j) {v : Mode z} {g k}
    (hg : (stock z).Ok g) (sg : root g ≤ {j})
    (hk : (stock z).Ok k) (sk : root k ≤ {j}) (l : sparks v j g k) {o} :
    (Slice ω v).motor.Knows o g k := by
  apply Market.Knows.free hg hk
  change Firing.charge ω v (g ⊔ k) ≤ Firing.charge ω v g
  have a := free_coal ω v h
  have b := a.ok.1
  rw [a.charge_eq (hg.sup hk) (by simp [sg,sk]), a.charge_eq hg sg]
  refine sub_le_sub ?_ le_rfl
  exact (((coal v j).good_panel _ b (hg.sup hk)).record ω).mono
    (((coal v j).good_panel _ b hg).record ω) (by
      (suffices q0 : ∀ (capture : Frame) {v : Option capture.K.V} {j : Alphabet.Key (letters capture)} {k g : Finset (Alphabet.Claim (letters capture))}, Test.pull (Assign.panel (spark v j) v k) j.tag.r.code ≤ Test.pull (Assign.panel
         (spark v j) v g) j.tag.r.code → Tape.scene (Slab.play (temper v j) (Assign.panel (spark v j) v (g ∪ k))) ≤ Tape.scene (Slab.play (temper v j) (Assign.panel (spark v j) v g)) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q9 := fixed Alphabet
          let q15 := keys (abc z)
          let q18 := claims (abc z)
          let q24 := HFinset q18
          let q44 := fuel v j
          let q53 := Firing.panel (coal v j) v (g ⊔ k)
          have q54 := @Firing.panel._proof_1 z q44 (coal v j) v (g ⊔ k)
          have q78 := fun (q55 : ShelfModel.Stage) => have q76 := (fun (q56 : ShelfModel.Sample → Frame) (q57 : Rep q55 z.f q56) => have q74 := (fun (q58 : Reidx q55) (q59 : (i : ShelfModel.Sample) → Option (q56 (q58.run i)).K.V)
            (q60 : Rep q58.stage v q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ (abc z) _ (fun i => letters (q56 (q58.run i))) (@Transfer.Prog.models_empty q58.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9
            (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx q55 _ _ z.f q56 q57 q58))) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Alphabet.Key ρ.2) _ _ q61 :); have q73 := (fun (q63 : Reidx q58.stage) (q64 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q56 (q58.run (q63.run i))))) (q65 : Rep q63.stage j q64) => have q66 := (Transfer.Prog.models_push _
            (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q56 (q58.run (q63.run i))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx q57 q58) q63) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V)
            (modes z) _ v _ (fun i => q59 (q63.run i)) q66 (@Rep.reidx _ _ _ v q59 q60 q63) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) q15 _ j _ q64 q67 q65 :);
            have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v j) _ q68 :); have q70 := (@Transfer.Prog.models_push q63.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q44 (fun i => ⟨PUnit.unit, q56 (q58.run (q63.run i))⟩) (fun i => temper (q59 (q63.run i)) (q64 i)) q66 q69 :);
            have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q70 :); have q72 := (@Transfer.Prog.fits q63.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Alphabet.Key (letters ρ.1.2)) (fun ρ => Assign
            (temper ρ.1.2 ρ.2)) (fun ρ => spark ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key (letters ρ.1.2)) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
            Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) j) (firings q44) (fun i => ⟨⟨⟨PUnit.unit, q56 (q58.run (q63.run i))⟩, q59 (q63.run i)⟩, q64 i⟩) q68 q71 :);
            (Transfer.doneBase q63.stage _ q72 :) :); (Transfer.discharge _ _ q15 _ _ q62 q73 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q55 _ _ _ _ (@Transfer.Prog.models_push q55 (PUnit.{1}) _ _ _ z.f _ q56
            (@Transfer.Prog.models_empty q55) q57)) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type 2) Frame) q76 :)
          let q91 := Firing.panel (coal v j) v g
          have q107 := fun (q1 : ShelfModel.Stage) => have q105 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q103 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
            (q6 : Rep q4.stage v q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
            have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ (abc z) _ (fun i => letters (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :);
            have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q10 :); have q102 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2 (q4.run (q12.run i)))))
            (q14 : Rep q12.stage j q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q9 _ (abc z) _ (fun i => letters (q2 (q4.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage)
            (@Transfer.Prog.rep_read _ _ _ _ _ q9 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q12))) :);
            have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q18 _ (fun i => Alphabet.Claim (letters (q2 (q4.run
            (q12.run i))))) (@Transfer.Prog.models_empty q12.stage) q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q19 :); have q101 := (fun (q21 : Reidx q12.stage) (q22 : (i : ShelfModel.Sample) → Finset
            (Alphabet.Claim (letters (q2 (q4.run (q12.run (q21.run i))))))) (q23 : Rep q21.stage k q22) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q12.run (q21.run i))))
            (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q21) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
            Alphabet) q9 _ (abc z) _ (fun i => letters (q2 (q4.run (q12.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q27 :);
            have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q18 _ (fun i => Alphabet.Claim (letters (q2 (q4.run (q12.run (q21.run i)))))) (@Transfer.Prog.models_empty q21.stage) q28 :);
            have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q29 :); have q100 := (fun (q31 : Reidx q21.stage) (q32 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q4.run (q12.run (q21.run
            (q31.run i)))))))) (q33 : Rep q31.stage g q32) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q21) q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
            (q4.run (q12.run (q21.run (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q34 :); have q36 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q12) q21) q31 :); have q37 := (Transfer.Prog.models_push _
            (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q12.run (q21.run (q31.run i)))) q35 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) q15 _ j _ (fun i => q13 (q21.run
            (q31.run i))) q37 (@Rep.reidx _ q15 _ j _ (@Rep.reidx _ q15 _ j q13 q14 q21) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.2))) q24 _ k _ (fun i => q22 (q31.run i)) q38
            (@Rep.reidx _ q24 _ k q22 q23 q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q24 _ g _ q32 q39 q33 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.pull
            (Assign.panel (spark ρ.1.1.1.2 ρ.1.1.2) ρ.1.1.1.2 ρ.1.2) ρ.1.1.2.tag.r.code ≤ Test.pull (Assign.panel (spark ρ.1.1.1.2 ρ.1.1.2) ρ.1.1.1.2 ρ.2) ρ.1.1.2.tag.r.code) _ _ q40 :); have q99 := (fun (q42 : Reidx q31.stage)
            (q43 : ∀ (i : ShelfModel.Sample), Test.pull (Assign.panel (spark (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))) (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q22 (q31.run (q42.run i))))
            (q13 (q21.run (q31.run (q42.run i)))).tag.r.code ≤ Test.pull (Assign.panel (spark (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))) (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q32
            (q42.run i))) (q13 (q21.run (q31.run (q42.run i)))).tag.r.code) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q12.run (q21.run (q31.run (q42.run i))))))
            (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ z.f _ q34 q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q12.run (q21.run (q31.run (q42.run i))))) q45
            (Rep.reidx q36 q42) :); have q47 := (Rep.reidx (@Rep.reidx _ q15 _ j _ (@Rep.reidx _ q15 _ j q13 q14 q21) q31) q42 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) q15 _ j _ (fun i => q13
            (q21.run (q31.run (q42.run i)))) q46 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v j) _ q48 :); have q50 := (@Transfer.Prog.models_push q42.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q44 (fun i => ⟨PUnit.unit, q2 (q4.run (q12.run (q21.run (q31.run (q42.run i)))))⟩) (fun i => temper (q5
            (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))) q45 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z q44) _ q50 :); have q52 := (@Transfer.Prog.models_push q42.stage
            ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.stage q44) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q12.run (q21.run (q31.run (q42.run i)))))⟩, q5 (q12.run (q21.run (q31.run
            (q42.run i))))⟩) (fun i => (temper (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))).c) q46 q51 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _ q48 :);
            have q80 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings q44) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab
            (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q44) (coal v j) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q12.run (q21.run (q31.run
            (q42.run i)))))⟩, temper (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))⟩) (fun i => spark (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))) q50 q79 :);
            have q81 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ v _ (fun i => q5 (q12.run (q21.run (q31.run (q42.run i))))) q80 (Rep.reidx q36 q42) :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
            Type 1) (GermKit.U.standard (Type 1)) _ q18 _ (fun i => Alphabet.Claim (letters (q2 (q4.run (q12.run (q21.run (q31.run (q42.run i)))))))) (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ q9 _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (abc._proof_1 z) _ q45))) :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
            Finset ρ.2) q24 _ g _ (fun i => q32 (q42.run i)) q82 (@Rep.reidx _ q24 _ g q32 q33 q42) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q24 _ k _ (fun i => q22 (q31.run (q42.run i))) q83
            (@Rep.reidx _ q24 _ k _ (@Rep.reidx _ q24 _ k q22 q23 q31) q42) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 q18 g k) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Finset
            (Alphabet.Claim (letters ρ.1.1.1.2))) q24 _ (g ⊔ k) _ (fun i => q32 (q42.run i) ∪ q22 (q31.run (q42.run i))) q81 q85 :); have q87 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V)
            (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
            (fixed Frame) Transfer.Prog.empty z.f) v) q44 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q12.run (q21.run (q31.run (q42.run i)))))⟩, q5 (q12.run (q21.run (q31.run (q42.run i))))⟩) (fun i => temper (q5 (q12.run (q21.run (q31.run
            (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))) q46 q49 :); have q88 := (@Transfer.Prog.models_push q42.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ =>
            Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs q44 v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) q44) q53 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q21.run (q31.run
            (q42.run i)))))⟩, q5 (q12.run (q21.run (q31.run (q42.run i))))⟩, temper (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))⟩) (fun i => Assign.panel (spark (q5 (q12.run (q21.run (q31.run
            (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))) (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q32 (q42.run i) ∪ q22 (q31.run (q42.run i)))) q87 (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q86) :);
            have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@Song.play._proof_1 z q44 v q53) _ q88 :); have q90 := (@Transfer.Prog.models_push q42.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
            (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes (Bed.stage q44) v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
            (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.stage q44)) (Song.play q53) (fun i =>
            ⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q21.run (q31.run (q42.run i)))))⟩, q5 (q12.run (q21.run (q31.run (q42.run i))))⟩, (temper (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))).c⟩) (fun i =>
            Slab.play (temper (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))) (Assign.panel (spark (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))) (q5 (q12.run
            (q21.run (q31.run (q42.run i))))) (q32 (q42.run i) ∪ q22 (q31.run (q42.run i))))) q52 q89 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.panel._proof_1 z q44 (coal v j) v g) _
            (@Transfer.Prog.models_push _ _ _ q24 _ g _ _ q81 (@Rep.reidx _ q24 _ g q32 q33 q42)) :); have q93 := (@Transfer.Prog.models_push q42.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym
            (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs q44 v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z)
            (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) q44) q91 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run
            (q21.run (q31.run (q42.run i)))))⟩, q5 (q12.run (q21.run (q31.run (q42.run i))))⟩, temper (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))⟩) (fun i => Assign.panel (spark (q5 (q12.run (q21.run
            (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))) (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q32 (q42.run i))) q87 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
            (@Song.play._proof_1 z q44 v q91) _ q93 :); have q95 := (@Transfer.Prog.models_push q42.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Tape ρ.2
            (Clock.ports ρ.1.1.2.K ρ.1.2)) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes (Bed.stage q44) v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
            (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes (Bed.stage q44) v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
            (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.stage q44)) (Song.play q53))
            (Song.play q91) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q21.run (q31.run (q42.run i)))))⟩, q5 (q12.run (q21.run (q31.run (q42.run i))))⟩, (temper (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run
            (q42.run i))))).c⟩, Slab.play (temper (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))) (Assign.panel (spark (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run
            (q42.run i))))) (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q32 (q42.run i) ∪ q22 (q31.run (q42.run i))))⟩) (fun i => Slab.play (temper (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i)))))
            (Assign.panel (spark (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q13 (q21.run (q31.run (q42.run i))))) (q5 (q12.run (q21.run (q31.run (q42.run i))))) (q32 (q42.run i)))) q90 q94 :); have q96 := (Transfer.Prog.tr_readProp _
            (fun ρ => Tape.scene ρ.1.2 ≤ Tape.scene ρ.2) _ _ q95 :); have q98 := (Transfer.finish _ _ q96 (fun (q97 : ShelfModel.Sample) => q0 _ (q43 q97)) :); (Transfer.doneBase q42.stage _ q98 :) :);
            (Transfer.dischargeProof _ _ _ l _ q41 q99 :) :); (Transfer.discharge _ _ q24 _ _ q30 q100 :) :); (Transfer.discharge _ _ q24 _ _ q20 q101 :) :); (Transfer.discharge _ _ q15 _ _ q11 q102 :) :); (Transfer.discharge _ _
            (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q103 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q105 :)
          exact Transfer.doneClose _ _ q107); clear j h v g k hg sg hk sk l a b; intro capture v j k g l)
      rw [Slab.scene_play,Slab.scene_play]
      refine add_le_add le_rfl ((Test.pull_mono (Assign.panel_union _ _ _ _).le _).trans ?_)
      rw [Test.add_pull]
      exact Test.add_le.mpr ⟨le_rfl,l⟩)
