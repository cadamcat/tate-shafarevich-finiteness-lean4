-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Firing
public import OAI.NumberTheory.EllipticRank.Engine.Index

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open FiniteEnum Classical

section Extend
variable {α β : Type*} {γ : β → Type*} [∀ i, Zero (γ i)]
variable (j : α ↪ β) (f : ∀ i, γ (j i))

def scatter (b : β) : γ b :=
  if h : b ∈ Set.range j then h.choose_spec ▸ f h.choose else 0

@[simp] theorem scatter_range (i) : scatter j f (j i) = f i := by
  have h : j i ∈ Set.range j := ⟨_,rfl⟩
  simp [scatter,h]
  have (a) (e : j a = j i) : (e ▸ f a : γ (j i)) = f i := by
    cases j.injective e; rfl
  exact this _ _

theorem scatter_off (b) (h : b ∉ Set.range j) : scatter j f b = 0 := by simp [scatter,h]

end Extend

section Finite
variable {F : Frame} (v : V F) (s : Finset (letters F).Key)

abbrev tray := fun i => temper v (emb s i)
abbrev stockroom := letI := Fintype.ofFinite (Seq s); Slab.pi (tray v s)

def racked : Assign (stockroom v s) :=
  scatter (emb s) fun i =>
    Pi.evalAddMonoidHom (fun k => (tray v s k).A) i

@[simp] theorem racked_at (i) :
    racked v s (emb s i) = Pi.evalAddMonoidHom _ i :=
  scatter_range _ _ _

theorem racked_off {j} (h : j ∉ s) : racked v s j = 0 :=
  scatter_off _ _ _ (by rintro ⟨i,rfl⟩; exact h (emb_mem ..))

end Finite

variable {z : Input} {ω : Oracle.Eye} {x y u : Bed z}

set_option maxHeartbeats 4000000 in
def SameLink (f : Link x y) (g : Link x u) :=
  Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Slab (Catalog.Sym (Catalog.tokens
    (delta% (delta% (delta% ρ.1).1).2).C))) × Slab.Hom (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2)) × Slab.Hom (delta% (delta% ρ.1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) = (delta% (delta% (delta% (delta% ρ.1).1).1).2) ∧ (delta% (delta% ρ.1).2) ≍ (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
    (Catalog.tokens (delta% ρ.2).C))) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) × Slab.Hom (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2))
    (fun ρ => Slab.Hom (delta% (delta% ρ.1).2) (delta% (delta% (delta% ρ.1).1).2)) (links x u) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Slab (Catalog.Sym
    (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) (fun ρ => Slab.Hom (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2)) (links x y) (Transfer.Prog.push
    ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens
    (delta% (delta% (delta% ρ.1).1).2).C))) (beds z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (beds z)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) y) u) x) f) g)

theorem same_sink {f : Link x y} {g : Link x u} (e : SameLink f g) :
    f.Sink ω ↔ g.Sink ω := by
  obtain rfl : y = u := by (suffices q0 : ∀ (capture : Frame) {y u x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {f : Slab.Hom x y} {g : Slab.Hom x u}, y = u ∧ f ≍ g → y = u from (by
                               set_option backward.isDefEq.respectTransparency false in
                               let q7 := beds z
                               have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q50 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
                                 (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage y q5) => have q48 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run i))).C)))
                                 (q10 : Rep q8.stage u q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx
                                 (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q11 :); have q47 := (fun (q13 : Reidx q8.stage)
                                 (q14 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q13.run i)))).C))) (q15 : Rep q13.stage x q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                 (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q13) :); have q17 := (Transfer.Prog.models_push _
                                 (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ x _ q14 q16 q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ y _ (fun i => q5 (q8.run
                                 (q13.run i))) q17 (Rep.reidx (@Rep.reidx _ q7 _ y q5 q6 q8) q13) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q18 :); have q46 := (fun (q20 : Reidx q13.stage)
                                 (q21 : (i : ShelfModel.Sample) → Slab.Hom (q14 (q20.run i)) (q5 (q8.run (q13.run (q20.run i))))) (q22 : Rep q20.stage f q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q13) q20 :);
                                 have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q13.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :);
                                 have q25 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ x _ (fun i => q14 (q20.run i)) q24 (Rep.reidx q15 q20) :); have q26 := (Transfer.Prog.models_push _
                                 (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ u _ (fun i => q9 (q13.run (q20.run i))) q25 (Rep.reidx (@Rep.reidx _ q7 _ u q9 q10 q13) q20) :); have q27 := (Transfer.Prog.rep_readType _
                                 (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q26 :); have q45 := (fun (q28 : Reidx q20.stage) (q29 : (i : ShelfModel.Sample) → Slab.Hom (q14 (q20.run (q28.run i))) (q9 (q13.run (q20.run (q28.run i)))))
                                 (q30 : Rep q28.stage g q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q13.run (q20.run (q28.run i))))))
                                 (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ z.f _ q23 q28) :); have q32 := (Rep.reidx (@Rep.reidx _ q7 _ y _ (Rep.reidx (@Rep.reidx _ q7 _ y q5 q6 q8) q13) q20) q28 :);
                                 have q33 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ y _ (fun i => q5 (q8.run (q13.run (q20.run (q28.run i))))) q31 q32 :); have q34 := (Rep.reidx (Rep.reidx
                                 (@Rep.reidx _ q7 _ u q9 q10 q13) q20) q28 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ u _ (fun i => q9 (q13.run (q20.run
                                 (q28.run i)))) q33 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q7 _ x _ (fun i => q14 (q20.run (q28.run i))) q35 (@Rep.reidx _ q7 _ x _
                                 (Rep.reidx q15 q20) q28) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.2 ρ.1.1.2) (links x y) _ f _ (fun i => q21 (q28.run i)) q36 (@Rep.reidx _ _ _ f q21 q22 q28) :);
                                 have q38 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links x u) _ g _ q29 q37 q30 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                 ρ.1.1.1.1.2 = ρ.1.1.1.2 ∧ ρ.1.2 ≍ ρ.2) _ _ q38 :); have q44 := (fun (q40 : Reidx q28.stage) (q41 : ∀ (i : ShelfModel.Sample), q5 (q8.run (q13.run (q20.run (q28.run (q40.run i))))) = q9 (q13.run (q20.run
                                 (q28.run (q40.run i)))) ∧ q21 (q28.run (q40.run i)) ≍ q29 (q40.run i)) => have q43 := (Transfer.finish _ _ (@Transfer.tr_eq _ q7 _ y u _ _ (@Rep.reidx _ q7 _ y _ q32 q40) (@Rep.reidx _ q7 _ u _ q34 q40))
                                 (fun (q42 : ShelfModel.Sample) => q0 _ (q41 q42)) :); (Transfer.doneBase q40.stage _ q43 :) :); (Transfer.dischargeProof _ _ _ e _ q39 q44 :) :); (Transfer.discharge _ _ (links x u) _ _ q27 q45 :) :);
                                 (Transfer.discharge _ _ (links x y) _ _ q19 q46 :) :); (Transfer.discharge _ _ q7 _ _ q12 q47 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                 (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q48 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q52 :)
                               exact Transfer.doneClose _ _ q54); clear x y u same_sink f g e; intro capture y u x f g e); exact e.1
  rw [show f = g from by (suffices q0 : ∀ (capture : Frame) {y x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {f g : Slab.Hom x y}, y = y ∧ f ≍ g → f = g from (by
                             set_option backward.isDefEq.respectTransparency false in
                             let q7 := beds z
                             have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q43 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
                               (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage y q5) => have q41 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run i))).C)))
                               (q10 : Rep q8.stage x q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx
                               (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ x _ q9 q11 q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Slab
                               (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ y _ (fun i => q5 (q8.run i)) q12 (@Rep.reidx _ q7 _ y q5 q6 q8) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q13 :);
                               have q40 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Slab.Hom (q9 (q15.run i)) (q5 (q8.run (q15.run i)))) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                               Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) :); have q19 := (Transfer.Prog.models_push _
                               (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ x _ (fun i => q9 (q15.run i)) q18 (@Rep.reidx _ q7 _ x q9 q10 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                               (Catalog.tokens ρ.1.2.C))) q7 _ y _ (fun i => q5 (q8.run (q15.run i))) q19 (Rep.reidx (@Rep.reidx _ q7 _ y q5 q6 q8) q15) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q20 :);
                               have q39 := (fun (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → Slab.Hom (q9 (q15.run (q22.run i))) (q5 (q8.run (q15.run (q22.run i))))) (q24 : Rep q22.stage g q23) => have q25 := (Rep.reidx
                               (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run (q22.run i)))))
                               (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Rep.reidx (Rep.reidx (@Rep.reidx _ q7 _ y q5 q6 q8) q15) q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                               (Catalog.tokens ρ.2.C))) q7 _ y _ (fun i => q5 (q8.run (q15.run (q22.run i)))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ y _ (fun i => q5
                               (q8.run (q15.run (q22.run i)))) q28 q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q7 _ x _ (fun i => q9 (q15.run (q22.run i))) q29
                               (@Rep.reidx _ q7 _ x _ (@Rep.reidx _ q7 _ x q9 q10 q15) q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.2 ρ.1.1.2) (links x y) _ f _ (fun i => q16 (q22.run i)) q30
                               (@Rep.reidx _ _ _ f q16 q17 q22) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links x y) _ g _ q23 q31 q24 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                               ρ.1.1.1.1.2 = ρ.1.1.1.2 ∧ ρ.1.2 ≍ ρ.2) _ _ q32 :); have q38 := (fun (q34 : Reidx q22.stage) (q35 : ∀ (i : ShelfModel.Sample), q5 (q8.run (q15.run (q22.run (q34.run i)))) = q5 (q8.run (q15.run (q22.run
                               (q34.run i)))) ∧ q16 (q22.run (q34.run i)) ≍ q23 (q34.run i)) => have q37 := (Transfer.finish _ _ (@Transfer.tr_eq _ _ _ f g _ _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q16 q17 q22) q34)
                               (@Rep.reidx _ _ _ g q23 q24 q34)) (fun (q36 : ShelfModel.Sample) => q0 _ (q35 q36)) :); (Transfer.doneBase q34.stage _ q37 :) :); (Transfer.dischargeProof _ _ _ e _ q33 q38 :) :); (Transfer.discharge _ _
                               (links x y) _ _ q21 q39 :) :); (Transfer.discharge _ _ (links x y) _ _ q14 q40 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                               (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q41 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                               (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q45 :)
                             exact Transfer.doneClose _ _ q47); clear x y f g e; intro capture y x f g e); exact eq_of_heq e.2]

variable (ω) (v : Mode z) (s : HFinset (keys (abc z)))

def shelf : idx s ⟶ᵢ beds z := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Finset (Alphabet.Key (letters (delta% (delta% ρ.1).2)))) (fun ρ => FiniteEnum.Seq (delta% ρ.2) → Material
  (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => tray (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Finset (Alphabet.Key (letters (delta% (delta% ρ.1).2))))
  (HFinset (keys (abc z))) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) s) (Arr
  (FiniteEnum.idx s) (beds z)) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    let q16 := HFinset (keys (abc z))
                                    have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2
                                      (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                      (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters
                                      (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                      (GermKit.U.standard (Type 1)) _ (keys (abc z)) _ (fun i => Alphabet.Key (letters (q2 (q4.run i)))) (@Transfer.Prog.models_empty q4.stage) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                      Finset ρ.2) _ _ q11 :); have q27 := (fun (q13 : Reidx q4.stage) (q14 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q2 (q4.run (q13.run i)))))) (q15 : Rep q13.stage s q14) =>
                                      have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q4) q13) :);
                                      have q18 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q13.run i)) q17 (@Rep.reidx _ _ _ v q5 q6 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                      Finset (Alphabet.Key (letters ρ.1.2))) q16 _ s _ q14 q18 q15 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _ (fun i => Alphabet.Key
                                      (letters (q2 (q4.run (q13.run i))))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                      (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q17))) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q16 _ s _ q14 q20 q15 :);
                                      have q22 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (FiniteEnum.idx s) _ (fun i =>
                                      FiniteEnum.Seq (q14 i)) (@Transfer.Prog.models_empty q13.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (beds z) _ (fun i => Slab (Catalog.Sym
                                      (Catalog.tokens (q2 (q4.run (q13.run i))).C))) q23 (@Transfer.Prog.rep_readType _ _ _ _ _ q17) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :);
                                      have q26 := (@Transfer.Prog.fits q13.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => FiniteEnum.Seq ρ.2 → Material ρ.1.1.2) (fun ρ =>
                                      tray ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                                      Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) s) (Arr (FiniteEnum.idx s) (beds z)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
                                      (q13.run i))⟩, q5 (q13.run i)⟩, q14 i⟩) q19 q25 :); (Transfer.doneBase q13.stage _ q26 :) :); (Transfer.discharge _ _ q16 _ _ q12 q27 :) :); (Transfer.discharge _ _ (modes z) _ _
                                      (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q28 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q30 :)
                                    exact Transfer.doneClose _ _ q32))
def room := Bed.pi (shelf v s)

/-- Reference assignment (variables on set interpreted by themselves). -/
def rack : Firing (room v s) := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Finset (Alphabet.Key (letters (delta% (delta% ρ.1).2)))) (fun ρ => Assign (stockroom (delta% (delta% ρ.1).2) (delta% ρ.2)))
  (fun ρ => racked (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Finset (Alphabet.Key (letters (delta% (delta% ρ.1).2)))) (HFinset (keys (abc z)))
  (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) s) (firings (room v s)) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     let q11 := keys (abc z)
                                     let q17 := HFinset q11
                                     let q23 := FiniteEnum.idx s
                                     have q31 := @Bed.pi._proof_2 z _ (@instHFiniteIdx q11 s) (shelf v s)
                                     have q65 := fun (q37 : ShelfModel.Stage) => have q63 := (fun (q38 : ShelfModel.Sample → Frame) (q39 : Rep q37 z.f q38) => have q61 := (fun (q40 : Reidx q37) (q41 : (i : ShelfModel.Sample) → Option (q38
                                       (q40.run i)).K.V) (q42 : Rep q40.stage v q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q38 (q40.run i)))
                                       (@Transfer.Prog.models_empty q40.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q40.stage)
                                       (@Rep.reidx q37 _ _ z.f q38 q39 q40))) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                       (GermKit.U.standard (Type 1)) _ q11 _ (fun i => Alphabet.Key (letters (q38 (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       Finset ρ.2) _ _ q45 :); have q60 := (fun (q47 : Reidx q40.stage) (q48 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q38 (q40.run (q47.run i)))))) (q49 : Rep q47.stage s q48) =>
                                       have q50 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q38 (q40.run (q47.run i))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q39 q40) q47) :);
                                       have q51 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q41 (q47.run i)) q50 (@Rep.reidx _ _ _ v q41 q42 q47) :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Finset (Alphabet.Key (letters ρ.1.2))) q17 _ s _ q48 q51 q49 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q11 _ (fun i => Alphabet.Key (letters (q38
                                       (q40.run (q47.run i))))) (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q47.stage)
                                       (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q50))) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q17 _ s _ q48 q53 q49 :); have q55 := (Transfer.Prog.rep_readType _
                                       (fun ρ => FiniteEnum.Seq ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => FiniteEnum.Seq (q48 i))
                                       (@Transfer.Prog.models_empty q47.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (beds z) _ (fun i => Slab (Catalog.Sym (Catalog.tokens (q38
                                       (q40.run (q47.run i))).C))) q56 (@Transfer.Prog.rep_readType _ _ _ _ _ q50) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :); have q59 := (@Transfer.Prog.fits q47.stage
                                       ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => FiniteEnum.Seq ρ.2 → Material ρ.1.1.2) (fun ρ => tray ρ.1.2 ρ.2) (Transfer.Prog.push
                                       ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) s) (Arr q23 (beds z)) (fun i => ⟨⟨⟨PUnit.unit, q38 (q40.run (q47.run i))⟩, q41 (q47.run i)⟩, q48 i⟩) q52 q58 :);
                                       (Transfer.doneBase q47.stage _ q59 :) :); (Transfer.discharge _ _ q17 _ _ q46 q60 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q37 _ _ _ _ (@Transfer.Prog.models_push q37
                                       (PUnit.{1}) _ _ _ z.f _ q38 (@Transfer.Prog.models_empty q37) q39)) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type 2) Frame) q63 :)
                                     have q67 := @instHFiniteIdx q11 s
                                     have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q75 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2
                                       (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                       (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters
                                       (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type 1) (GermKit.U.standard (Type 1)) _ q11 _ (fun i => Alphabet.Key (letters (q2 (q4.run i)))) (@Transfer.Prog.models_empty q4.stage) q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       Finset ρ.2) _ _ q12 :); have q74 := (fun (q14 : Reidx q4.stage) (q15 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q2 (q4.run (q14.run i)))))) (q16 : Rep q14.stage s q15) =>
                                       have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage)
                                       (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx _ _ _ z.f _
                                       (Rep.reidx q3 q4) q14))) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
                                       (Type 1)) _ q11 _ (fun i => Alphabet.Key (letters (q2 (q4.run (q14.run i))))) (@Transfer.Prog.models_empty q14.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Finset ρ.2) q17 _ s _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                       (GermKit.U.standard Type) _ q23 _ (fun i => FiniteEnum.Seq (q15 i)) (@Transfer.Prog.models_empty q14.stage) q22 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q24 :);
                                       have q72 := (fun (q26 : Reidx q14.stage) (q27 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (q15 (q26.run i)))) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                       (fun i => q2 (q4.run (q14.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q26) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q14.run (q26.run i))) q28 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q14) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Finset
                                       (Alphabet.Key (letters ρ.1.2))) q17 _ s _ (fun i => q15 (q26.run i)) q29 (@Rep.reidx _ q17 _ s q15 q16 q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
                                       (Type 1)) _ q11 _ (fun i => Alphabet.Key (letters (q2 (q4.run (q14.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                       (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q28))) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Finset ρ.2) q17 _ s _ (fun i => q15 (q26.run i)) q32 (@Rep.reidx _ q17 _ s q15 q16 q26) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q33 :);
                                       have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => FiniteEnum.Seq (q15 (q26.run i))) q28 q34 :);
                                       have q36 := (@Transfer.Prog.models_assumeProof q26.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type)
                                       (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q23) (@instHFiniteIdx q11 s) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q14.run
                                       (q26.run i)))⟩, FiniteEnum.Seq (q15 (q26.run i))⟩) q27 q35 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ q30 :); have q68 := (@Transfer.Prog.models_push q26.stage
                                       ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (Arr q23 (beds z)) (Transfer.Prog.assumeProof
                                       ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) (HFinite q23) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type)
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q23) q67) (shelf v s) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q14.run (q26.run i)))⟩, FiniteEnum.Seq (q15
                                       (q26.run i))⟩, q27 i⟩) (fun i => tray (q5 (q14.run (q26.run i))) (q15 (q26.run i))) q36 q66 :); have q69 := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
                                       (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (room v s) (fun i => ⟨PUnit.unit, q2 (q4.run (q14.run (q26.run i)))⟩) (fun
                                       (i : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q4.run (q14.run (q26.run i)))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q14.run (q26.run i)))).C)) (FiniteEnum.Seq (q15
                                       (q26.run i))) (Fintype.ofFinite (FiniteEnum.Seq (q15 (q26.run i)))) (tray (q5 (q14.run (q26.run i))) (q15 (q26.run i)))) q28 (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q68) :);
                                       have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q69 :); have q71 := (@Transfer.Prog.fits q26.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Finset (Alphabet.Key
                                       (letters ρ.1.2))) (fun ρ => Assign (stockroom ρ.1.2 ρ.2)) (fun ρ => racked ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Finset (Alphabet.Key
                                       (letters ρ.1.2))) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) s)
                                       (firings (room v s)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q14.run (q26.run i)))⟩, q5 (q14.run (q26.run i))⟩, q15 (q26.run i)⟩) q30 q70 :); (Transfer.doneBase q26.stage _ q71 :) :);
                                       (Transfer.dischargeProof _ _ _ (id (@instHFiniteIdx q11 s)) _ (Transfer.tr_fact (IsHFinite q23) _ q25) q72 :) :); (Transfer.discharge _ _ q17 _ _ q13 q74 :) :); (Transfer.discharge _ _ (modes z) _ _
                                       (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q75 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q77 :)
                                     exact Transfer.doneClose _ _ q79))

theorem shelf_val (i : idx s) :
    shelf v s i = fuel v (atIdx s i) := by (suffices q0 : ∀ (capture : Frame), ∀ (x6 : Finset (Alphabet.Key (letters capture))), ∀ (x7 : Option capture.K.V), ∀ (x8 : FiniteEnum.Seq x6), @Eq (Slab (Catalog.Sym (Catalog.tokens capture.C)))
                                              (tray x7 x6 x8) (temper x7 ((fun i => DFunLike.coe (emb x6) i) x8)) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               let q8 := keys (abc z)
                                               let q14 := HFinset q8
                                               let q28 := FiniteEnum.idx s
                                               have q64 := fun (q36 : ShelfModel.Stage) => have q62 := (fun (q37 : ShelfModel.Sample → Frame) (q38 : Rep q36 z.f q37) => have q60 := (fun (q39 : Reidx q36)
                                                 (q40 : (i : ShelfModel.Sample) → Option (q37 (q39.run i)).K.V) (q41 : Rep q39.stage v q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _
                                                 (fun i => letters (q37 (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                 (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx q36 _ _ z.f q37 q38 q39))) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q42 :);
                                                 have q44 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Key (letters (q37 (q39.run i))))
                                                 (@Transfer.Prog.models_empty q39.stage) q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q44 :); have q59 := (fun (q46 : Reidx q39.stage)
                                                 (q47 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q37 (q39.run (q46.run i)))))) (q48 : Rep q46.stage s q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                 (fixed Frame) _ z.f _ (fun i => q37 (q39.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q38 q39) q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Option ρ.2.K.V) (modes z) _ v _ (fun i => q40 (q46.run i)) q49 (@Rep.reidx _ _ _ v q40 q41 q46) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key
                                                 (letters ρ.1.2))) q14 _ s _ q47 q50 q48 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Key (letters (q37 (q39.run
                                                 (q46.run i))))) (@Transfer.Prog.models_empty q46.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q46.stage)
                                                 (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q49))) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ s _ q47 q52 q48 :);
                                                 have q54 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q28 _ (fun i =>
                                                 FiniteEnum.Seq (q47 i)) (@Transfer.Prog.models_empty q46.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (beds z) _ (fun i => Slab
                                                 (Catalog.Sym (Catalog.tokens (q37 (q39.run (q46.run i))).C))) q55 (@Transfer.Prog.rep_readType _ _ _ _ _ q49) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :);
                                                 have q58 := (@Transfer.Prog.fits q46.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => FiniteEnum.Seq ρ.2 → Material ρ.1.1.2)
                                                 (fun ρ => tray ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q14 (Transfer.Prog.push
                                                 ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) s) (Arr q28 (beds z)) (fun i =>
                                                 ⟨⟨⟨PUnit.unit, q37 (q39.run (q46.run i))⟩, q40 (q46.run i)⟩, q47 i⟩) q51 q57 :); (Transfer.doneBase q46.stage _ q58 :) :); (Transfer.discharge _ _ q14 _ _ q45 q59 :) :);
                                                 (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q36 _ _ _ _ (@Transfer.Prog.models_push q36 (PUnit.{1}) _ _ _ z.f _ q37 (@Transfer.Prog.models_empty q36) q38)) q60 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 2) Frame) q62 :)
                                               have q90 := fun (q1 : ShelfModel.Stage) => have q88 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                 (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q6 :);
                                                 have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Key (letters (q2 i))) (@Transfer.Prog.models_empty q1) q7 :);
                                                 have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q9 :); have q87 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q2 (q11.run i)))))
                                                 (q13 : Rep q11.stage s q12) => have q85 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → Option (q2 (q11.run (q15.run i))).K.V) (q17 : Rep q15.stage v q16) =>
                                                 have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
                                                 (Rep.reidx q3 q11) q15) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _
                                                 (fun i => letters (q2 (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q20 :);
                                                 have q22 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Key (letters (q2 (q11.run (q15.run i)))))
                                                 (@Transfer.Prog.models_empty q15.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ s _ (fun i => q12 (q15.run i)) q22 (@Rep.reidx _ q14 _ s q12 q13 q15) :);
                                                 have q24 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q23 :); have q84 := (fun (q25 : Reidx q15.stage) (q26 : (i : ShelfModel.Sample) → FiniteEnum.Seq (q12 (q15.run
                                                 (q25.run i)))) (q27 : Rep q25.stage i q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q11.run (q15.run (q25.run i)))))
                                                 (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q25.stage)
                                                 (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q11) q15) q25))) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q29 :);
                                                 have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Key (letters (q2 (q11.run (q15.run (q25.run i))))))
                                                 (@Transfer.Prog.models_empty q25.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ s _ (fun i => q12 (q15.run (q25.run i))) q31 (@Rep.reidx _ q14 _ s _
                                                 (@Rep.reidx _ q14 _ s q12 q13 q15) q25) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                 (GermKit.U.standard Type) _ q28 _ (fun i => FiniteEnum.Seq (q12 (q15.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Type 1) (GermKit.U.standard (Type 1)) _ (beds z) _ (fun i => Slab (Catalog.Sym (Catalog.tokens (q2 (q11.run (q15.run (q25.run i)))).C))) q34 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q11) q15) q25))) :);
                                                 have q65 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q15.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx
                                                 (Rep.reidx q3 q11) q15) q25) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q16 (q25.run i)) q65 (@Rep.reidx _ _ _ v q16 q17 q25) :);
                                                 have q67 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q14 _ s _ (fun i => q12 (q15.run (q25.run i))) q66 (Rep.reidx
                                                 (@Rep.reidx _ q14 _ s q12 q13 q15) q25) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q67 :); have q69 := (@Transfer.Prog.models_push q25.stage
                                                 ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2) (Arr q28 (beds z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 1) (GermKit.U.standard (Type 1))
                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q28) (beds z)) (shelf v s) (fun i => ⟨⟨PUnit.unit, FiniteEnum.Seq (q12 (q15.run
                                                 (q25.run i)))⟩, Slab (Catalog.Sym (Catalog.tokens (q2 (q11.run (q15.run (q25.run i)))).C))⟩) (fun i => tray (q16 (q25.run i)) (q12 (q15.run (q25.run i)))) q35 q68 :);
                                                 have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q28 _ i _ q26 q69 q27 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q28 (beds z) (shelf v s) i) _ q70 :);
                                                 have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@atIdx._proof_1 q8 s) _ q32 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i =>
                                                 Alphabet.Key (letters (q2 (q11.run (q15.run (q25.run i)))))) q34 q30 :); have q74 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2)
                                                 (Arr q28 q8) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 1) (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                 (GermKit.U.standard Type) Transfer.Prog.empty q28) q8) (atIdx s) (fun i => ⟨⟨PUnit.unit, FiniteEnum.Seq (q12 (q15.run (q25.run i)))⟩, Alphabet.Key (letters (q2 (q11.run (q15.run
                                                 (q25.run i)))))⟩) (fun i i_1 => DFunLike.coe (emb (q12 (q15.run (q25.run i)))) i_1) q73 q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q28 _ i _ q26 q74 q27 :);
                                                 have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q28 q8 (atIdx s) i) _ q75 :); have q77 := (@Transfer.Prog.models_push q25.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V)
                                                 (fun ρ => Alphabet.Key (letters ρ.1.2)) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                 (fixed Frame) Transfer.Prog.empty z.f) v) (ieval (atIdx s) i) (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q15.run (q25.run i)))⟩, q16 (q25.run i)⟩) (fun i => DFunLike.coe (emb (q12 (q15.run
                                                 (q25.run i)))) (q26 i)) q66 q76 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v (ieval (atIdx s) i)) _ q77 :); have q79 := (Transfer.tr_eq _ _ (ieval (shelf v s) i)
                                                 (fuel v (ieval (atIdx s) i)) _ _ q71 q78 :); have q82 := (fun (q80 : ShelfModel.Sample) => q0 (q2 (q11.run (q15.run (q25.run q80)))) (q12 (q15.run (q25.run q80))) (q16 (q25.run q80))
                                                 (q26 q80) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q79 q82) :) :); (Transfer.discharge _ _ q28 _ _ q24 q84 :) :); (Transfer.discharge _ _ (modes z) _ _
                                                 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q11))) q85 :) :);
                                                 (Transfer.discharge _ _ q14 _ _ q10 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q88 :)
                                               exact Transfer.doneClose _ _ q90); clear v s shelf_val i; intro capture s v i); rfl

set_option maxHeartbeats 4000000 in
/-- Freeness from componentwise sink rule. -/
theorem free_rack (h : (stock z).Fits s) : (rack v s).Free ω v s := by
  have := h.1
  have t (i) : Bed.Mirror ω (shelf v s i) := by
    rw [shelf_val]; exact mirror_fuel ω v (h.2 _ (mem ..))
  have m : (room v s).Mirror ω := .pi t
  refine ⟨m,⟨m.ready,?_⟩,?_⟩
  · intro j hj
    by_cases p : j ∈ s
    · obtain ⟨i,rfl⟩ := cover s p
      refine (same_sink ?_).mpr ((t i).face m.ready (Link.face_proj _ i))
      (suffices q0 : ∀ (capture : Frame), ∀ (x16 : Option capture.K.V), ∀ (x17 : Finset (Alphabet.Key (letters capture))), ∀ (x18 : FiniteEnum.Seq x17), ∀ (x19 : Finite (FiniteEnum.Seq x17)), @And (@Eq (Slab (Catalog.Sym
         (Catalog.tokens capture.C))) (temper x16 ((fun i => DFunLike.coe (emb x17) i) x18)) (tray x16 x17 x18)) (@HEq (@Slab.Hom (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.pi (Catalog.Slot
         (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (FiniteEnum.Seq x17) (@Fintype.ofFinite (FiniteEnum.Seq x17) (Bed.pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, FiniteEnum.Seq x17⟩, x19⟩, tray x16 x17⟩)) (tray x16 x17))
         (temper x16 ((fun i => DFunLike.coe (emb x17) i) x18))) (racked x16 x17 ((fun i => DFunLike.coe (emb x17) i) x18)) (@Slab.Hom (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.pi
         (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (FiniteEnum.Seq x17) (@Fintype.ofFinite (FiniteEnum.Seq x17) (Bed.pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, FiniteEnum.Seq x17⟩, x19⟩, tray x16 x17⟩))
         (tray x16 x17)) (tray x16 x17 x18)) (Pi.evalAddMonoidHom (fun i => (tray x16 x17 i).A) x18)) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed Frame
          let q10 := fixed Alphabet
          let q13 := GermKit.U.standard (Type 1)
          let q14 := keys (abc z)
          let q20 := HFinset q14
          let q29 := FiniteEnum.idx s
          let q41 := ieval (atIdx s) i
          let q57 := beds z
          let q59 := shelf v s
          let q82 := Arr q29 q57
          have q89 := fun (q60 : ShelfModel.Stage) => have q87 := (fun (q61 : ShelfModel.Sample → Frame) (q62 : Rep q60 z.f q61) => have q85 := (fun (q63 : Reidx q60) (q64 : (i : ShelfModel.Sample) → Option (q61 (q63.run i)).K.V)
            (q65 : Rep q63.stage v q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ (abc z) _ (fun i => letters (q61 (q63.run i))) (@Transfer.Prog.models_empty q63.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10
            (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx q60 q4 _ z.f q61 q62 q63))) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Alphabet.Key ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q13 _ q14 _ (fun i => Alphabet.Key (letters (q61 (q63.run i)))) (@Transfer.Prog.models_empty q63.stage) q67 :);
            have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q68 :); have q84 := (fun (q70 : Reidx q63.stage) (q71 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q61 (q63.run (q70.run i))))))
            (q72 : Rep q70.stage s q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q61 (q63.run (q70.run i))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx (Rep.reidx q62 q63) q70) :);
            have q74 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q64 (q70.run i)) q73 (@Rep.reidx _ _ _ v q64 q65 q70) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key
            (letters ρ.1.2))) q20 _ s _ q71 q74 q72 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q13 _ q14 _ (fun i => Alphabet.Key (letters (q61 (q63.run (q70.run i))))) (@Transfer.Prog.models_empty q70.stage)
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q70.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (abc._proof_1 z) _ q73))) :);
            have q77 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q20 _ s _ q71 q76 q72 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) (GermKit.U.standard Type) _ q29 _ (fun i => FiniteEnum.Seq (q71 i)) (@Transfer.Prog.models_empty q70.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q13 _ q57 _ (fun i => Slab (Catalog.Sym
            (Catalog.tokens (q61 (q63.run (q70.run i))).C))) q79 (@Transfer.Prog.rep_readType _ _ _ _ _ q73) :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q80 :); have q83 := (@Transfer.Prog.fits q70.stage
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => FiniteEnum.Seq ρ.2 → Material ρ.1.1.2) (fun ρ => tray ρ.1.2 ρ.2) (Transfer.Prog.push
            ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Frame) q4 Transfer.Prog.empty z.f) v) s) q82 (fun i => ⟨⟨⟨PUnit.unit, q61 (q63.run (q70.run i))⟩, q64 (q70.run i)⟩, q71 i⟩) q75 q81 :); (Transfer.doneBase q70.stage _ q83 :) :); (Transfer.discharge _ _ q20 _ _ q69 q84 :) :);
            (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q60 _ _ _ _ (@Transfer.Prog.models_push q60 (PUnit.{1}) _ q4 _ z.f _ q61 (@Transfer.Prog.models_empty q60) q62)) q85 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 (Type 2) Frame) q87 :)
          let q96 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q29
          have q98 := @instHFiniteIdx q14 s
          let q101 := room v s
          have q149 := fun (q103 : ShelfModel.Stage) => have q147 := (fun (q104 : ShelfModel.Sample → Frame) (q105 : Rep q103 z.f q104) => have q145 := (fun (q106 : Reidx q103) (q107 : (i : ShelfModel.Sample) → Option (q104
            (q106.run i)).K.V) (q108 : Rep q106.stage v q107) => have q109 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ (abc z) _ (fun i => letters (q104 (q106.run i))) (@Transfer.Prog.models_empty q106.stage)
            (@Transfer.Prog.rep_read _ _ _ _ _ q10 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q106.stage) (@Rep.reidx q103 q4 _ z.f q104 q105 q106))) :);
            have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q13 _ q14 _ (fun i => Alphabet.Key (letters (q104 (q106.run i))))
            (@Transfer.Prog.models_empty q106.stage) q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q111 :); have q144 := (fun (q113 : Reidx q106.stage) (q114 : (i : ShelfModel.Sample) → Finset (Alphabet.Key
            (letters (q104 (q106.run (q113.run i)))))) (q115 : Rep q113.stage s q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q104 (q106.run (q113.run i))) (@Transfer.Prog.models_empty q113.stage)
            (Rep.reidx (Rep.reidx q105 q106) q113) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ (abc z) _ (fun i => letters (q104
            (q106.run (q113.run i)))) (@Transfer.Prog.models_empty q113.stage) q117 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ =>
            Type 1) q13 _ q14 _ (fun i => Alphabet.Key (letters (q104 (q106.run (q113.run i))))) (@Transfer.Prog.models_empty q113.stage) q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q20 _ s _ q114 q120 q115 :);
            have q122 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q29 _ (fun i => FiniteEnum.Seq (q114 i))
            (@Transfer.Prog.models_empty q113.stage) q122 :); have q124 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q123 :); have q142 := (fun (q125 : Reidx q113.stage) (q126 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq
            (q114 (q125.run i)))) => have q127 := (Rep.reidx (Rep.reidx (Rep.reidx q105 q106) q113) q125 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q104 (q106.run (q113.run (q125.run i))))
            (@Transfer.Prog.models_empty q125.stage) q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q107 (q113.run (q125.run i))) q128 (@Rep.reidx _ _ _ v _
            (@Rep.reidx _ _ _ v q107 q108 q113) q125) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q20 _ s _ (fun i => q114 (q125.run i)) q129 (Rep.reidx q115 q125) :);
            have q131 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q13 _ q14 _ (fun i => Alphabet.Key (letters (q104 (q106.run (q113.run (q125.run i)))))) (@Transfer.Prog.models_empty q125.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q125.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (abc._proof_1 z) _ q128))) :); have q132 := (Transfer.Prog.models_push _ (fun ρ =>
            Finset ρ.2) q20 _ s _ (fun i => q114 (q125.run i)) q131 (Rep.reidx q115 q125) :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ q29 _ (fun i => FiniteEnum.Seq (q114 (q125.run i))) q128 q133 :); have q135 := (@Transfer.Prog.models_assumeProof q125.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ q96 q98
            (fun i => ⟨⟨PUnit.unit, q104 (q106.run (q113.run (q125.run i)))⟩, FiniteEnum.Seq (q114 (q125.run i))⟩) q126 q134 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q89) _ q130 :);
            have q137 := (@Transfer.Prog.models_push q125.stage ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q82 (Transfer.Prog.assumeProof
            ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) (HFinite q29) q96 q98) q59 (fun i => ⟨⟨⟨PUnit.unit, q104 (q106.run (q113.run (q125.run i)))⟩, FiniteEnum.Seq (q114 (q125.run i))⟩, q126 i⟩) (fun i => tray (q107
            (q113.run (q125.run i))) (q114 (q125.run i))) q135 q136 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.pi._proof_2 z _ (@instHFiniteIdx q14 s) q59) _ q137 :); have q139 := (@Transfer.Prog.models_push q125.stage
            ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q57 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q101 (fun i => ⟨PUnit.unit, q104 (q106.run (q113.run (q125.run i)))⟩)
            (fun (x66 : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (q104 (q106.run (q113.run (q125.run x66)))).C)) (Catalog.Sym (Catalog.tokens (q104 (q106.run (q113.run (q125.run x66)))).C)) (FiniteEnum.Seq (q114
            (q125.run x66))) (Fintype.ofFinite (FiniteEnum.Seq (q114 (q125.run x66)))) (tray (q107 (q113.run (q125.run x66))) (q114 (q125.run x66)))) q128 q138 :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Assign ρ.2) _ _ q139 :); have q141 := (@Transfer.Prog.fits q125.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => Assign (stockroom ρ.1.2 ρ.2)) (fun ρ =>
            racked ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) s) (firings q101) (fun i => ⟨⟨⟨PUnit.unit, q104 (q106.run (q113.run (q125.run i)))⟩, q107 (q113.run (q125.run i))⟩, q114 (q125.run i)⟩) q130 q140 :);
            (Transfer.doneBase q125.stage _ q141 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteIdx q14 s)) _ (Transfer.tr_fact (IsHFinite q29) _ q124) q142 :) :); (Transfer.discharge _ _ q20 _ _ q112 q144 :) :);
            (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q103 _ _ _ _ (@Transfer.Prog.models_push q103 (PUnit.{1}) _ q4 _ z.f _ q104 (@Transfer.Prog.models_empty q103) q105)) q145 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103 (Type 2) Frame) q147 :)
          let q155 := Firing.send (rack v s) v q41
          have q172 := fun (q1 : ShelfModel.Stage) => have q170 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q168 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Option (q2 (q5.run i)).K.V)
            (q7 : Rep q5.stage v q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
            (abc._proof_1 z) _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ (abc z) _ (fun i => letters (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q9 :); have q12 := (Transfer.Prog.rep_readType _
            (fun ρ => Alphabet.Key ρ.2) _ _ q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q13 _ q14 _ (fun i => Alphabet.Key (letters (q2 (q5.run i)))) (@Transfer.Prog.models_empty q5.stage) q12 :);
            have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q15 :); have q167 := (fun (q17 : Reidx q5.stage) (q18 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q2 (q5.run (q17.run i))))))
            (q19 : Rep q17.stage s q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ (abc z) _ (fun i => letters (q2 (q5.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage)
            (@Transfer.Prog.rep_read _ _ _ _ _ q10 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q3 q5) q17))) :);
            have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q13 _ q14 _ (fun i => Alphabet.Key (letters (q2 (q5.run (q17.run i)))))
            (@Transfer.Prog.models_empty q17.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q20 _ s _ q18 q23 q19 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q24 :);
            have q166 := (fun (q26 : Reidx q17.stage) (q27 : (i : ShelfModel.Sample) → FiniteEnum.Seq (q18 (q26.run i))) (q28 : Rep q26.stage i q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2
            (q5.run (q17.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q17) q26) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q30 :);
            have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q10 _ (abc z) _ (fun i => letters (q2 (q5.run (q17.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q31 :); have q33 := (Transfer.Prog.rep_readType _
            (fun ρ => Alphabet.Key ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q13 _ q14 _ (fun i => Alphabet.Key (letters (q2 (q5.run (q17.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) q33 :);
            have q35 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q20 _ s _ (fun i => q18 (q26.run i)) q34 (@Rep.reidx _ q20 _ s q18 q19 q26) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q35 :);
            have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q29 _ (fun i => FiniteEnum.Seq (q18 (q26.run i))) (@Transfer.Prog.models_empty q26.stage) q36 :); have q38 := (Transfer.Prog.tr_readProp _
            (fun ρ => Finite ρ.2) _ _ q37 :); have q164 := (fun (q39 : Reidx q26.stage) (q40 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (q18 (q26.run (q39.run i))))) => have q42 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q5) q17) q26) q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q17.run (q26.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage) q42 :);
            have q44 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q6 q7 q17) q26) q39 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q6 (q17.run (q26.run
            (q39.run i)))) q43 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q13 _ q14 _ (fun i => Alphabet.Key (letters (q2 (q5.run (q17.run (q26.run (q39.run i))))))) (@Transfer.Prog.models_empty q39.stage)
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (abc._proof_1 z) _ q43))) :);
            have q47 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q20 _ s _ (fun i => q18 (q26.run (q39.run i))) q46 (@Rep.reidx _ q20 _ s _ (@Rep.reidx _ q20 _ s q18 q19 q26) q39) :); have q48 := (Transfer.Prog.rep_readType _
            (fun ρ => FiniteEnum.Seq ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q29 _ (fun i => FiniteEnum.Seq (q18 (q26.run (q39.run i))))
            (@Transfer.Prog.models_empty q39.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q13 _ q14 _ (fun i => Alphabet.Key (letters (q2 (q5.run (q17.run (q26.run (q39.run i))))))) q49
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (abc._proof_1 z) _ q43))) :);
            have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@atIdx._proof_1 q14 s) _ q47 :); have q52 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2) (Arr q29 q14) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type) (fun ρ => Type 1) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q29) q14) (atIdx s) (fun i => ⟨⟨PUnit.unit, FiniteEnum.Seq (q18 (q26.run
            (q39.run i)))⟩, Alphabet.Key (letters (q2 (q5.run (q17.run (q26.run (q39.run i))))))⟩) (fun i i_1 => DFunLike.coe (emb (q18 (q26.run (q39.run i)))) i_1) q50 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) q29 _ i _ (fun i => q27 (q39.run i)) q52 (Rep.reidx q28 q39) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q29 q14 (atIdx s) i) _ q53 :); have q55 := (@Transfer.Prog.models_push q39.stage
            ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key (letters ρ.1.2)) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Frame) q4 Transfer.Prog.empty z.f) v) q41 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q17.run (q26.run (q39.run i))))⟩, q6 (q17.run (q26.run (q39.run i)))⟩) (fun i => DFunLike.coe (emb (q18 (q26.run (q39.run i)))) (q27
            (q39.run i))) q45 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v q41) _ q55 :); have q58 := (@Transfer.Prog.models_push q39.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) q57 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (fuel v q41) (fun i => ⟨PUnit.unit, q2 (q5.run (q17.run (q26.run (q39.run i))))⟩) (fun i => temper (q6 (q17.run (q26.run
            (q39.run i)))) (DFunLike.coe (emb (q18 (q26.run (q39.run i)))) (q27 (q39.run i)))) q43 q56 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q89) _ (@Transfer.Prog.models_push _ _ _ q20 _ s _ _ q45
            (@Rep.reidx _ q20 _ s _ (@Rep.reidx _ q20 _ s q18 q19 q26) q39)) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q13 _ q57 _ (fun i => Slab (Catalog.Sym (Catalog.tokens (q2 (q5.run (q17.run (q26.run
            (q39.run i))))).C))) q49 (@Transfer.Prog.rep_readType _ _ _ _ _ q43) :); have q92 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2) q82 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type) (fun ρ => Type 1) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q29) q57) q59 (fun i => ⟨⟨PUnit.unit, FiniteEnum.Seq (q18 (q26.run (q39.run i)))⟩, Slab
            (Catalog.Sym (Catalog.tokens (q2 (q5.run (q17.run (q26.run (q39.run i))))).C))⟩) (fun i => tray (q6 (q17.run (q26.run (q39.run i)))) (q18 (q26.run (q39.run i)))) q91 q90 :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) q29 _ i _ (fun i => q27 (q39.run i)) q92 (Rep.reidx q28 q39) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q29 q57 q59 i) _ q93 :); have q95 := (@Transfer.Prog.models_push q39.stage
            ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) q57 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (fuel v q41)) (ieval q59 i) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q17.run (q26.run (q39.run i))))⟩, temper (q6 (q17.run
            (q26.run (q39.run i)))) (DFunLike.coe (emb (q18 (q26.run (q39.run i)))) (q27 (q39.run i)))⟩) (fun i => tray (q6 (q17.run (q26.run (q39.run i)))) (q18 (q26.run (q39.run i))) (q27 (q39.run i))) q58 q94 :);
            have q97 := (@Transfer.Prog.models_assumeProof q39.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ q96 (@instHFiniteIdx q14 s) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q17.run (q26.run
            (q39.run i))))⟩, FiniteEnum.Seq (q18 (q26.run (q39.run i)))⟩) q40 (@Transfer.Prog.models_push _ _ _ _ _ q29 _ _ q43 q48) :); have q99 := (@Transfer.Prog.models_push q39.stage
            ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q82 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2)
            (HFinite q29) q96 q98) q59 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q17.run (q26.run (q39.run i))))⟩, FiniteEnum.Seq (q18 (q26.run (q39.run i)))⟩, q40 i⟩) (fun i => tray (q6 (q17.run (q26.run (q39.run i)))) (q18 (q26.run
            (q39.run i)))) q97 q90 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.pi._proof_2 z _ (@instHFiniteIdx q14 s) q59) _ q99 :); have q102 := (@Transfer.Prog.models_push q39.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab
            (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q57 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q57 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Frame) q4 Transfer.Prog.empty z.f) (fuel v q41)) (ieval q59 i)) q101 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q17.run (q26.run (q39.run i))))⟩, temper (q6 (q17.run (q26.run (q39.run i)))) (DFunLike.coe (emb (q18 (q26.run
            (q39.run i)))) (q27 (q39.run i)))⟩, tray (q6 (q17.run (q26.run (q39.run i)))) (q18 (q26.run (q39.run i))) (q27 (q39.run i))⟩) (fun (x89 : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q5.run (q17.run (q26.run
            (q39.run x89))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q5.run (q17.run (q26.run (q39.run x89))))).C)) (FiniteEnum.Seq (q18 (q26.run (q39.run x89)))) (Fintype.ofFinite (FiniteEnum.Seq (q18 (q26.run (q39.run x89))))) (tray (q6
            (q17.run (q26.run (q39.run x89)))) (q18 (q26.run (q39.run x89))))) q95 q100 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q149) _ (@Transfer.Prog.models_push _ _ _ q20 _ s _ _ q45
            (@Rep.reidx _ q20 _ s _ (@Rep.reidx _ q20 _ s q18 q19 q26) q39)) :); have q151 := (@Transfer.Prog.models_push q39.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q57
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q101 (fun i => ⟨PUnit.unit, q2 (q5.run (q17.run (q26.run (q39.run i))))⟩) (fun (x89 : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (q2
            (q5.run (q17.run (q26.run (q39.run x89))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q5.run (q17.run (q26.run (q39.run x89))))).C)) (FiniteEnum.Seq (q18 (q26.run (q39.run x89)))) (Fintype.ofFinite (FiniteEnum.Seq (q18 (q26.run
            (q39.run x89))))) (tray (q6 (q17.run (q26.run (q39.run x89)))) (q18 (q26.run (q39.run x89))))) q43 q100 :); have q152 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings q101) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q57 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Frame) q4 Transfer.Prog.empty z.f) q101) (rack v s) (fun (x93 : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (⟨PUnit.unit, q2 (q5.run (q17.run (q26.run
            (q39.run x93))))⟩) (@Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q5.run (q17.run (q26.run (q39.run x93))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q5.run (q17.run (q26.run (q39.run x93))))).C)) (FiniteEnum.Seq (q18 (q26.run
            (q39.run x93)))) (Fintype.ofFinite (FiniteEnum.Seq (q18 (q26.run (q39.run x93))))) (tray (q6 (q17.run (q26.run (q39.run x93)))) (q18 (q26.run (q39.run x93)))))) (fun i => racked (q6 (q17.run (q26.run (q39.run i)))) (q18 (q26.run
            (q39.run i)))) q151 q150 :); have q153 := (@Transfer.Prog.models_push q39.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Alphabet.Key (letters ρ.1.1.2)) q14
            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings q101) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) q57 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q101) (rack v s)) q41 (fun (x94 : ShelfModel.Sample) => @Sigma.mk ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (⟨PUnit.unit, q2 (q5.run (q17.run (q26.run (q39.run x94))))⟩) (@Slab.pi (Catalog.Slot
            (Catalog.tokens (q2 (q5.run (q17.run (q26.run (q39.run x94))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q5.run (q17.run (q26.run (q39.run x94))))).C)) (FiniteEnum.Seq (q18 (q26.run (q39.run x94)))) (Fintype.ofFinite
            (FiniteEnum.Seq (q18 (q26.run (q39.run x94))))) (tray (q6 (q17.run (q26.run (q39.run x94)))) (q18 (q26.run (q39.run x94)))))) (racked (q6 (q17.run (q26.run (q39.run x94)))) (q18 (q26.run (q39.run x94))))) (fun i => DFunLike.coe
            (emb (q18 (q26.run (q39.run i)))) (q27 (q39.run i))) q152 q54 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.send._proof_1 z q101 (rack v s) v q41) _ q153 :); have q156 := (@Transfer.Prog.models_push q39.stage
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Slab.Hom ρ.2 ρ.1.1.2) (links q101
            (fuel v q41)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q57
            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) q57 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (fuel v q41)) (ieval q59 i)) q101) q155 (fun (x97 : ShelfModel.Sample) => @Sigma.mk
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (⟨⟨⟨PUnit.unit, q2 (q5.run (q17.run
            (q26.run (q39.run x97))))⟩, temper (q6 (q17.run (q26.run (q39.run x97)))) (DFunLike.coe (emb (q18 (q26.run (q39.run x97)))) (q27 (q39.run x97)))⟩, tray (q6 (q17.run (q26.run (q39.run x97)))) (q18 (q26.run (q39.run x97))) (q27
            (q39.run x97))⟩) (@Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q5.run (q17.run (q26.run (q39.run x97))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q5.run (q17.run (q26.run (q39.run x97))))).C)) (FiniteEnum.Seq (q18 (q26.run
            (q39.run x97)))) (Fintype.ofFinite (FiniteEnum.Seq (q18 (q26.run (q39.run x97))))) (tray (q6 (q17.run (q26.run (q39.run x97)))) (q18 (q26.run (q39.run x97)))))) (fun i => racked (q6 (q17.run (q26.run (q39.run i)))) (q18 (q26.run
            (q39.run i))) (DFunLike.coe (emb (q18 (q26.run (q39.run i)))) (q27 (q39.run i)))) q102 q154 :); have q157 := (Transfer.Prog.rep_read _ _ _ _ _ (@Link.proj._proof_1 z _ q98 q59 i) _ (@Transfer.Prog.models_push _ _ _ q29 _ i _ _
            (@Transfer.Prog.models_push _ _ _ q82 _ q59 _ _ (@Transfer.Prog.models_push _ _ _ q4 _ z.f _ _ q49 q42) q90) (Rep.reidx q28 q39)) :); have q158 := (@Transfer.Prog.models_push q39.stage
            ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Slab.Hom ρ.2 ρ.1.1.2) (fun ρ =>
            Slab.Hom ρ.1.2 ρ.1.1.2) (links q101 (ieval q59 i)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym
            (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Slab.Hom ρ.2 ρ.1.1.2) (links q101 (fuel v q41)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym
            (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q57 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.1.2.C))) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q57 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (fuel v q41))
            (ieval q59 i)) q101) q155) (Link.proj q59 i) (fun (x99 : ShelfModel.Sample) => @Sigma.mk ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab
            (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Slab.Hom ρ.2 ρ.1.1.2) (@Sigma.mk ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab
            (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (⟨⟨⟨PUnit.unit, q2 (q5.run (q17.run (q26.run (q39.run x99))))⟩, temper (q6 (q17.run (q26.run (q39.run x99)))) (DFunLike.coe (emb (q18 (q26.run (q39.run x99)))) (q27
            (q39.run x99)))⟩, tray (q6 (q17.run (q26.run (q39.run x99)))) (q18 (q26.run (q39.run x99))) (q27 (q39.run x99))⟩) (@Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q5.run (q17.run (q26.run (q39.run x99))))).C)) (Catalog.Sym
            (Catalog.tokens (q2 (q5.run (q17.run (q26.run (q39.run x99))))).C)) (FiniteEnum.Seq (q18 (q26.run (q39.run x99)))) (Fintype.ofFinite (FiniteEnum.Seq (q18 (q26.run (q39.run x99))))) (tray (q6 (q17.run (q26.run (q39.run x99))))
            (q18 (q26.run (q39.run x99)))))) (racked (q6 (q17.run (q26.run (q39.run x99)))) (q18 (q26.run (q39.run x99))) (DFunLike.coe (emb (q18 (q26.run (q39.run x99)))) (q27 (q39.run x99))))) (fun i => Pi.evalAddMonoidHom (fun i_1 =>
            (tray (q6 (q17.run (q26.run (q39.run i)))) (q18 (q26.run (q39.run i))) i_1).A) (q27 (q39.run i))) q156 q157 :); have q159 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.1.1.2 = ρ.1.1.1.2 ∧ ρ.1.2 ≍ ρ.2) _ _ q158 :);
            have q162 := (fun (q160 : ShelfModel.Sample) => q0 _ (q6 (q17.run (q26.run (q39.run q160)))) _ (q27 (q39.run q160)) (q40 q160) :); have q163 := (Transfer.finish (SameLink q155 (Link.proj q59 i)) _ q159 q162 :);
            (Transfer.doneBase q39.stage _ q163 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteIdx q14 s)) _ (Transfer.tr_fact (IsHFinite q29) _ q38) q164 :) :); (Transfer.discharge _ _ q29 _ _ q25 q166 :) :);
            (Transfer.discharge _ _ q20 _ _ q16 q167 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2
            (@Transfer.Prog.models_empty q1) q3)) q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q170 :)
          exact Transfer.doneClose _ _ q172); clear v s free_rack h this t m i hj p; intro capture v s i capture); exact ⟨rfl,heq_of_eq (racked_at ..)⟩
    · rw [show (rack v s).send v j = 0 from by (suffices q0 : ∀ (capture : Frame), ∀ (x13 : Finset (Alphabet.Key (letters capture))), ∀ (x14 : Alphabet.Key (letters capture)), (x14 ∉ x13) → ∀ (x16 : Finite
                                                  (FiniteEnum.Seq x13)), ∀ (x17 : Option capture.K.V), @Eq (@Slab.Hom (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.pi (Catalog.Slot
                                                  (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (FiniteEnum.Seq x13) (@Fintype.ofFinite (FiniteEnum.Seq x13) (Bed.pi._proof_1
                                                  ⟨⟨⟨⟨PUnit.unit, capture⟩, FiniteEnum.Seq x13⟩, x16⟩, tray x17 x13⟩)) (tray x17 x13)) (temper x17 x14)) (racked x17 x13 x14) 0 from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   let q4 := fixed Frame
                                                   let q7 := fixed Alphabet
                                                   let q10 := GermKit.U.standard (Type 1)
                                                   let q11 := keys (abc z)
                                                   let q17 := HFinset q11
                                                   let q38 := FiniteEnum.idx s
                                                   let q49 := room v s
                                                   have q50 := @Bed.pi._proof_2 z _ (@instHFiniteIdx q11 s) (shelf v s)
                                                   let q61 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q38
                                                   let q85 := Arr q38 (beds z)
                                                   have q92 := fun (q63 : ShelfModel.Stage) => have q90 := (fun (q64 : ShelfModel.Sample → Frame) (q65 : Rep q63 z.f q64) => have q88 := (fun (q66 : Reidx q63)
                                                     (q67 : (i : ShelfModel.Sample) → Option (q64 (q66.run i)).K.V) (q68 : Rep q66.stage v q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q7 _ (abc z) _ (fun i => letters
                                                     (q64 (q66.run i))) (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
                                                     (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx q63 q4 _ z.f q64 q65 q66))) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q69 :);
                                                     have q71 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ q11 _ (fun i => Alphabet.Key (letters (q64 (q66.run i)))) (@Transfer.Prog.models_empty q66.stage) q70 :);
                                                     have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q71 :); have q87 := (fun (q73 : Reidx q66.stage) (q74 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q64
                                                     (q66.run (q73.run i)))))) (q75 : Rep q73.stage s q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q64 (q66.run (q73.run i)))
                                                     (@Transfer.Prog.models_empty q73.stage) (Rep.reidx (Rep.reidx q65 q66) q73) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q67
                                                     (q73.run i)) q76 (@Rep.reidx _ _ _ v q67 q68 q73) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q17 _ s _ q74 q77 q75 :);
                                                     have q79 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ q11 _ (fun i => Alphabet.Key (letters (q64 (q66.run (q73.run i))))) (@Transfer.Prog.models_empty q73.stage)
                                                     (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ _ _ _ (@Transfer.Prog.models_empty q73.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q7
                                                     (abc._proof_1 z) _ q76))) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q17 _ s _ q74 q79 q75 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     FiniteEnum.Seq ρ.2) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q38 _ (fun i => FiniteEnum.Seq (q74 i))
                                                     (@Transfer.Prog.models_empty q73.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ (beds z) _ (fun i => Slab (Catalog.Sym (Catalog.tokens (q64 (q66.run
                                                     (q73.run i))).C))) q82 (@Transfer.Prog.rep_readType _ _ _ _ _ q76) :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q83 :);
                                                     have q86 := (@Transfer.Prog.fits q73.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => FiniteEnum.Seq ρ.2 → Material ρ.1.1.2)
                                                     (fun ρ => tray ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q17 (Transfer.Prog.push
                                                     ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) s) q85 (fun i => ⟨⟨⟨PUnit.unit, q64 (q66.run
                                                     (q73.run i))⟩, q67 (q73.run i)⟩, q74 i⟩) q78 q84 :); (Transfer.doneBase q73.stage _ q86 :) :); (Transfer.discharge _ _ q17 _ _ q72 q87 :) :); (Transfer.discharge _ _ (modes z) _ _
                                                     (@Transfer.Prog.rep_readType q63 _ _ _ _ (@Transfer.Prog.models_push q63 (PUnit.{1}) _ q4 _ z.f _ q64 (@Transfer.Prog.models_empty q63) q65)) q88 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 (Type 2) Frame) q90 :)
                                                   have q96 := @instHFiniteIdx q11 s
                                                   have q144 := fun (q99 : ShelfModel.Stage) => have q142 := (fun (q100 : ShelfModel.Sample → Frame) (q101 : Rep q99 z.f q100) => have q140 := (fun (q102 : Reidx q99)
                                                     (q103 : (i : ShelfModel.Sample) → Option (q100 (q102.run i)).K.V) (q104 : Rep q102.stage v q103) => have q105 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q7 _ (abc z) _ (fun i =>
                                                     letters (q100 (q102.run i))) (@Transfer.Prog.models_empty q102.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
                                                     (@Transfer.Prog.models_empty q102.stage) (@Rep.reidx q99 q4 _ z.f q100 q101 q102))) :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q105 :);
                                                     have q107 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ q11 _ (fun i => Alphabet.Key (letters (q100 (q102.run i)))) (@Transfer.Prog.models_empty q102.stage) q106 :);
                                                     have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q107 :); have q139 := (fun (q109 : Reidx q102.stage) (q110 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters
                                                     (q100 (q102.run (q109.run i)))))) (q111 : Rep q109.stage s q110) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q100 (q102.run (q109.run i)))
                                                     (@Transfer.Prog.models_empty q109.stage) (Rep.reidx (Rep.reidx q101 q102) q109) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q112 :);
                                                     have q114 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q7 _ (abc z) _ (fun i => letters (q100 (q102.run (q109.run i)))) (@Transfer.Prog.models_empty q109.stage) q113 :);
                                                     have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ q11 _ (fun i => Alphabet.Key (letters
                                                     (q100 (q102.run (q109.run i))))) (@Transfer.Prog.models_empty q109.stage) q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q17 _ s _ q110 q116 q111 :);
                                                     have q118 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q38 _ (fun i =>
                                                     FiniteEnum.Seq (q110 i)) (@Transfer.Prog.models_empty q109.stage) q118 :); have q120 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q119 :); have q137 := (fun
                                                     (q121 : Reidx q109.stage) (q122 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (q110 (q121.run i)))) => have q123 := (Rep.reidx (Rep.reidx (Rep.reidx q101 q102) q109) q121 :);
                                                     have q124 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q100 (q102.run (q109.run (q121.run i)))) (@Transfer.Prog.models_empty q121.stage) q123 :);
                                                     have q125 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q103 (q109.run (q121.run i))) q124 (@Rep.reidx _ _ _ v _
                                                     (@Rep.reidx _ _ _ v q103 q104 q109) q121) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q17 _ s _ (fun i => q110 (q121.run i)) q125
                                                     (Rep.reidx q111 q121) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ q11 _ (fun i => Alphabet.Key (letters (q100 (q102.run (q109.run (q121.run i))))))
                                                     (@Transfer.Prog.models_empty q121.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ _ _ _ (@Transfer.Prog.models_empty q121.stage)
                                                     (@Transfer.Prog.rep_read _ _ _ _ _ q7 (abc._proof_1 z) _ q124))) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q17 _ s _ (fun i => q110 (q121.run i)) q127
                                                     (Rep.reidx q111 q121) :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                     (GermKit.U.standard Type) _ q38 _ (fun i => FiniteEnum.Seq (q110 (q121.run i))) q124 q129 :); have q131 := (@Transfer.Prog.models_assumeProof q121.stage
                                                     ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ q61 q96 (fun i => ⟨⟨PUnit.unit, q100 (q102.run (q109.run (q121.run i)))⟩, FiniteEnum.Seq (q110 (q121.run i))⟩) q122 q130 :);
                                                     have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ q126 :); have q133 := (@Transfer.Prog.models_push q121.stage
                                                     ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q85 (Transfer.Prog.assumeProof
                                                     ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) (HFinite q38) q61 q96) (shelf v s) (fun i => ⟨⟨⟨PUnit.unit, q100 (q102.run (q109.run (q121.run i)))⟩, FiniteEnum.Seq (q110
                                                     (q121.run i))⟩, q122 i⟩) (fun i => tray (q103 (q109.run (q121.run i))) (q110 (q121.run i))) q131 q132 :); have q134 := (@Transfer.Prog.models_push q121.stage ((_ : PUnit.{1}) × Frame)
                                                     (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q49 (fun i => ⟨PUnit.unit, q100 (q102.run
                                                     (q109.run (q121.run i)))⟩) (fun (i : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (q100 (q102.run (q109.run (q121.run i)))).C)) (Catalog.Sym (Catalog.tokens (q100
                                                     (q102.run (q109.run (q121.run i)))).C)) (FiniteEnum.Seq (q110 (q121.run i))) (Fintype.ofFinite (FiniteEnum.Seq (q110 (q121.run i)))) (tray (q103 (q109.run (q121.run i))) (q110
                                                     (q121.run i)))) q124 (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q133) :); have q135 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q134 :);
                                                     have q136 := (@Transfer.Prog.fits q121.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => Assign (stockroom ρ.1.2 ρ.2))
                                                     (fun ρ => racked ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q17 (Transfer.Prog.push
                                                     ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) s) (firings q49) (fun i => ⟨⟨⟨PUnit.unit, q100
                                                     (q102.run (q109.run (q121.run i)))⟩, q103 (q109.run (q121.run i))⟩, q110 (q121.run i)⟩) q126 q135 :); (Transfer.doneBase q121.stage _ q136 :) :); (Transfer.dischargeProof _ _ _ (id
                                                     (@instHFiniteIdx q11 s)) _ (Transfer.tr_fact (IsHFinite q38) _ q120) q137 :) :); (Transfer.discharge _ _ q17 _ _ q108 q139 :) :); (Transfer.discharge _ _ (modes z) _ _
                                                     (@Transfer.Prog.rep_readType q99 _ _ _ _ (@Transfer.Prog.models_push q99 (PUnit.{1}) _ q4 _ z.f _ q100 (@Transfer.Prog.models_empty q99) q101)) q140 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q99 (Type 2) Frame) q142 :)
                                                   have q167 := fun (q1 : ShelfModel.Stage) => have q165 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q2
                                                     (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q7 _ (abc z) _
                                                     (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q8 :); have q12 := (Transfer.Prog.models_push _
                                                     (fun ρ => Type 1) q10 _ q11 _ (fun i => Alphabet.Key (letters (q2 i))) (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12 :);
                                                     have q164 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q2 (q14.run i))))) (q16 : Rep q14.stage s q15) =>
                                                     have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q7 _ (abc z) _ (fun i => letters (q2 (q14.run i))) (@Transfer.Prog.models_empty q14.stage)
                                                     (@Transfer.Prog.rep_read _ _ _ _ _ q7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q14.stage)
                                                     (@Rep.reidx q1 q4 _ z.f q2 q3 q14))) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q18 :); have q163 := (fun (q20 : Reidx q14.stage)
                                                     (q21 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2 (q14.run (q20.run i))))) (q22 : Rep q20.stage j q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
                                                     (fun i => q2 (q14.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q14) q20) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q23 :);
                                                     have q25 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q7 _ (abc z) _ (fun i => letters (q2 (q14.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) q24 :);
                                                     have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ q11 _ (fun i => Alphabet.Key (letters
                                                     (q2 (q14.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q17 _ s _ (fun i => q15 (q20.run i)) q27
                                                     (@Rep.reidx _ q17 _ s q15 q16 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q11 _ j _ q21 q28 q22 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                     ρ.2 ∈ ρ.1.2) _ _ q29 :); have q161 := (fun (q31 : Reidx q20.stage) (q32 : ∀ (i : ShelfModel.Sample), q21 (q31.run i) ∉ q15 (q20.run (q31.run i))) =>
                                                     have q33 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q7 _ (abc z) _ (fun i => letters (q2 (q14.run (q20.run (q31.run i))))) (@Transfer.Prog.models_empty q31.stage)
                                                     (@Transfer.Prog.rep_read _ _ _ _ _ q7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ z.f _
                                                     (Rep.reidx (Rep.reidx q3 q14) q20) q31))) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Type 1) q10 _ q11 _ (fun i => Alphabet.Key (letters (q2 (q14.run (q20.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) q34 :); have q36 := (Transfer.Prog.models_push _
                                                     (fun ρ => Finset ρ.2) q17 _ s _ (fun i => q15 (q20.run (q31.run i))) q35 (@Rep.reidx _ q17 _ s _ (@Rep.reidx _ q17 _ s q15 q16 q20) q31) :); have q37 := (Transfer.Prog.rep_readType _
                                                     (fun ρ => FiniteEnum.Seq ρ.2) _ _ q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q38 _ (fun i => FiniteEnum.Seq (q15 (q20.run (q31.run i))))
                                                     (@Transfer.Prog.models_empty q31.stage) q37 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q39 :); have q159 := (fun (q41 : Reidx q31.stage)
                                                     (q42 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (q15 (q20.run (q31.run (q41.run i)))))) => have q43 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q20) q31) q41 :);
                                                     have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q14.run (q20.run (q31.run (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q43 :);
                                                     have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Option ρ.2.K.V) _ _ q44 :); have q158 := (fun (q46 : Reidx q41.stage) (q47 : (i : ShelfModel.Sample) → Option (q2 (q14.run (q20.run
                                                     (q31.run (q41.run (q46.run i)))))).K.V) (q48 : Rep q46.stage v q47) => have q52 := (fun (q51 : ShelfModel.Sample) => q42 (q46.run q51) :); have q53 := (Transfer.Prog.models_push _
                                                     (fun ρ => Alphabet) q7 _ (abc z) _ (fun i => letters (q2 (q14.run (q20.run (q31.run (q41.run (q46.run i))))))) (@Transfer.Prog.models_empty q46.stage)
                                                     (@Transfer.Prog.rep_read _ _ _ _ _ q7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q46.stage)
                                                     (@Rep.reidx _ q4 _ z.f _ q43 q46))) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Type 1) q10 _ q11 _ (fun i => Alphabet.Key (letters (q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))))) (@Transfer.Prog.models_empty q46.stage) q54 :); have q56 := (Rep.reidx
                                                     (@Rep.reidx _ q17 _ s _ (@Rep.reidx _ q17 _ s _ (@Rep.reidx _ q17 _ s q15 q16 q20) q31) q41) q46 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q17 _ s _ (fun i => q15
                                                     (q20.run (q31.run (q41.run (q46.run i))))) q55 q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _
                                                     (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))) (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ q4 _ z.f _ q43 q46) :);
                                                     have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q38 _ (fun i => FiniteEnum.Seq (q15 (q20.run (q31.run (q41.run (q46.run i)))))) q59 q58 :);
                                                     have q62 := (@Transfer.Prog.models_assumeProof q46.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ q61 (@instHFiniteIdx q11 s) (fun i => ⟨⟨PUnit.unit, q2 (q14.run
                                                     (q20.run (q31.run (q41.run (q46.run i)))))⟩, FiniteEnum.Seq (q15 (q20.run (q31.run (q41.run (q46.run i)))))⟩) q52 q60 :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Option ρ.2.K.V) (modes z) _ v _ q47 q59 q48 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q17 _ s _ (fun i => q15 (q20.run (q31.run
                                                     (q41.run (q46.run i))))) q93 q56 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ q94 :); have q97 := (@Transfer.Prog.models_push q46.stage
                                                     ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q85 (Transfer.Prog.assumeProof
                                                     ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) (HFinite q38) q61 q96) (shelf v s) (fun i => ⟨⟨⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q41.run
                                                     (q46.run i)))))⟩, FiniteEnum.Seq (q15 (q20.run (q31.run (q41.run (q46.run i)))))⟩, q42 (q46.run i)⟩) (fun i => tray (q47 i) (q15 (q20.run (q31.run (q41.run (q46.run i)))))) q62 q95 :);
                                                     have q98 := (@Transfer.Prog.models_push q46.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                     Frame) q4 Transfer.Prog.empty z.f) q49 (fun i => ⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))⟩) (fun (i : ShelfModel.Sample) => @Slab.pi (Catalog.Slot
                                                     (Catalog.tokens (q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))).C)) (FiniteEnum.Seq (q15
                                                     (q20.run (q31.run (q41.run (q46.run i)))))) (Fintype.ofFinite (FiniteEnum.Seq (q15 (q20.run (q31.run (q41.run (q46.run i))))))) (tray (q47 i) (q15 (q20.run (q31.run (q41.run
                                                     (q46.run i))))))) q59 (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q97) :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q144) _ q94 :);
                                                     have q146 := (@Transfer.Prog.models_push q46.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings q49) (Transfer.Prog.push
                                                     ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q49) (rack v s) (fun
                                                     (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))⟩)
                                                     (@Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q14.run (q20.run (q31.run (q41.run
                                                     (q46.run i)))))).C)) (FiniteEnum.Seq (q15 (q20.run (q31.run (q41.run (q46.run i)))))) (Fintype.ofFinite (FiniteEnum.Seq (q15 (q20.run (q31.run (q41.run (q46.run i))))))) (tray (q47 i)
                                                     (q15 (q20.run (q31.run (q41.run (q46.run i)))))))) (fun i => racked (q47 i) (q15 (q20.run (q31.run (q41.run (q46.run i)))))) q98 q145 :); have q147 := (Transfer.Prog.models_push _
                                                     (fun ρ => Alphabet.Key (letters ρ.1.1.2)) q11 _ j _ (fun i => q21 (q31.run (q41.run (q46.run i)))) q146 (@Rep.reidx _ q11 _ j _ (@Rep.reidx _ q11 _ j _
                                                     (@Rep.reidx _ q11 _ j q21 q22 q31) q41) q46) :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.send._proof_1 z q49 (rack v s) v j) _ q147 :);
                                                     have q149 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Key (letters ρ.1.2)) q11 _ j _ (fun i => q21 (q31.run (q41.run (q46.run i)))) q93 (@Rep.reidx _ q11 _ j _
                                                     (@Rep.reidx _ q11 _ j _ (@Rep.reidx _ q11 _ j q21 q22 q31) q41) q46) :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v j) _ q149 :);
                                                     have q151 := (@Transfer.Prog.models_push q46.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
                                                     (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                     Frame) q4 Transfer.Prog.empty z.f) q49) (fuel v j) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C)))
                                                     (⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))⟩) (@Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))).C)) (Catalog.Sym
                                                     (Catalog.tokens (q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))).C)) (FiniteEnum.Seq (q15 (q20.run (q31.run (q41.run (q46.run i)))))) (Fintype.ofFinite (FiniteEnum.Seq (q15
                                                     (q20.run (q31.run (q41.run (q46.run i))))))) (tray (q47 i) (q15 (q20.run (q31.run (q41.run (q46.run i)))))))) (fun i => temper (q47 i) (q21 (q31.run (q41.run (q46.run i))))) q98 q150 :);
                                                     have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (@Link.instZero._proof_1 z q49 (fuel v j)) _ q151 :); have q153 := (Transfer.tr_eq _ (fun (i : ShelfModel.Sample) => @Slab.Hom (Catalog.Slot
                                                     (Catalog.tokens (q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))).C)) (@Slab.pi
                                                     (Catalog.Slot (Catalog.tokens (q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q14.run (q20.run (q31.run (q41.run (q46.run i)))))).C))
                                                     (FiniteEnum.Seq (q15 (q20.run (q31.run (q41.run (q46.run i)))))) (Fintype.ofFinite (FiniteEnum.Seq (q15 (q20.run (q31.run (q41.run (q46.run i))))))) (tray (q47 i) (q15 (q20.run (q31.run
                                                     (q41.run (q46.run i))))))) (temper (q47 i) (q21 (q31.run (q41.run (q46.run i)))))) (Firing.send (rack v s) v j) _ _ _ q148 q152 :); have q156 := (fun (q154 : ShelfModel.Sample) =>
                                                     q0 _ _ _ (q32 (q41.run (q46.run q154))) (q42 (q46.run q154)) (q47 q154) :); (Transfer.doneBase q46.stage _ (Transfer.finish _ _ q153 q156) :) :); (Transfer.discharge _ _
                                                     (modes z) _ _ q45 q158 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteIdx q11 s)) _ (Transfer.tr_fact (IsHFinite q38) _ q40) q159 :) :); (Transfer.dischargeProof _ _ _ p _
                                                     (Transfer.tr_not _ _ q30) q161 :) :); (Transfer.discharge _ _ q11 _ _ q19 q163 :) :); (Transfer.discharge _ _ q17 _ _ q13 q164 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q165 :)
                                                   exact Transfer.doneClose _ _ q167); clear v s free_rack h this t m j hj p; intro capture s j p capture v); exact racked_off _ _ p]
      exact Link.sink_zero m.ready (mirror_fuel ω v hj).ready
  · intro y q hq
    let f : Link y (room v s) := Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters (delta% ρ.2)))) × Option (delta% (delta% ρ.1).2).K.V) × Slab (Catalog.Sym (Catalog.tokens
      (delta% (delta% (delta% ρ.1).1).2).C))) × Assign (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2).A →+ (i : FiniteEnum.Seq (delta% (delta% (delta% (delta% ρ.1).1).1).2)) → (tray (delta% (delta% (delta% ρ.1).1).2)
      (delta% (delta% (delta% (delta% ρ.1).1).1).2) i).A) (fun ρ => AddMonoidHom.pi fun i => (delta% ρ.2) (DFunLike.coe (emb (delta% (delta% (delta% (delta% ρ.1).1).1).2)) i)) (Transfer.Prog.push
      ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters (delta% ρ.2)))) × Option (delta% (delta% ρ.1).2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) (fun ρ => Assign (delta% ρ.2))
      (firings y) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters (delta% ρ.2)))) × Option (delta% (delta% ρ.1).2).K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens
      (delta% (delta% (delta% ρ.1).1).2).C))) (beds z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters (delta% ρ.2)))) (fun ρ => Option (delta% (delta% ρ.1).2).K.V) (modes z) (Transfer.Prog.push
      ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters (delta% ρ.2)))) (HFinset (keys (abc z))) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) s) v) y) q) (links y (room v s))
      (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      let qq17 := keys (abc z)
                                      let qq23 := HFinset qq17
                                      let qq29 := FiniteEnum.idx s
                                      have qq47 := @Bed.pi._proof_2 z _ (@instHFiniteIdx qq17 s) (shelf v s)
                                      have qq83 := fun (qq55 : ShelfModel.Stage) => have qq81 := (fun (qq56 : ShelfModel.Sample → Frame) (qq57 : Rep qq55 z.f qq56) => have qq79 := (fun (qq58 : Reidx qq55)
                                        (qq59 : (i : ShelfModel.Sample) → Option (qq56 (qq58.run i)).K.V) (qq60 : Rep qq58.stage v qq59) => have qq61 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i =>
                                        letters (qq56 (qq58.run i))) (@Transfer.Prog.models_empty qq58.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                        (@Transfer.Prog.models_empty qq58.stage) (@Rep.reidx qq55 _ _ z.f qq56 qq57 qq58))) :); have qq62 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq61 :);
                                        have qq63 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq17 _ (fun i => Alphabet.Key (letters (qq56 (qq58.run i))))
                                        (@Transfer.Prog.models_empty qq58.stage) qq62 :); have qq64 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq63 :); have qq78 := (fun (qq65 : Reidx qq58.stage)
                                        (qq66 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (qq56 (qq58.run (qq65.run i)))))) (qq67 : Rep qq65.stage s qq66) => have qq68 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                        (fixed Frame) _ z.f _ (fun i => qq56 (qq58.run (qq65.run i))) (@Transfer.Prog.models_empty qq65.stage) (Rep.reidx (Rep.reidx qq57 qq58) qq65) :); have qq69 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Option ρ.2.K.V) (modes z) _ v _ (fun i => qq59 (qq65.run i)) qq68 (@Rep.reidx _ _ _ v qq59 qq60 qq65) :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key
                                        (letters ρ.1.2))) qq23 _ s _ qq66 qq69 qq67 :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq17 _ (fun i => Alphabet.Key (letters (qq56 (qq58.run
                                        (qq65.run i))))) (@Transfer.Prog.models_empty qq65.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq65.stage)
                                        (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ qq68))) :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq23 _ s _ qq66 qq71 qq67 :);
                                        have qq73 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq72 :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq29 _ (fun i =>
                                        FiniteEnum.Seq (qq66 i)) (@Transfer.Prog.models_empty qq65.stage) qq73 :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (beds z) _ (fun i => Slab
                                        (Catalog.Sym (Catalog.tokens (qq56 (qq58.run (qq65.run i))).C))) qq74 (@Transfer.Prog.rep_readType _ _ _ _ _ qq68) :); have qq76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq75 :);
                                        have qq77 := (@Transfer.Prog.fits qq65.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => FiniteEnum.Seq ρ.2 → Material ρ.1.1.2) (fun ρ =>
                                        tray ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) qq23 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                                        Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) s) (Arr qq29 (beds z)) (fun i => ⟨⟨⟨PUnit.unit, qq56 (qq58.run (qq65.run i))⟩, qq59
                                        (qq65.run i)⟩, qq66 i⟩) qq70 qq76 :); (Transfer.doneBase qq65.stage _ qq77 :) :); (Transfer.discharge _ _ qq23 _ _ qq64 qq78 :) :); (Transfer.discharge _ _ (modes z) _ _
                                        (@Transfer.Prog.rep_readType qq55 _ _ _ _ (@Transfer.Prog.models_push qq55 (PUnit.{1}) _ _ _ z.f _ qq56 (@Transfer.Prog.models_empty qq55) qq57)) qq79 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq55 (Type 2) Frame) qq81 :)
                                      have qq87 := @instHFiniteIdx qq17 s
                                      have qq102 := fun (qq1 : ShelfModel.Stage) => have qq100 := (fun (qq2 : ShelfModel.Sample → Frame) (qq3 : Rep qq1 z.f qq2) => have qq98 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Slab
                                        (Catalog.Sym (Catalog.tokens (qq2 (qq4.run i)).C))) (qq6 : Rep qq4.stage y qq5) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run i))
                                        (@Transfer.Prog.models_empty qq4.stage) (Rep.reidx qq3 qq4) :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ y _ qq5 qq7 qq6 :);
                                        have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq8 :); have qq97 := (fun (qq10 : Reidx qq4.stage) (qq11 : (i : ShelfModel.Sample) → Assign (qq5 (qq10.run i)))
                                        (qq12 : Rep qq10.stage q qq11) => have qq13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq10.run i))) (@Transfer.Prog.models_empty qq10.stage)
                                        (Rep.reidx (Rep.reidx qq3 qq4) qq10) :); have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
                                        (abc z) _ (fun i => letters (qq2 (qq4.run (qq10.run i)))) (@Transfer.Prog.models_empty qq10.stage) qq14 :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq15 :);
                                        have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq17 _ (fun i => Alphabet.Key (letters (qq2 (qq4.run (qq10.run i)))))
                                        (@Transfer.Prog.models_empty qq10.stage) qq16 :); have qq19 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq18 :); have qq96 := (fun (qq20 : Reidx qq10.stage)
                                        (qq21 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (qq2 (qq4.run (qq10.run (qq20.run i))))))) (qq22 : Rep qq20.stage s qq21) => have qq24 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (qq2 (qq4.run (qq10.run (qq20.run i))))) (@Transfer.Prog.models_empty qq20.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _
                                        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty qq20.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx qq3 qq4) qq10) qq20))) :);
                                        have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq24 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq17 _ (fun i =>
                                        Alphabet.Key (letters (qq2 (qq4.run (qq10.run (qq20.run i)))))) (@Transfer.Prog.models_empty qq20.stage) qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Finset ρ.2) qq23 _ s _ qq21 qq26 qq22 :); have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq27 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                        (GermKit.U.standard Type) _ qq29 _ (fun i => FiniteEnum.Seq (qq21 i)) (@Transfer.Prog.models_empty qq20.stage) qq28 :); have qq31 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ qq30 :);
                                        have qq34 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq4) qq10) qq20 :); have qq94 := (fun (qq32 : Reidx qq20.stage) (qq33 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (qq21 (qq32.run i)))) =>
                                        have qq35 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq10.run (qq20.run (qq32.run i))))) (@Transfer.Prog.models_empty qq32.stage)
                                        (Rep.reidx qq34 qq32) :); have qq36 := (Transfer.Prog.rep_readType _ (fun ρ => Option ρ.2.K.V) _ _ qq35 :); have qq93 := (fun (qq37 : Reidx qq32.stage) (qq38 : (i : ShelfModel.Sample) → Option (qq2
                                        (qq4.run (qq10.run (qq20.run (qq32.run (qq37.run i)))))).K.V) (qq39 : Rep qq37.stage v qq38) => have qq40 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run
                                        (qq10.run (qq20.run (qq32.run (qq37.run i)))))) (@Transfer.Prog.models_empty qq37.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx qq34 qq32) qq37) :); have qq41 := (Rep.reidx
                                        (@Rep.reidx _ qq23 _ s qq21 qq22 qq32) qq37 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) qq23 _ s _ (fun i => qq21 (qq32.run
                                        (qq37.run i))) qq40 qq41 :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ qq38 qq42 qq39 :); have qq44 := (Rep.reidx (@Rep.reidx _ _ _ y _
                                        (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y qq5 qq6 qq10) qq20) qq32) qq37 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (beds z) _ y _ (fun i =>
                                        qq5 (qq10.run (qq20.run (qq32.run (qq37.run i))))) qq43 qq44 :); have qq46 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings y) _ q _ (fun i => qq11 (qq20.run (qq32.run
                                        (qq37.run i)))) qq45 (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq11 qq12 qq20) qq32) qq37) :); have qq49 := (fun (qq48 : ShelfModel.Sample) => qq33 (qq37.run qq48) :);
                                        have qq50 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq17 _ (fun i => Alphabet.Key (letters (qq2 (qq4.run (qq10.run (qq20.run (qq32.run (qq37.run i))))))))
                                        (@Transfer.Prog.models_empty qq37.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq37.stage)
                                        (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ qq40))) :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq23 _ s _ (fun i => qq21 (qq32.run (qq37.run i))) qq50 qq41 :);
                                        have qq52 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq51 :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq29 _ (fun i =>
                                        FiniteEnum.Seq (qq21 (qq32.run (qq37.run i)))) qq40 qq52 :); have qq54 := (@Transfer.Prog.models_assumeProof qq37.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _
                                        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) qq29)
                                        (@instHFiniteIdx qq17 s) (fun i => ⟨⟨PUnit.unit, qq2 (qq4.run (qq10.run (qq20.run (qq32.run (qq37.run i)))))⟩, FiniteEnum.Seq (qq21 (qq32.run (qq37.run i)))⟩) qq49 qq53 :);
                                        have qq84 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ qq38 qq40 qq39 :); have qq85 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key
                                        (letters ρ.1.2))) qq23 _ s _ (fun i => qq21 (qq32.run (qq37.run i))) qq84 qq41 :); have qq86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq83) _ qq85 :);
                                        have qq88 := (@Transfer.Prog.models_push qq37.stage ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (Arr qq29 (beds z))
                                        (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) (HFinite qq29) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type)
                                        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) qq29) qq87) (shelf v s) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq4.run (qq10.run (qq20.run (qq32.run
                                        (qq37.run i)))))⟩, FiniteEnum.Seq (qq21 (qq32.run (qq37.run i)))⟩, qq33 (qq37.run i)⟩) (fun i => tray (qq38 i) (qq21 (qq32.run (qq37.run i)))) qq54 qq86 :); have qq89 := (Transfer.Prog.models_push _
                                        (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ y _ (fun i => qq5 (qq10.run (qq20.run (qq32.run (qq37.run i))))) qq40 qq44 :); have qq90 := (@Transfer.Prog.models_push qq37.stage
                                        ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab
                                        (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) y) (room v s) (fun i => ⟨⟨PUnit.unit, qq2 (qq4.run (qq10.run
                                        (qq20.run (qq32.run (qq37.run i)))))⟩, qq5 (qq10.run (qq20.run (qq32.run (qq37.run i))))⟩) (fun (i : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (qq2 (qq4.run (qq10.run (qq20.run
                                        (qq32.run (qq37.run i)))))).C)) (Catalog.Sym (Catalog.tokens (qq2 (qq4.run (qq10.run (qq20.run (qq32.run (qq37.run i)))))).C)) (FiniteEnum.Seq (qq21 (qq32.run (qq37.run i)))) (Fintype.ofFinite
                                        (FiniteEnum.Seq (qq21 (qq32.run (qq37.run i))))) (tray (qq38 i) (qq21 (qq32.run (qq37.run i))))) qq89 (Transfer.Prog.rep_read _ _ _ _ _ qq47 _ qq88) :); have qq91 := (Transfer.Prog.rep_readType _
                                        (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ qq90 :); have qq92 := (@Transfer.Prog.fits qq37.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Option ρ.1.2.K.V) × Slab
                                        (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Assign ρ.2) (fun ρ => ρ.1.2.A →+ (i : FiniteEnum.Seq ρ.1.1.1.2) → (tray ρ.1.1.2 ρ.1.1.1.2 i).A) (fun ρ => AddMonoidHom.pi fun i => ρ.2 (DFunLike.coe
                                        (emb ρ.1.1.1.2) i)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Option ρ.1.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ =>
                                        Assign ρ.2) (firings y) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Option ρ.1.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C)))
                                        (beds z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset
                                        (Alphabet.Key (letters ρ.2))) qq23 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) s) v) y) q) (links y (room v s)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, qq2 (qq4.run
                                        (qq10.run (qq20.run (qq32.run (qq37.run i)))))⟩, qq21 (qq32.run (qq37.run i))⟩, qq38 i⟩, qq5 (qq10.run (qq20.run (qq32.run (qq37.run i))))⟩, qq11 (qq20.run (qq32.run (qq37.run i)))⟩) qq46 qq91 :);
                                        (Transfer.doneBase qq37.stage _ qq92 :) :); (Transfer.discharge _ _ (modes z) _ _ qq36 qq93 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteIdx qq17 s)) _ (Transfer.tr_fact
                                        (IsHFinite qq29) _ qq31) qq94 :) :); (Transfer.discharge _ _ qq23 _ _ qq19 qq96 :) :); (Transfer.discharge _ _ (firings y) _ _ qq9 qq97 :) :); (Transfer.discharge _ _ (beds z) _ _
                                        (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ z.f _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq98 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Frame) qq100 :)
                                      exact Transfer.doneClose _ _ qq102))
    refine ⟨f,Link.sink_pi hq.1 (fun i => ?_),?_⟩
    · refine (same_sink ?_).mpr (hq.2 _ (h.2 _ (mem s i)))
      (suffices qqq0 : ∀ (capture : Frame), ∀ (x15 : Finset (Alphabet.Key (letters capture))), ∀ (x16 : Option capture.K.V), ∀ (x17 : FiniteEnum.Seq x15), ∀ {x18 : Slab (Catalog.Sym (Catalog.tokens capture.C))}, ∀ (x19 : Finite
         (FiniteEnum.Seq x15)), ∀ (x20 : Assign x18), @And (@Eq (Slab (Catalog.Sym (Catalog.tokens capture.C))) (tray x16 x15 x17) (temper x16 ((fun i => DFunLike.coe (emb x15) i) x17))) (@HEq (Slab.Hom x18 (tray x16 x15 x17))
         (@AddMonoidHom.comp x18.A (@Slab.A (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.pi (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (FiniteEnum.Seq x15)
         (@Fintype.ofFinite (FiniteEnum.Seq x15) (Bed.pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, FiniteEnum.Seq x15⟩, x19⟩, tray x16 x15⟩)) (tray x16 x15))) ((tray x16 x15 x17).A) _ _ _ (Pi.evalAddMonoidHom (fun i => (tray x16 x15 i).A) x17)
         (AddMonoidHom.pi fun i => x20 (DFunLike.coe (emb x15) i))) (Slab.Hom x18 (temper x16 ((fun i => DFunLike.coe (emb x15) i) x17))) (x20 ((fun i => DFunLike.coe (emb x15) i) x17))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let qq4 := fixed Frame
          let qq7 := fixed Alphabet
          let qq10 := GermKit.U.standard (Type 1)
          let qq11 := keys (abc z)
          let qq17 := HFinset qq11
          let qq31 := FiniteEnum.idx s
          let qq35 := beds z
          let qq54 := shelf v s
          let qq83 := Arr qq31 qq35
          have qq90 := fun (qq61 : ShelfModel.Stage) => have qq88 := (fun (qq62 : ShelfModel.Sample → Frame) (qq63 : Rep qq61 z.f qq62) => have qq86 := (fun (qq64 : Reidx qq61) (qq65 : (i : ShelfModel.Sample) → Option (qq62
            (qq64.run i)).K.V) (qq66 : Rep qq64.stage v qq65) => have qq67 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq62 (qq64.run i))) (@Transfer.Prog.models_empty qq64.stage)
            (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq64.stage) (@Rep.reidx qq61 qq4 _ z.f qq62 qq63 qq64))) :);
            have qq68 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq67 :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters (qq62 (qq64.run i))))
            (@Transfer.Prog.models_empty qq64.stage) qq68 :); have qq70 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq69 :); have qq85 := (fun (qq71 : Reidx qq64.stage) (qq72 : (i : ShelfModel.Sample) → Finset (Alphabet.Key
            (letters (qq62 (qq64.run (qq71.run i)))))) (qq73 : Rep qq71.stage s qq72) => have qq74 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq62 (qq64.run (qq71.run i))) (@Transfer.Prog.models_empty qq71.stage)
            (Rep.reidx (Rep.reidx qq63 qq64) qq71) :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => qq65 (qq71.run i)) qq74 (@Rep.reidx _ _ _ v qq65 qq66 qq71) :);
            have qq76 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) qq17 _ s _ qq72 qq75 qq73 :); have qq77 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters
            (qq62 (qq64.run (qq71.run i))))) (@Transfer.Prog.models_empty qq71.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq7 _ _ _ _ (@Transfer.Prog.models_empty qq71.stage)
            (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ qq74))) :); have qq78 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq17 _ s _ qq72 qq77 qq73 :); have qq79 := (Transfer.Prog.rep_readType _ (fun ρ =>
            FiniteEnum.Seq ρ.2) _ _ qq78 :); have qq80 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq31 _ (fun i => FiniteEnum.Seq (qq72 i)) (@Transfer.Prog.models_empty qq71.stage) qq79 :);
            have qq81 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq35 _ (fun i => Slab (Catalog.Sym (Catalog.tokens (qq62 (qq64.run (qq71.run i))).C))) qq80 (@Transfer.Prog.rep_readType _ _ _ _ _ qq74) :);
            have qq82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq81 :); have qq84 := (@Transfer.Prog.fits qq71.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ =>
            FiniteEnum.Seq ρ.2 → Material ρ.1.1.2) (fun ρ => tray ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) qq17 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) v) s) qq83 (fun i => ⟨⟨⟨PUnit.unit, qq62 (qq64.run (qq71.run i))⟩, qq65
            (qq71.run i)⟩, qq72 i⟩) qq76 qq82 :); (Transfer.doneBase qq71.stage _ qq84 :) :); (Transfer.discharge _ _ qq17 _ _ qq70 qq85 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType qq61 _ _ _ _
            (@Transfer.Prog.models_push qq61 (PUnit.{1}) _ qq4 _ z.f _ qq62 (@Transfer.Prog.models_empty qq61) qq63)) qq86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq61 (Type 2) Frame) qq88 :)
          let qq98 := ieval qq54 i
          let qq100 := ieval (atIdx s) i
          have qq110 := @instHFiniteIdx qq11 s
          let qq111 := Bed.pi qq54
          let qq112 := Link.proj qq54 i
          let qq115 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) qq31
          have qq196 := fun (qq128 : ShelfModel.Stage) => have qq194 := (fun (qq129 : ShelfModel.Sample → Frame) (qq130 : Rep qq128 z.f qq129) => have qq192 := (fun (qq131 : Reidx qq128) (qq132 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
            (Catalog.tokens (qq129 (qq131.run i)).C))) (qq133 : Rep qq131.stage y qq132) => have qq134 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq129 (qq131.run i)) (@Transfer.Prog.models_empty qq131.stage)
            (Rep.reidx qq130 qq131) :); have qq135 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq35 _ y _ qq132 qq134 qq133 :); have qq136 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Assign ρ.2) _ _ qq135 :); have qq190 := (fun (qq137 : Reidx qq131.stage) (qq138 : (i : ShelfModel.Sample) → Assign (qq132 (qq137.run i))) (qq139 : Rep qq137.stage q qq138) => have qq140 := (Transfer.Prog.models_push _ (fun ρ =>
            Alphabet) qq7 _ (abc z) _ (fun i => letters (qq129 (qq131.run (qq137.run i)))) (@Transfer.Prog.models_empty qq137.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq137.stage) (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq130 qq131) qq137))) :); have qq141 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq140 :);
            have qq142 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters (qq129 (qq131.run (qq137.run i))))) (@Transfer.Prog.models_empty qq137.stage) qq141 :);
            have qq143 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq142 :); have qq189 := (fun (qq144 : Reidx qq137.stage) (qq145 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (qq129 (qq131.run (qq137.run
            (qq144.run i))))))) (qq146 : Rep qq144.stage s qq145) => have qq147 := (Rep.reidx (Rep.reidx (Rep.reidx qq130 qq131) qq137) qq144 :); have qq148 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq129
            (qq131.run (qq137.run (qq144.run i)))) (@Transfer.Prog.models_empty qq144.stage) qq147 :); have qq149 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq148 :); have qq150 := (Transfer.Prog.models_push _ (fun ρ =>
            Alphabet) qq7 _ (abc z) _ (fun i => letters (qq129 (qq131.run (qq137.run (qq144.run i))))) (@Transfer.Prog.models_empty qq144.stage) qq149 :); have qq151 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq150 :);
            have qq152 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters (qq129 (qq131.run (qq137.run (qq144.run i)))))) (@Transfer.Prog.models_empty qq144.stage) qq151 :);
            have qq153 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq17 _ s _ qq145 qq152 qq146 :); have qq154 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq153 :); have qq155 := (Transfer.Prog.models_push _
            (fun ρ => Type) (GermKit.U.standard Type) _ qq31 _ (fun i => FiniteEnum.Seq (qq145 i)) (@Transfer.Prog.models_empty qq144.stage) qq154 :); have qq156 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ qq155 :);
            have qq187 := (fun (qq157 : Reidx qq144.stage) (qq158 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (qq145 (qq157.run i)))) => have qq185 := (fun (qq159 : Reidx qq157.stage) (qq160 : (i : ShelfModel.Sample) → Option (qq129
            (qq131.run (qq137.run (qq144.run (qq157.run (qq159.run i)))))).K.V) (qq161 : Rep qq159.stage v qq160) => have qq162 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq129 (qq131.run (qq137.run (qq144.run
            (qq157.run (qq159.run i)))))) (@Transfer.Prog.models_empty qq159.stage) (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ qq147 qq157) qq159) :); have qq163 := (Rep.reidx (@Rep.reidx _ qq17 _ s qq145 qq146 qq157) qq159 :);
            have qq164 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) qq17 _ s _ (fun i => qq145 (qq157.run (qq159.run i))) qq162 qq163 :); have qq165 := (Transfer.Prog.models_push _ (fun ρ =>
            Option ρ.1.2.K.V) (modes z) _ v _ qq160 qq164 qq161 :); have qq166 := (Rep.reidx (@Rep.reidx _ qq35 _ y _ (@Rep.reidx _ qq35 _ y _ (@Rep.reidx _ qq35 _ y qq132 qq133 qq137) qq144) qq157) qq159 :);
            have qq167 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq35 _ y _ (fun i => qq132 (qq137.run (qq144.run (qq157.run (qq159.run i))))) qq165 qq166 :);
            have qq168 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings y) _ q _ (fun i => qq138 (qq144.run (qq157.run (qq159.run i)))) qq167 (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _
            (@Rep.reidx _ _ _ q qq138 qq139 qq144) qq157) qq159) :); have qq170 := (fun (qq169 : ShelfModel.Sample) => qq158 (qq159.run qq169) :); have qq171 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i =>
            Alphabet.Key (letters (qq129 (qq131.run (qq137.run (qq144.run (qq157.run (qq159.run i)))))))) (@Transfer.Prog.models_empty qq159.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ qq7 _ _ _ _ (@Transfer.Prog.models_empty qq159.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ qq162))) :); have qq172 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq17 _ s _ (fun i =>
            qq145 (qq157.run (qq159.run i))) qq171 qq163 :); have qq173 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq172 :); have qq174 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ qq31 _ (fun i => FiniteEnum.Seq (qq145 (qq157.run (qq159.run i)))) qq162 qq173 :); have qq175 := (@Transfer.Prog.models_assumeProof qq159.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ =>
            Finite ρ.2) _ qq115 qq110 (fun i => ⟨⟨PUnit.unit, qq129 (qq131.run (qq137.run (qq144.run (qq157.run (qq159.run i)))))⟩, FiniteEnum.Seq (qq145 (qq157.run (qq159.run i)))⟩) qq170 qq174 :);
            have qq176 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ qq160 qq162 qq161 :); have qq177 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) qq17 _ s _ (fun i => qq145
            (qq157.run (qq159.run i))) qq176 qq163 :); have qq178 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq90) _ qq177 :); have qq179 := (@Transfer.Prog.models_push qq159.stage
            ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq83 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2)
            (HFinite qq31) qq115 qq110) qq54 (fun i => ⟨⟨⟨PUnit.unit, qq129 (qq131.run (qq137.run (qq144.run (qq157.run (qq159.run i)))))⟩, FiniteEnum.Seq (qq145 (qq157.run (qq159.run i)))⟩, qq158 (qq159.run i)⟩) (fun i => tray (qq160 i)
            (qq145 (qq157.run (qq159.run i)))) qq175 qq178 :); have qq180 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.pi._proof_2 z _ qq110 qq54) _ qq179 :); have qq181 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) qq35 _ y _ (fun i => qq132 (qq137.run (qq144.run (qq157.run (qq159.run i))))) qq162 qq166 :); have qq182 := (@Transfer.Prog.models_push qq159.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq35 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq35 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Frame) qq4 Transfer.Prog.empty z.f) y) (room v s) (fun i => ⟨⟨PUnit.unit, qq129 (qq131.run (qq137.run (qq144.run (qq157.run (qq159.run i)))))⟩, qq132 (qq137.run (qq144.run (qq157.run (qq159.run i))))⟩) (fun
            (x83 : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (qq129 (qq131.run (qq137.run (qq144.run (qq157.run (qq159.run x83)))))).C)) (Catalog.Sym (Catalog.tokens (qq129 (qq131.run (qq137.run (qq144.run (qq157.run
            (qq159.run x83)))))).C)) (FiniteEnum.Seq (qq145 (qq157.run (qq159.run x83)))) (Fintype.ofFinite (FiniteEnum.Seq (qq145 (qq157.run (qq159.run x83))))) (tray (qq160 x83) (qq145 (qq157.run (qq159.run x83))))) qq181 qq180 :);
            have qq183 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ qq182 :); have qq184 := (@Transfer.Prog.fits qq159.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key
            (letters ρ.2))) × Option ρ.1.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Assign ρ.2) (fun ρ => ρ.1.2.A →+ (i : FiniteEnum.Seq ρ.1.1.1.2) → (tray ρ.1.1.2 ρ.1.1.1.2 i).A) (fun ρ => AddMonoidHom.pi fun i => ρ.2
            (DFunLike.coe (emb ρ.1.1.1.2) i)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Option ρ.1.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Assign ρ.2)
            (firings y) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Option ρ.1.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq35 (Transfer.Prog.push
            ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) qq17
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) s) v) y) q) (links y (room v s)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, qq129 (qq131.run (qq137.run (qq144.run (qq157.run (qq159.run i)))))⟩, qq145 (qq157.run
            (qq159.run i))⟩, qq160 i⟩, qq132 (qq137.run (qq144.run (qq157.run (qq159.run i))))⟩, qq138 (qq144.run (qq157.run (qq159.run i)))⟩) qq168 qq183 :); (Transfer.doneBase qq159.stage _ qq184 :) :); (Transfer.discharge _ _
            (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ qq4 _ z.f _ qq147 qq157))) qq185 :) :); (Transfer.dischargeProof _ _ _
            (id (@instHFiniteIdx qq11 s)) _ (Transfer.tr_fact (IsHFinite qq31) _ qq156) qq187 :) :); (Transfer.discharge _ _ qq17 _ _ qq143 qq189 :) :); (Transfer.discharge _ _ (firings y) _ _ qq136 qq190 :) :);
            (Transfer.discharge _ _ qq35 _ _ (@Transfer.Prog.rep_readType qq128 _ _ _ _ (@Transfer.Prog.models_push qq128 (PUnit.{1}) _ qq4 _ z.f _ qq129 (@Transfer.Prog.models_empty qq128) qq130)) qq192 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq128 (Type 2) Frame) qq194 :)
          have qq225 := fun (qq1 : ShelfModel.Stage) => have qq223 := (fun (qq2 : ShelfModel.Sample → Frame) (qq3 : Rep qq1 z.f qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ qq2
            (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq5 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq2 i))
            (@Transfer.Prog.models_empty qq1) qq6 :); have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq8 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key
            (letters (qq2 i))) (@Transfer.Prog.models_empty qq1) qq9 :); have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq12 :); have qq222 := (fun (qq14 : Reidx qq1) (qq15 : (i : ShelfModel.Sample) → Finset
            (Alphabet.Key (letters (qq2 (qq14.run i))))) (qq16 : Rep qq14.stage s qq15) => have qq220 := (fun (qq18 : Reidx qq14.stage) (qq19 : (i : ShelfModel.Sample) → Option (qq2 (qq14.run (qq18.run i))).K.V)
            (qq20 : Rep qq18.stage v qq19) => have qq21 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq14.run (qq18.run i))) (@Transfer.Prog.models_empty qq18.stage) (Rep.reidx (Rep.reidx qq3 qq14) qq18) :);
            have qq22 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq21 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq2 (qq14.run (qq18.run i))))
            (@Transfer.Prog.models_empty qq18.stage) qq22 :); have qq24 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq23 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i =>
            Alphabet.Key (letters (qq2 (qq14.run (qq18.run i))))) (@Transfer.Prog.models_empty qq18.stage) qq24 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq17 _ s _ (fun i => qq15 (qq18.run i)) qq25
            (@Rep.reidx _ qq17 _ s qq15 qq16 qq18) :); have qq27 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq26 :); have qq219 := (fun (qq28 : Reidx qq18.stage) (qq29 : (i : ShelfModel.Sample) → FiniteEnum.Seq (qq15
            (qq18.run (qq28.run i)))) (qq30 : Rep qq28.stage i qq29) => have qq217 := (fun (qq32 : Reidx qq28.stage) (qq33 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq2 (qq14.run (qq18.run (qq28.run
            (qq32.run i))))).C))) (qq34 : Rep qq32.stage y qq33) => have qq36 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq32.stage)
            (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx (Rep.reidx qq3 qq14) qq18) qq28) qq32)) :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq2 (qq14.run (qq18.run
            (qq28.run (qq32.run i)))))) (@Transfer.Prog.models_empty qq32.stage) qq36 :); have qq38 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq37 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ =>
            Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters (qq2 (qq14.run (qq18.run (qq28.run (qq32.run i))))))) (@Transfer.Prog.models_empty qq32.stage) qq38 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ =>
            Finset ρ.2) qq17 _ s _ (fun i => qq15 (qq18.run (qq28.run (qq32.run i)))) qq39 (@Rep.reidx _ qq17 _ s _ (@Rep.reidx _ qq17 _ s _ (@Rep.reidx _ qq17 _ s qq15 qq16 qq18) qq28) qq32) :); have qq41 := (Transfer.Prog.rep_readType _
            (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq40 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq31 _ (fun i => FiniteEnum.Seq (qq15 (qq18.run (qq28.run (qq32.run i)))))
            (@Transfer.Prog.models_empty qq32.stage) qq41 :); have qq43 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ qq42 :); have qq215 := (fun (qq44 : Reidx qq32.stage) (qq45 : ∀ (i : ShelfModel.Sample), Finite
            (FiniteEnum.Seq (qq15 (qq18.run (qq28.run (qq32.run (qq44.run i))))))) => have qq46 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run i))))))
            (@Transfer.Prog.models_empty qq44.stage) (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx (Rep.reidx qq3 qq14) qq18) qq28) qq32) qq44) :); have qq47 := (Transfer.Prog.models_push _
            (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq35 _ y _ (fun i => qq33 (qq44.run i)) qq46 (@Rep.reidx _ qq35 _ y qq33 qq34 qq44) :); have qq48 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq47 :);
            have qq56 := (Rep.reidx (@Rep.reidx _ qq17 _ s _ (@Rep.reidx _ qq17 _ s _ (@Rep.reidx _ qq17 _ s qq15 qq16 qq18) qq28) qq32) qq44 :); have qq213 := (fun (qq49 : Reidx qq44.stage) (qq50 : (i : ShelfModel.Sample) → Assign (qq33
            (qq44.run (qq49.run i)))) (qq51 : Rep qq49.stage q qq50) => have qq52 := (Rep.reidx (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx (Rep.reidx qq3 qq14) qq18) qq28) qq32) qq44) qq49 :);
            have qq53 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))) (@Transfer.Prog.models_empty qq49.stage) qq52 :);
            have qq55 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters (qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))))) (@Transfer.Prog.models_empty qq49.stage)
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq7 _ _ _ _ (@Transfer.Prog.models_empty qq49.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ qq53))) :);
            have qq57 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq17 _ s _ (fun i => qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i)))))) qq55 (Rep.reidx qq56 qq49) :); have qq58 := (Transfer.Prog.rep_readType _
            (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq57 :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq31 _ (fun i => FiniteEnum.Seq (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i)))))))
            (@Transfer.Prog.models_empty qq49.stage) qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq35 _ (fun i => Slab (Catalog.Sym (Catalog.tokens (qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run
            (qq49.run i))))))).C))) qq59 (@Transfer.Prog.rep_readType _ _ _ _ _ qq53) :); have qq91 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v qq19 qq20 qq28) qq32) qq44) qq49 :);
            have qq92 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) qq53 qq91 :); have qq93 := (Transfer.Prog.models_push _ (fun ρ => Finset
            (Alphabet.Key (letters ρ.1.2))) qq17 _ s _ (fun i => qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i)))))) qq92 (Rep.reidx qq56 qq49) :); have qq94 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ qq90) _ qq93 :); have qq95 := (@Transfer.Prog.models_push qq49.stage ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2) qq83 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 1) qq10
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq31) qq35) qq54 (fun i => ⟨⟨PUnit.unit, FiniteEnum.Seq (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))⟩, Slab
            (Catalog.Sym (Catalog.tokens (qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))).C))⟩) (fun i => tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) (qq15 (qq18.run (qq28.run (qq32.run (qq44.run
            (qq49.run i))))))) qq60 qq94 :); have qq96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq31 _ i _ (fun i => qq29 (qq32.run (qq44.run (qq49.run i)))) qq95 (@Rep.reidx _ qq31 _ i _ (@Rep.reidx _ qq31 _ i _
            (@Rep.reidx _ qq31 _ i qq29 qq30 qq32) qq44) qq49) :); have qq97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq31 qq35 qq54 i) _ qq96 :); have qq99 := (@Transfer.Prog.models_push qq49.stage ((_ : PUnit.{1}) × Frame)
            (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq35 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) qq98 (fun i => ⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run
            (qq49.run i))))))⟩) (fun i => tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i)))))) (qq29 (qq32.run (qq44.run (qq49.run i))))) qq53 qq97 :);
            have qq101 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters (qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))))) qq59 (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq7 _ _ _ _ (@Transfer.Prog.models_empty qq49.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ qq53))) :); have qq102 := (Transfer.Prog.rep_read _ _ _ _ _
            (@atIdx._proof_1 qq11 s) _ qq57 :); have qq103 := (@Transfer.Prog.models_push qq49.stage ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2) (Arr qq31 qq11) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
            Type 1) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq31) qq11) (atIdx s) (fun i => ⟨⟨PUnit.unit, FiniteEnum.Seq (qq15 (qq18.run (qq28.run (qq32.run (qq44.run
            (qq49.run i))))))⟩, Alphabet.Key (letters (qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))))⟩) (fun i i_1 => DFunLike.coe (emb (qq15 (qq18.run (qq28.run (qq32.run (qq44.run
            (qq49.run i))))))) i_1) qq101 qq102 :); have qq104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq31 _ i _ (fun i => qq29 (qq32.run (qq44.run (qq49.run i)))) qq103 (@Rep.reidx _ qq31 _ i _ (@Rep.reidx _ qq31 _ i _
            (@Rep.reidx _ qq31 _ i qq29 qq30 qq32) qq44) qq49) :); have qq105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq31 qq11 (atIdx s) i) _ qq104 :); have qq106 := (@Transfer.Prog.models_push qq49.stage
            ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key (letters ρ.1.2)) qq11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Frame) qq4 Transfer.Prog.empty z.f) v) qq100 (fun i => ⟨⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))⟩, qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))⟩) (fun i => DFunLike.coe (emb
            (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))) (qq29 (qq32.run (qq44.run (qq49.run i))))) qq92 qq105 :); have qq107 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v qq100) _ qq106 :);
            have qq108 := (@Transfer.Prog.models_push qq49.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq35 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq35 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) qq98) (fuel v qq100) (fun i => ⟨⟨PUnit.unit, qq2 (qq14.run (qq18.run
            (qq28.run (qq32.run (qq44.run (qq49.run i))))))⟩, tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i)))))) (qq29 (qq32.run (qq44.run (qq49.run i))))⟩) (fun i =>
            temper (qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) (DFunLike.coe (emb (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))) (qq29 (qq32.run (qq44.run (qq49.run i)))))) qq99 qq107 :);
            have qq109 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq35 _ y _ (fun i => qq33 (qq44.run (qq49.run i))) qq108 (@Rep.reidx _ qq35 _ y _
            (@Rep.reidx _ qq35 _ y qq33 qq34 qq44) qq49) :); have qq114 := (fun (qq113 : ShelfModel.Sample) => qq45 (qq49.run qq113) :); have qq116 := (@Transfer.Prog.models_assumeProof qq49.stage ((_ : (_ : PUnit.{1}) × Frame) × Type)
            (fun ρ => Finite ρ.2) _ qq115 qq110 (fun i => ⟨⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))⟩, FiniteEnum.Seq (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))⟩) qq114
            (@Transfer.Prog.models_push _ _ _ _ _ qq31 _ _ qq53 qq58) :); have qq117 := (@Transfer.Prog.models_push qq49.stage ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym
            (Catalog.tokens ρ.1.1.2.C))) qq83 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) (HFinite qq31) qq115 qq110) qq54 (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq28.run (qq32.run
            (qq44.run (qq49.run i))))))⟩, FiniteEnum.Seq (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))⟩, qq45 (qq49.run i)⟩) (fun i => tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) (qq15 (qq18.run (qq28.run
            (qq32.run (qq44.run (qq49.run i))))))) qq116 qq94 :); have qq118 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.pi._proof_2 z _ qq110 qq54) _ qq117 :); have qq119 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) qq35 _ y _ (fun i => qq33 (qq44.run (qq49.run i))) qq53 (@Rep.reidx _ qq35 _ y _ (@Rep.reidx _ qq35 _ y qq33 qq34 qq44) qq49) :); have qq120 := (@Transfer.Prog.models_push qq49.stage
            ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq35 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) qq35 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) y) qq111 (fun i => ⟨⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))⟩, qq33 (qq44.run
            (qq49.run i))⟩) (fun (x104 : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x104))))))).C)) (Catalog.Sym (Catalog.tokens (qq2 (qq14.run (qq18.run
            (qq28.run (qq32.run (qq44.run (qq49.run x104))))))).C)) (FiniteEnum.Seq (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x104))))))) (Fintype.ofFinite (FiniteEnum.Seq (qq15 (qq18.run (qq28.run (qq32.run (qq44.run
            (qq49.run x104)))))))) (tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run x104))))) (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x104)))))))) qq119 qq118 :); have qq121 := (@Transfer.Prog.models_push qq49.stage
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq35 (Transfer.Prog.push
            ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq35 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) qq35 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) y) qq111) qq98 (fun (x106 : ShelfModel.Sample) => @Sigma.mk ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (⟨⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x106))))))⟩, qq33 (qq44.run (qq49.run x106))⟩) (@Slab.pi
            (Catalog.Slot (Catalog.tokens (qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x106))))))).C)) (Catalog.Sym (Catalog.tokens (qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x106))))))).C))
            (FiniteEnum.Seq (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x106))))))) (Fintype.ofFinite (FiniteEnum.Seq (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x106)))))))) (tray (qq19 (qq28.run (qq32.run (qq44.run
            (qq49.run x106))))) (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x106))))))))) (fun i => tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i)))))) (qq29
            (qq32.run (qq44.run (qq49.run i))))) qq120 qq97 :); have qq122 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))) qq59 qq52 :);
            have qq123 := (@Transfer.Prog.models_push qq49.stage ((_ : (_ : PUnit.{1}) × Type) × Frame) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq83 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Frame) qq4
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq31) z.f) qq54 (fun i => ⟨⟨PUnit.unit, FiniteEnum.Seq (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))⟩, qq2 (qq14.run
            (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))⟩) (fun i => tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))) qq122 qq94 :);
            have qq124 := (Rep.reidx (@Rep.reidx _ qq31 _ i _ (@Rep.reidx _ qq31 _ i qq29 qq30 qq32) qq44) qq49 :); have qq125 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq31 _ i _ (fun i => qq29 (qq32.run (qq44.run
            (qq49.run i)))) qq123 qq124 :); have qq126 := (Transfer.Prog.rep_read _ _ _ _ _ (@Link.proj._proof_1 z _ qq110 qq54 i) _ qq125 :); have qq127 := (@Transfer.Prog.models_push qq49.stage
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Slab.Hom ρ.1.2 ρ.2)
            (links qq111 qq98) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq35
            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq35 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab
            (Catalog.Sym (Catalog.tokens ρ.2.C))) qq35 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) y) qq111) qq98) qq112 (fun (x112 : ShelfModel.Sample) => @Sigma.mk ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab
            (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (@Sigma.mk ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C)))
            (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (⟨⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x112))))))⟩, qq33 (qq44.run (qq49.run x112))⟩) (@Slab.pi (Catalog.Slot (Catalog.tokens (qq2
            (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x112))))))).C)) (Catalog.Sym (Catalog.tokens (qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x112))))))).C)) (FiniteEnum.Seq (qq15 (qq18.run (qq28.run
            (qq32.run (qq44.run (qq49.run x112))))))) (Fintype.ofFinite (FiniteEnum.Seq (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x112)))))))) (tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run x112))))) (qq15 (qq18.run
            (qq28.run (qq32.run (qq44.run (qq49.run x112))))))))) (tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run x112))))) (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run x112)))))) (qq29 (qq32.run (qq44.run
            (qq49.run x112)))))) (fun i => Pi.evalAddMonoidHom (fun i_1 => (tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i)))))) i_1).A) (qq29 (qq32.run (qq44.run
            (qq49.run i))))) qq121 qq126 :); have qq197 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) qq17 _ s _ (fun i => qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i)))))) qq53
            (Rep.reidx qq56 qq49) :); have qq198 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) qq197 qq91 :); have qq199 := (Rep.reidx
            (@Rep.reidx _ qq35 _ y qq33 qq34 qq44) qq49 :); have qq200 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq35 _ y _ (fun i => qq33 (qq44.run (qq49.run i))) qq198 qq199 :);
            have qq201 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings y) _ q _ qq50 qq200 qq51 :); have qq202 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq196) _ qq201 :);
            have qq203 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.1.1.2 ρ.1.1.2) (links y qq111) _ f _ (fun i => AddMonoidHom.pi fun i_1 => qq50 i (DFunLike.coe (emb (qq15 (qq18.run (qq28.run (qq32.run (qq44.run
            (qq49.run i))))))) i_1)) qq127 qq202 :); have qq204 := (Transfer.Prog.rep_read _ _ _ _ _ (@Link.comp._proof_1 z y qq111 qq98 qq112 f) _ qq203 :); have qq205 := (@Transfer.Prog.models_push qq49.stage
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Slab.Hom ρ.2 ρ.1.1.2) (links y qq98)
            (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq35
            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq35 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab
            (Catalog.Sym (Catalog.tokens ρ.2.C))) qq35 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) qq98) (fuel v qq100)) y) (Link.comp qq112 f) (fun i => ⟨⟨⟨⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq28.run
            (qq32.run (qq44.run (qq49.run i))))))⟩, tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i)))))) (qq29 (qq32.run (qq44.run (qq49.run i))))⟩, temper (qq19 (qq28.run
            (qq32.run (qq44.run (qq49.run i))))) (DFunLike.coe (emb (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))) (qq29 (qq32.run (qq44.run (qq49.run i)))))⟩, qq33 (qq44.run (qq49.run i))⟩) (fun i => AddMonoidHom.comp
            (Pi.evalAddMonoidHom (fun i_1 => (tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i)))))) i_1).A) (qq29 (qq32.run (qq44.run (qq49.run i))))) (AddMonoidHom.pi
            fun i_1 => qq50 i (DFunLike.coe (emb (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))) i_1))) qq109 qq204 :); have qq206 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.send._proof_1 z y q v qq100) _
            (@Transfer.Prog.models_push _ _ _ qq11 _ qq100 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q _ qq50 qq119 qq51) qq105) :); have qq207 := (@Transfer.Prog.models_push qq49.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab
            (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Slab.Hom ρ.2 ρ.1.1.2) (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links y (fuel v qq100))
            (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ =>
            Slab.Hom ρ.2 ρ.1.1.2) (links y qq98) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.1.1.2.C))) qq35 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq35 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq35 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) qq98) (fuel v qq100)) y) (Link.comp qq112 f))
            (Firing.send q v qq100) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))⟩, tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) (qq15 (qq18.run (qq28.run (qq32.run (qq44.run
            (qq49.run i)))))) (qq29 (qq32.run (qq44.run (qq49.run i))))⟩, temper (qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) (DFunLike.coe (emb (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))) (qq29 (qq32.run
            (qq44.run (qq49.run i)))))⟩, qq33 (qq44.run (qq49.run i))⟩, AddMonoidHom.comp (Pi.evalAddMonoidHom (fun i_1 => (tray (qq19 (qq28.run (qq32.run (qq44.run (qq49.run i))))) (qq15 (qq18.run (qq28.run (qq32.run (qq44.run
            (qq49.run i)))))) i_1).A) (qq29 (qq32.run (qq44.run (qq49.run i))))) (AddMonoidHom.pi fun i_1 => qq50 i (DFunLike.coe (emb (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))) i_1))⟩) (fun i => qq50 i (DFunLike.coe
            (emb (qq15 (qq18.run (qq28.run (qq32.run (qq44.run (qq49.run i))))))) (qq29 (qq32.run (qq44.run (qq49.run i)))))) qq205 qq206 :); have qq208 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.1.1.1.2 = ρ.1.1.1.2 ∧ ρ.1.2 ≍ ρ.2) _ _ qq207 :); have qq211 := (fun (qq209 : ShelfModel.Sample) => @qqq0 _ _ (qq19 (qq28.run (qq32.run (qq44.run (qq49.run qq209))))) (qq29 (qq32.run (qq44.run (qq49.run qq209)))) (qq33
            (qq44.run (qq49.run qq209))) (qq45 (qq49.run qq209)) (qq50 qq209) :); have qq212 := (Transfer.finish (SameLink (Link.comp qq112 f) (Firing.send q v qq100)) _ qq208 qq211 :); (Transfer.doneBase qq49.stage _ qq212 :) :);
            (Transfer.discharge _ _ (firings y) _ _ qq48 qq213 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteIdx qq11 s)) _ (Transfer.tr_fact (IsHFinite qq31) _ qq43) qq215 :) :); (Transfer.discharge _ _ qq35 _ _
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx (Rep.reidx qq3 qq14) qq18) qq28))) qq217 :) :);
            (Transfer.discharge _ _ qq31 _ _ qq27 qq219 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx qq1 qq4 _ z.f qq2 qq3 qq14))) qq220 :) :); (Transfer.discharge _ _ qq17 _ _ qq13 qq222 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Frame) qq223 :)
          exact Transfer.doneClose _ _ qq225); clear v s free_rack h this t m y q hq f i; intro capture s v i y capture q); exact ⟨rfl,.refl _⟩
    · (suffices qqq0 : ∀ (capture : Frame), ∀ (x14 : Finset (Alphabet.Key (letters capture))), ∀ {x15 : Slab (Catalog.Sym (Catalog.tokens capture.C))}, ∀ (x16 : Finite
         (FiniteEnum.Seq x14)), ∀ (x17 : Option capture.K.V), ∀ (x18 : Assign x15), ∀ (j : Alphabet.Key (letters capture)), (j ∈ x14) → @Eq (x15.A →+ j.tag.r.Band) (@Assign.pre capture (@Slab.pi (Catalog.Slot (Catalog.tokens capture.C))
         (Catalog.Sym (Catalog.tokens capture.C)) (FiniteEnum.Seq x14) (@Fintype.ofFinite (FiniteEnum.Seq x14) (Bed.pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, FiniteEnum.Seq x14⟩, x16⟩, tray x17 x14⟩)) (tray x17 x14)) x15 (racked x17 x14)
         (AddMonoidHom.pi fun i => x18 (DFunLike.coe (emb x14) i)) j) (x18 j) from (by
          set_option backward.isDefEq.respectTransparency false in
          let qq4 := fixed Frame
          let qq7 := fixed Alphabet
          let qq10 := GermKit.U.standard (Type 1)
          let qq11 := keys (abc z)
          let qq17 := HFinset qq11
          let qq21 := beds z
          let qq29 := GermKit.U.standard Type
          let qq30 := FiniteEnum.idx s
          let qq50 := room v s
          have qq51 := @Bed.pi._proof_2 z _ (@instHFiniteIdx qq11 s) (shelf v s)
          let qq58 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) qq29 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) qq30
          let qq82 := Arr qq30 qq21
          have qq89 := fun (qq60 : ShelfModel.Stage) => have qq87 := (fun (qq61 : ShelfModel.Sample → Frame) (qq62 : Rep qq60 z.f qq61) => have qq85 := (fun (qq63 : Reidx qq60) (qq64 : (i : ShelfModel.Sample) → Option (qq61
            (qq63.run i)).K.V) (qq65 : Rep qq63.stage v qq64) => have qq66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq61 (qq63.run i))) (@Transfer.Prog.models_empty qq63.stage)
            (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq63.stage) (@Rep.reidx qq60 qq4 _ z.f qq61 qq62 qq63))) :);
            have qq67 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq66 :); have qq68 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters (qq61 (qq63.run i))))
            (@Transfer.Prog.models_empty qq63.stage) qq67 :); have qq69 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq68 :); have qq84 := (fun (qq70 : Reidx qq63.stage) (qq71 : (i : ShelfModel.Sample) → Finset (Alphabet.Key
            (letters (qq61 (qq63.run (qq70.run i)))))) (qq72 : Rep qq70.stage s qq71) => have qq73 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq61 (qq63.run (qq70.run i))) (@Transfer.Prog.models_empty qq70.stage)
            (Rep.reidx (Rep.reidx qq62 qq63) qq70) :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => qq64 (qq70.run i)) qq73 (@Rep.reidx _ _ _ v qq64 qq65 qq70) :);
            have qq75 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) qq17 _ s _ qq71 qq74 qq72 :); have qq76 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters
            (qq61 (qq63.run (qq70.run i))))) (@Transfer.Prog.models_empty qq70.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq7 _ _ _ _ (@Transfer.Prog.models_empty qq70.stage)
            (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ qq73))) :); have qq77 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq17 _ s _ qq71 qq76 qq72 :); have qq78 := (Transfer.Prog.rep_readType _ (fun ρ =>
            FiniteEnum.Seq ρ.2) _ _ qq77 :); have qq79 := (Transfer.Prog.models_push _ (fun ρ => Type) qq29 _ qq30 _ (fun i => FiniteEnum.Seq (qq71 i)) (@Transfer.Prog.models_empty qq70.stage) qq78 :);
            have qq80 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq21 _ (fun i => Slab (Catalog.Sym (Catalog.tokens (qq61 (qq63.run (qq70.run i))).C))) qq79 (@Transfer.Prog.rep_readType _ _ _ _ _ qq73) :);
            have qq81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq80 :); have qq83 := (@Transfer.Prog.fits qq70.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ =>
            FiniteEnum.Seq ρ.2 → Material ρ.1.1.2) (fun ρ => tray ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) qq17 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) v) s) qq82 (fun i => ⟨⟨⟨PUnit.unit, qq61 (qq63.run (qq70.run i))⟩, qq64
            (qq70.run i)⟩, qq71 i⟩) qq75 qq81 :); (Transfer.doneBase qq70.stage _ qq83 :) :); (Transfer.discharge _ _ qq17 _ _ qq69 qq84 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType qq60 _ _ _ _
            (@Transfer.Prog.models_push qq60 (PUnit.{1}) _ qq4 _ z.f _ qq61 (@Transfer.Prog.models_empty qq60) qq62)) qq85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq60 (Type 2) Frame) qq87 :)
          have qq91 := @instHFiniteIdx qq11 s
          have qq140 := fun (qq95 : ShelfModel.Stage) => have qq138 := (fun (qq96 : ShelfModel.Sample → Frame) (qq97 : Rep qq95 z.f qq96) => have qq136 := (fun (qq98 : Reidx qq95) (qq99 : (i : ShelfModel.Sample) → Option (qq96
            (qq98.run i)).K.V) (qq100 : Rep qq98.stage v qq99) => have qq101 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq96 (qq98.run i))) (@Transfer.Prog.models_empty qq98.stage)
            (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq98.stage) (@Rep.reidx qq95 qq4 _ z.f qq96 qq97 qq98))) :);
            have qq102 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq101 :); have qq103 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters (qq96 (qq98.run i))))
            (@Transfer.Prog.models_empty qq98.stage) qq102 :); have qq104 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq103 :); have qq135 := (fun (qq105 : Reidx qq98.stage) (qq106 : (i : ShelfModel.Sample) → Finset
            (Alphabet.Key (letters (qq96 (qq98.run (qq105.run i)))))) (qq107 : Rep qq105.stage s qq106) => have qq108 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq96 (qq98.run (qq105.run i)))
            (@Transfer.Prog.models_empty qq105.stage) (Rep.reidx (Rep.reidx qq97 qq98) qq105) :); have qq109 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq108 :); have qq110 := (Transfer.Prog.models_push _ (fun ρ =>
            Alphabet) qq7 _ (abc z) _ (fun i => letters (qq96 (qq98.run (qq105.run i)))) (@Transfer.Prog.models_empty qq105.stage) qq109 :); have qq111 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq110 :);
            have qq112 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters (qq96 (qq98.run (qq105.run i))))) (@Transfer.Prog.models_empty qq105.stage) qq111 :);
            have qq113 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq17 _ s _ qq106 qq112 qq107 :); have qq114 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq113 :); have qq115 := (Transfer.Prog.models_push _
            (fun ρ => Type) qq29 _ qq30 _ (fun i => FiniteEnum.Seq (qq106 i)) (@Transfer.Prog.models_empty qq105.stage) qq114 :); have qq116 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ qq115 :); have qq133 := (fun
            (qq117 : Reidx qq105.stage) (qq118 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (qq106 (qq117.run i)))) => have qq119 := (Rep.reidx (Rep.reidx (Rep.reidx qq97 qq98) qq105) qq117 :);
            have qq120 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq96 (qq98.run (qq105.run (qq117.run i)))) (@Transfer.Prog.models_empty qq117.stage) qq119 :); have qq121 := (Transfer.Prog.models_push _
            (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => qq99 (qq105.run (qq117.run i))) qq120 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v qq99 qq100 qq105) qq117) :); have qq122 := (Transfer.Prog.models_push _ (fun ρ => Finset
            (Alphabet.Key (letters ρ.1.2))) qq17 _ s _ (fun i => qq106 (qq117.run i)) qq121 (Rep.reidx qq107 qq117) :); have qq123 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters (qq96
            (qq98.run (qq105.run (qq117.run i)))))) (@Transfer.Prog.models_empty qq117.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq7 _ _ _ _ (@Transfer.Prog.models_empty qq117.stage)
            (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ qq120))) :); have qq124 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq17 _ s _ (fun i => qq106 (qq117.run i)) qq123 (Rep.reidx qq107 qq117) :);
            have qq125 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq124 :); have qq126 := (Transfer.Prog.models_push _ (fun ρ => Type) qq29 _ qq30 _ (fun i => FiniteEnum.Seq (qq106 (qq117.run i))) qq120 qq125 :);
            have qq127 := (@Transfer.Prog.models_assumeProof qq117.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ qq58 qq91 (fun i => ⟨⟨PUnit.unit, qq96 (qq98.run (qq105.run (qq117.run i)))⟩, FiniteEnum.Seq (qq106
            (qq117.run i))⟩) qq118 qq126 :); have qq128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq89) _ qq122 :); have qq129 := (@Transfer.Prog.models_push qq117.stage
            ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq82 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2)
            (HFinite qq30) qq58 qq91) (shelf v s) (fun i => ⟨⟨⟨PUnit.unit, qq96 (qq98.run (qq105.run (qq117.run i)))⟩, FiniteEnum.Seq (qq106 (qq117.run i))⟩, qq118 i⟩) (fun i => tray (qq99 (qq105.run (qq117.run i))) (qq106
            (qq117.run i))) qq127 qq128 :); have qq130 := (@Transfer.Prog.models_push qq117.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq21 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Frame) qq4 Transfer.Prog.empty z.f) qq50 (fun i => ⟨PUnit.unit, qq96 (qq98.run (qq105.run (qq117.run i)))⟩) (fun (i : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (qq96 (qq98.run (qq105.run (qq117.run i)))).C))
            (Catalog.Sym (Catalog.tokens (qq96 (qq98.run (qq105.run (qq117.run i)))).C)) (FiniteEnum.Seq (qq106 (qq117.run i))) (Fintype.ofFinite (FiniteEnum.Seq (qq106 (qq117.run i)))) (tray (qq99 (qq105.run (qq117.run i))) (qq106
            (qq117.run i)))) qq120 (Transfer.Prog.rep_read _ _ _ _ _ qq51 _ qq129) :); have qq131 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq130 :); have qq132 := (@Transfer.Prog.fits qq117.stage
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => Assign (stockroom ρ.1.2 ρ.2)) (fun ρ => racked ρ.1.2 ρ.2) (Transfer.Prog.push
            ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) qq17 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Frame) qq4 Transfer.Prog.empty z.f) v) s) (firings qq50) (fun i => ⟨⟨⟨PUnit.unit, qq96 (qq98.run (qq105.run (qq117.run i)))⟩, qq99 (qq105.run (qq117.run i))⟩, qq106 (qq117.run i)⟩) qq122 qq131 :);
            (Transfer.doneBase qq117.stage _ qq132 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteIdx qq11 s)) _ (Transfer.tr_fact (IsHFinite qq30) _ qq116) qq133 :) :); (Transfer.discharge _ _ qq17 _ _ qq104 qq135 :) :);
            (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType qq95 _ _ _ _ (@Transfer.Prog.models_push qq95 (PUnit.{1}) _ qq4 _ z.f _ qq96 (@Transfer.Prog.models_empty qq95) qq97)) qq136 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq95 (Type 2) Frame) qq138 :)
          have qq210 := fun (qq143 : ShelfModel.Stage) => have qq208 := (fun (qq144 : ShelfModel.Sample → Frame) (qq145 : Rep qq143 z.f qq144) => have qq206 := (fun (qq146 : Reidx qq143) (qq147 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
            (Catalog.tokens (qq144 (qq146.run i)).C))) (qq148 : Rep qq146.stage y qq147) => have qq149 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq144 (qq146.run i)) (@Transfer.Prog.models_empty qq146.stage)
            (Rep.reidx qq145 qq146) :); have qq150 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq21 _ y _ qq147 qq149 qq148 :); have qq151 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Assign ρ.2) _ _ qq150 :); have qq204 := (fun (qq152 : Reidx qq146.stage) (qq153 : (i : ShelfModel.Sample) → Assign (qq147 (qq152.run i))) (qq154 : Rep qq152.stage q qq153) => have qq155 := (Transfer.Prog.models_push _ (fun ρ =>
            Alphabet) qq7 _ (abc z) _ (fun i => letters (qq144 (qq146.run (qq152.run i)))) (@Transfer.Prog.models_empty qq152.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty qq152.stage) (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq145 qq146) qq152))) :); have qq156 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq155 :);
            have qq157 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters (qq144 (qq146.run (qq152.run i))))) (@Transfer.Prog.models_empty qq152.stage) qq156 :);
            have qq158 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq157 :); have qq203 := (fun (qq159 : Reidx qq152.stage) (qq160 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (qq144 (qq146.run (qq152.run
            (qq159.run i))))))) (qq161 : Rep qq159.stage s qq160) => have qq162 := (Rep.reidx (Rep.reidx (Rep.reidx qq145 qq146) qq152) qq159 :); have qq163 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq144
            (qq146.run (qq152.run (qq159.run i)))) (@Transfer.Prog.models_empty qq159.stage) qq162 :); have qq164 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq163 :); have qq165 := (Transfer.Prog.models_push _ (fun ρ =>
            Alphabet) qq7 _ (abc z) _ (fun i => letters (qq144 (qq146.run (qq152.run (qq159.run i))))) (@Transfer.Prog.models_empty qq159.stage) qq164 :); have qq166 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq165 :);
            have qq167 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key (letters (qq144 (qq146.run (qq152.run (qq159.run i)))))) (@Transfer.Prog.models_empty qq159.stage) qq166 :);
            have qq168 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq17 _ s _ qq160 qq167 qq161 :); have qq169 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq168 :); have qq170 := (Transfer.Prog.models_push _
            (fun ρ => Type) qq29 _ qq30 _ (fun i => FiniteEnum.Seq (qq160 i)) (@Transfer.Prog.models_empty qq159.stage) qq169 :); have qq171 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ qq170 :); have qq201 := (fun
            (qq172 : Reidx qq159.stage) (qq173 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (qq160 (qq172.run i)))) => have qq199 := (fun (qq174 : Reidx qq172.stage) (qq175 : (i : ShelfModel.Sample) → Option (qq144 (qq146.run
            (qq152.run (qq159.run (qq172.run (qq174.run i)))))).K.V) (qq176 : Rep qq174.stage v qq175) => have qq177 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq144 (qq146.run (qq152.run (qq159.run (qq172.run
            (qq174.run i)))))) (@Transfer.Prog.models_empty qq174.stage) (@Rep.reidx _ qq4 _ z.f _ (@Rep.reidx _ qq4 _ z.f _ qq162 qq172) qq174) :); have qq178 := (Rep.reidx (@Rep.reidx _ qq17 _ s qq160 qq161 qq172) qq174 :);
            have qq179 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) qq17 _ s _ (fun i => qq160 (qq172.run (qq174.run i))) qq177 qq178 :); have qq180 := (Transfer.Prog.models_push _ (fun ρ =>
            Option ρ.1.2.K.V) (modes z) _ v _ qq175 qq179 qq176 :); have qq181 := (Rep.reidx (@Rep.reidx _ qq21 _ y _ (@Rep.reidx _ qq21 _ y _ (@Rep.reidx _ qq21 _ y qq147 qq148 qq152) qq159) qq172) qq174 :);
            have qq182 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq21 _ y _ (fun i => qq147 (qq152.run (qq159.run (qq172.run (qq174.run i))))) qq180 qq181 :);
            have qq183 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings y) _ q _ (fun i => qq153 (qq159.run (qq172.run (qq174.run i)))) qq182 (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _
            (@Rep.reidx _ _ _ q qq153 qq154 qq159) qq172) qq174) :); have qq185 := (fun (qq184 : ShelfModel.Sample) => qq173 (qq174.run qq184) :); have qq186 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i =>
            Alphabet.Key (letters (qq144 (qq146.run (qq152.run (qq159.run (qq172.run (qq174.run i)))))))) (@Transfer.Prog.models_empty qq174.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ qq7 _ _ _ _ (@Transfer.Prog.models_empty qq174.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ qq177))) :); have qq187 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq17 _ s _ (fun i =>
            qq160 (qq172.run (qq174.run i))) qq186 qq178 :); have qq188 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq187 :); have qq189 := (Transfer.Prog.models_push _ (fun ρ => Type) qq29 _ qq30 _ (fun i =>
            FiniteEnum.Seq (qq160 (qq172.run (qq174.run i)))) qq177 qq188 :); have qq190 := (@Transfer.Prog.models_assumeProof qq174.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ qq58 qq91 (fun i =>
            ⟨⟨PUnit.unit, qq144 (qq146.run (qq152.run (qq159.run (qq172.run (qq174.run i)))))⟩, FiniteEnum.Seq (qq160 (qq172.run (qq174.run i)))⟩) qq185 qq189 :); have qq191 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V)
            (modes z) _ v _ qq175 qq177 qq176 :); have qq192 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) qq17 _ s _ (fun i => qq160 (qq172.run (qq174.run i))) qq191 qq178 :);
            have qq193 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq89) _ qq192 :); have qq194 := (@Transfer.Prog.models_push qq174.stage ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab
            (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq82 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) (HFinite qq30) qq58 qq91) (shelf v s) (fun i => ⟨⟨⟨PUnit.unit, qq144 (qq146.run (qq152.run
            (qq159.run (qq172.run (qq174.run i)))))⟩, FiniteEnum.Seq (qq160 (qq172.run (qq174.run i)))⟩, qq173 (qq174.run i)⟩) (fun i => tray (qq175 i) (qq160 (qq172.run (qq174.run i)))) qq190 qq193 :);
            have qq195 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq21 _ y _ (fun i => qq147 (qq152.run (qq159.run (qq172.run (qq174.run i))))) qq177 qq181 :);
            have qq196 := (@Transfer.Prog.models_push qq174.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq21 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq21 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) y) qq50 (fun i => ⟨⟨PUnit.unit, qq144 (qq146.run (qq152.run
            (qq159.run (qq172.run (qq174.run i)))))⟩, qq147 (qq152.run (qq159.run (qq172.run (qq174.run i))))⟩) (fun (i : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (qq144 (qq146.run (qq152.run (qq159.run (qq172.run
            (qq174.run i)))))).C)) (Catalog.Sym (Catalog.tokens (qq144 (qq146.run (qq152.run (qq159.run (qq172.run (qq174.run i)))))).C)) (FiniteEnum.Seq (qq160 (qq172.run (qq174.run i)))) (Fintype.ofFinite (FiniteEnum.Seq (qq160 (qq172.run
            (qq174.run i))))) (tray (qq175 i) (qq160 (qq172.run (qq174.run i))))) qq195 (Transfer.Prog.rep_read _ _ _ _ _ qq51 _ qq194) :); have qq197 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ qq196 :);
            have qq198 := (@Transfer.Prog.fits qq174.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Option ρ.1.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Assign ρ.2) (fun ρ =>
            ρ.1.2.A →+ (i : FiniteEnum.Seq ρ.1.1.1.2) → (tray ρ.1.1.2 ρ.1.1.1.2 i).A) (fun ρ => AddMonoidHom.pi fun i => ρ.2 (DFunLike.coe (emb ρ.1.1.1.2) i)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset
            (Alphabet.Key (letters ρ.2))) × Option ρ.1.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Assign ρ.2) (firings y) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key
            (letters ρ.2))) × Option ρ.1.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq21 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Option ρ.1.2.K.V) (modes z)
            (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) qq17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) s) v) y) q) (links y qq50) (fun i =>
            ⟨⟨⟨⟨⟨PUnit.unit, qq144 (qq146.run (qq152.run (qq159.run (qq172.run (qq174.run i)))))⟩, qq160 (qq172.run (qq174.run i))⟩, qq175 i⟩, qq147 (qq152.run (qq159.run (qq172.run (qq174.run i))))⟩, qq153 (qq159.run (qq172.run
            (qq174.run i)))⟩) qq183 qq197 :); (Transfer.doneBase qq174.stage _ qq198 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _
            (@Transfer.Prog.models_empty _) (@Rep.reidx _ qq4 _ z.f _ qq162 qq172))) qq199 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteIdx qq11 s)) _ (Transfer.tr_fact (IsHFinite qq30) _ qq171) qq201 :) :);
            (Transfer.discharge _ _ qq17 _ _ qq158 qq203 :) :); (Transfer.discharge _ _ (firings y) _ _ qq151 qq204 :) :); (Transfer.discharge _ _ qq21 _ _ (@Transfer.Prog.rep_readType qq143 _ _ _ _ (@Transfer.Prog.models_push qq143
            (PUnit.{1}) _ qq4 _ z.f _ qq144 (@Transfer.Prog.models_empty qq143) qq145)) qq206 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq143 (Type 2) Frame) qq208 :)
          have qq235 := fun (qq1 : ShelfModel.Stage) => have qq233 := (fun (qq2 : ShelfModel.Sample → Frame) (qq3 : Rep qq1 z.f qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ qq2
            (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq5 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq2 i))
            (@Transfer.Prog.models_empty qq1) qq6 :); have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq8 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key
            (letters (qq2 i))) (@Transfer.Prog.models_empty qq1) qq9 :); have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq12 :); have qq232 := (fun (qq14 : Reidx qq1) (qq15 : (i : ShelfModel.Sample) → Finset
            (Alphabet.Key (letters (qq2 (qq14.run i))))) (qq16 : Rep qq14.stage s qq15) => have qq230 := (fun (qq18 : Reidx qq14.stage) (qq19 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq2 (qq14.run (qq18.run i))).C)))
            (qq20 : Rep qq18.stage y qq19) => have qq22 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq14.run (qq18.run i))) (@Transfer.Prog.models_empty qq18.stage) (Rep.reidx (Rep.reidx qq3 qq14) qq18) :);
            have qq23 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) qq7 _ (abc z) _ (fun i => letters (qq2 (qq14.run (qq18.run i))))
            (@Transfer.Prog.models_empty qq18.stage) qq23 :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ qq24 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i =>
            Alphabet.Key (letters (qq2 (qq14.run (qq18.run i))))) (@Transfer.Prog.models_empty qq18.stage) qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq17 _ s _ (fun i => qq15 (qq18.run i)) qq26
            (@Rep.reidx _ qq17 _ s qq15 qq16 qq18) :); have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq27 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) qq29 _ qq30 _ (fun i => FiniteEnum.Seq
            (qq15 (qq18.run i))) (@Transfer.Prog.models_empty qq18.stage) qq28 :); have qq32 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ qq31 :); have qq228 := (fun (qq33 : Reidx qq18.stage)
            (qq34 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (qq15 (qq18.run (qq33.run i))))) => have qq38 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq14) qq18) qq33 :); have qq226 := (fun (qq35 : Reidx qq33.stage)
            (qq36 : (i : ShelfModel.Sample) → Option (qq2 (qq14.run (qq18.run (qq33.run (qq35.run i))))).K.V) (qq37 : Rep qq35.stage v qq36) => have qq39 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq14.run
            (qq18.run (qq33.run (qq35.run i))))) (@Transfer.Prog.models_empty qq35.stage) (Rep.reidx qq38 qq35) :); have qq40 := (Rep.reidx (@Rep.reidx _ qq21 _ y qq19 qq20 qq33) qq35 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ =>
            Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq21 _ y _ (fun i => qq19 (qq33.run (qq35.run i))) qq39 qq40 :); have qq42 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ qq41 :); have qq224 := (fun
            (qq43 : Reidx qq35.stage) (qq44 : (i : ShelfModel.Sample) → Assign (qq19 (qq33.run (qq35.run (qq43.run i))))) (qq45 : Rep qq43.stage q qq44) => have qq46 := (Rep.reidx (@Rep.reidx _ qq17 _ s _ (@Rep.reidx _ qq17 _ s _
            (@Rep.reidx _ qq17 _ s qq15 qq16 qq18) qq33) qq35) qq43 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq4 _ z.f _ (fun i => qq2 (qq14.run (qq18.run (qq33.run (qq35.run (qq43.run i))))))
            (@Transfer.Prog.models_empty qq43.stage) (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx qq38 qq35) qq43) :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) qq17 _ s _ (fun i => qq15 (qq18.run
            (qq33.run (qq35.run (qq43.run i))))) qq47 qq46 :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq21 _ y _ (fun i => qq19 (qq33.run (qq35.run (qq43.run i)))) qq48
            (@Rep.reidx _ qq21 _ y _ qq40 qq43) :); have qq53 := (fun (qq52 : ShelfModel.Sample) => qq34 (qq35.run (qq43.run qq52)) :); have qq54 := (Transfer.Prog.models_push _ (fun ρ => Type 1) qq10 _ qq11 _ (fun i => Alphabet.Key
            (letters (qq2 (qq14.run (qq18.run (qq33.run (qq35.run (qq43.run i)))))))) (@Transfer.Prog.models_empty qq43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq7 _ _ _ _
            (@Transfer.Prog.models_empty qq43.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq7 (abc._proof_1 z) _ qq47))) :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq17 _ s _ (fun i => qq15 (qq18.run (qq33.run
            (qq35.run (qq43.run i))))) qq54 qq46 :); have qq56 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ qq55 :); have qq57 := (Transfer.Prog.models_push _ (fun ρ => Type) qq29 _ qq30 _ (fun i => FiniteEnum.Seq
            (qq15 (qq18.run (qq33.run (qq35.run (qq43.run i)))))) qq47 qq56 :); have qq59 := (@Transfer.Prog.models_assumeProof qq43.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ qq58 (@instHFiniteIdx qq11 s)
            (fun i => ⟨⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq33.run (qq35.run (qq43.run i)))))⟩, FiniteEnum.Seq (qq15 (qq18.run (qq33.run (qq35.run (qq43.run i)))))⟩) qq53 qq57 :); have qq90 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ qq89) _ (@Transfer.Prog.models_push _ _ _ qq17 _ s _ _ (@Transfer.Prog.models_push _ _ _ _ _ v _ _ qq47 (@Rep.reidx _ _ _ v qq36 qq37 qq43)) qq46) :); have qq92 := (@Transfer.Prog.models_push qq43.stage
            ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq82 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2)
            (HFinite qq30) qq58 qq91) (shelf v s) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq33.run (qq35.run (qq43.run i)))))⟩, FiniteEnum.Seq (qq15 (qq18.run (qq33.run (qq35.run (qq43.run i)))))⟩, qq34 (qq35.run (qq43.run i))⟩)
            (fun i => tray (qq36 (qq43.run i)) (qq15 (qq18.run (qq33.run (qq35.run (qq43.run i)))))) qq59 qq90 :); have qq93 := (@Transfer.Prog.models_push qq43.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) qq21 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) qq50 (fun i => ⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq33.run (qq35.run (qq43.run i)))))⟩) (fun (i : ShelfModel.Sample) =>
            @Slab.pi (Catalog.Slot (Catalog.tokens (qq2 (qq14.run (qq18.run (qq33.run (qq35.run (qq43.run i)))))).C)) (Catalog.Sym (Catalog.tokens (qq2 (qq14.run (qq18.run (qq33.run (qq35.run (qq43.run i)))))).C)) (FiniteEnum.Seq (qq15
            (qq18.run (qq33.run (qq35.run (qq43.run i)))))) (Fintype.ofFinite (FiniteEnum.Seq (qq15 (qq18.run (qq33.run (qq35.run (qq43.run i))))))) (tray (qq36 (qq43.run i)) (qq15 (qq18.run (qq33.run (qq35.run (qq43.run i))))))) qq47
            (Transfer.Prog.rep_read _ _ _ _ _ qq51 _ qq92) :); have qq94 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq21 _ y _ (fun i => qq19 (qq33.run (qq35.run (qq43.run i)))) qq93
            (@Rep.reidx _ qq21 _ y _ qq40 qq43) :); have qq141 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq140) _ (@Transfer.Prog.models_push _ _ _ qq17 _ s _ _ (@Transfer.Prog.models_push _ _ _ _ _ v _ _ qq47
            (@Rep.reidx _ _ _ v qq36 qq37 qq43)) qq46) :); have qq142 := (@Transfer.Prog.models_push qq43.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
            (fun ρ => Assign ρ.1.2) (firings qq50) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq21 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) qq21 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) qq50) y) (rack v s) (fun (i : ShelfModel.Sample) => @Sigma.mk
            ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (@Sigma.mk ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C)))
            (⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq33.run (qq35.run (qq43.run i)))))⟩) (@Slab.pi (Catalog.Slot (Catalog.tokens (qq2 (qq14.run (qq18.run (qq33.run (qq35.run (qq43.run i)))))).C)) (Catalog.Sym (Catalog.tokens (qq2 (qq14.run
            (qq18.run (qq33.run (qq35.run (qq43.run i)))))).C)) (FiniteEnum.Seq (qq15 (qq18.run (qq33.run (qq35.run (qq43.run i)))))) (Fintype.ofFinite (FiniteEnum.Seq (qq15 (qq18.run (qq33.run (qq35.run (qq43.run i))))))) (tray (qq36
            (qq43.run i)) (qq15 (qq18.run (qq33.run (qq35.run (qq43.run i)))))))) (qq19 (qq33.run (qq35.run (qq43.run i))))) (fun i => racked (qq36 (qq43.run i)) (qq15 (qq18.run (qq33.run (qq35.run (qq43.run i)))))) qq94 qq141 :);
            have qq211 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => qq36 (qq43.run i)) qq48 (@Rep.reidx _ _ _ v qq36 qq37 qq43) :); have qq212 := (Transfer.Prog.models_push _ (fun ρ => Slab
            (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq21 _ y _ (fun i => qq19 (qq33.run (qq35.run (qq43.run i)))) qq211 (Rep.reidx qq40 qq43) :); have qq213 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2)
            (firings y) _ q _ qq44 qq212 qq45 :); have qq214 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq210) _ qq213 :); have qq215 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links y qq50) _ f _
            (fun i => AddMonoidHom.pi fun i_1 => qq44 i (DFunLike.coe (emb (qq15 (qq18.run (qq33.run (qq35.run (qq43.run i)))))) i_1)) qq142 qq214 :); have qq216 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.pre._proof_1 z qq50 y
            (rack v s) f) _ qq215 :); have qq217 := (@Transfer.Prog.models_push qq43.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.2)
            (firings y) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq21 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset
            (Alphabet.Key (letters ρ.2))) qq17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) qq4 Transfer.Prog.empty z.f) s) y) (Firing.pre (rack v s) f) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq14.run (qq18.run (qq33.run (qq35.run
            (qq43.run i)))))⟩, qq15 (qq18.run (qq33.run (qq35.run (qq43.run i))))⟩, qq19 (qq33.run (qq35.run (qq43.run i)))⟩) (fun i => Assign.pre (racked (qq36 (qq43.run i)) (qq15 (qq18.run (qq33.run (qq35.run (qq43.run i))))))
            (AddMonoidHom.pi fun i_1 => qq44 i (DFunLike.coe (emb (qq15 (qq18.run (qq33.run (qq35.run (qq43.run i)))))) i_1))) qq49 qq216 :); have qq218 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.1.2)
            (firings y) _ q _ qq44 qq217 qq45 :); have qq219 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ j ∈ ρ.1.1.1.2, ρ.1.2 j = ρ.2 j) _ _ qq218 :); have qq222 := (fun (qq220 : ShelfModel.Sample) => @qqq0 _ _ (qq19 (qq33.run (qq35.run
            (qq43.run qq220)))) (qq34 (qq35.run (qq43.run qq220))) (qq36 (qq43.run qq220)) (qq44 qq220) :); have qq223 := (Transfer.finish (Firing.Agree s (Firing.pre (rack v s) f) q) _ qq219 qq222 :);
            (Transfer.doneBase qq43.stage _ qq223 :) :); (Transfer.discharge _ _ (firings y) _ _ qq42 qq224 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ qq4 _ z.f _ (Rep.reidx (Rep.reidx qq3 qq14) qq18) qq33))) qq226 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteIdx qq11 s)) _ (Transfer.tr_fact
            (IsHFinite qq30) _ qq32) qq228 :) :); (Transfer.discharge _ _ qq21 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ z.f _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx qq1 qq4 _ z.f qq2 qq3 qq14))) qq230 :) :); (Transfer.discharge _ _ qq17 _ _ qq13 qq232 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Frame) qq233 :)
          exact Transfer.doneClose _ _ qq235); clear v s free_rack h this t m y q hq f; intro capture s y capture v q)
      intro j p
      obtain ⟨i,rfl⟩ := hits s p
      unfold Assign.pre
      rw [racked_at]
      rfl
