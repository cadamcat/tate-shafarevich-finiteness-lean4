-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Direct.Spec

/-!
# Containment from masks

Coefficient-wise support implies inclusions for a representation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Op Stage Obj OAI.NumberTheory.HeckeWeil.AR

variable {S : NSA.Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {p q : IPred S} {f : Op S K G}

lemma Op.mask_mul_eq_of_coeff (h : ∀ x y g, f.coeff x y g ≠ 0 → y ∈ p → x ∈ q) :
    mask q * (f * mask p) = f * mask p := by
  apply ext; intro x y g
  rw [coeff_mask_mul, coeff_mul_mask]
  split
  · rfl
  rename_i hx
  split
  · rename_i hy
    exact (not_imp_comm.mp (fun hn => h x y g hn hy) hx).symm
  rfl

variable {n : ℕˢ} [Fits S n] [NumberField K] {C : Stage} {V : C.Obj}
    {act : Op S K G → (V ⟶ₒ V)} (h : SpecAction n act)

include h

namespace SpecAction

omit [Fits S n] in
lemma mask_le (hp : ∀ x, x ∈ p → x ∈ q) :
    (act (mask p)).range ≤ (act (mask q)).range := by
  have e : mask p = mask q * (mask p : Op S K G) := by
    rw [mask_mul]
    congr 1
    (suffices qqq0 : ∀ {S : Type} {p q : S → Prop}, (∀ (x : S), p x → q x) → p = fun i => q i ∧ p i from (by
        set_option backward.isDefEq.respectTransparency false in
        have qq63 := fun (qq38 : ShelfModel.Stage) => have qq61 := (fun (qq39 : ShelfModel.Sample → Type) (qq40 : Rep qq38 S qq39) => have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ qq39
          (@Transfer.Prog.models_empty qq38) qq40 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq41 (@Transfer.tr_std qq38 Type Prop) :);
          have qq43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq42 :); have qq60 := (fun (qq44 : Reidx qq38) (qq45 : (i : ShelfModel.Sample) → qq39 (qq44.run i) → Prop) (qq46 : Rep qq44.stage q qq45) =>
          have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => qq39 (qq44.run i)) (@Transfer.Prog.models_empty qq44.stage) (Rep.reidx qq40 qq44) :); have qq48 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq47 (@Transfer.tr_std qq44.stage Type Prop) :); have qq49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq48 :); have qq59 := (fun
          (qq50 : Reidx qq44.stage) (qq51 : (i : ShelfModel.Sample) → qq39 (qq44.run (qq50.run i)) → Prop) (qq52 : Rep qq50.stage p qq51) => have qq53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i =>
          qq39 (qq44.run (qq50.run i))) (@Transfer.Prog.models_empty qq50.stage) (Rep.reidx (Rep.reidx qq40 qq44) qq50) :); have qq54 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ q _ (fun i => qq45 (qq50.run i)) qq53
          (Rep.reidx qq46 qq50) :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ p _ qq51 qq54 qq52 :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
          (fun i => Prop) qq53 (@Transfer.tr_std qq50.stage Type Prop) :); have qq57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq56 :); have qq58 := (@Transfer.Prog.fits qq50.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred S)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) q) p) (IPred S) (fun i => ⟨⟨⟨PUnit.unit, qq39 (qq44.run
          (qq50.run i))⟩, qq45 (qq50.run i)⟩, qq51 i⟩) qq55 qq57 :); (Transfer.doneBase qq50.stage _ qq58 :) :); (Transfer.discharge _ _ (IPred S) _ _ qq49 qq59 :) :); (Transfer.discharge _ _ (IPred S) _ _ qq43 qq60 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq38 (Type 1) Type) qq61 :)
        have qq78 := fun (qq1 : ShelfModel.Stage) => have qq76 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 S qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq4 (@Transfer.tr_std qq1 Type Prop) :);
          have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq75 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) → Prop) (qq9 : Rep qq7.stage p qq8) =>
          have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx qq3 qq7) :); have qq11 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq10 (@Transfer.tr_std qq7.stage Type Prop) :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq11 :); have qq74 := (fun
          (qq13 : Reidx qq7.stage) (qq14 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq13.run i)) → Prop) (qq15 : Rep qq13.stage q qq14) => have qq34 := (fun (qq16 : El S) (qq17 : Reidx qq13.stage) (qq18 : (i : ShelfModel.Sample) → qq2
          (qq7.run (qq13.run (qq17.run i)))) (qq19 : Rep qq17.stage qq16 qq18) => have qq20 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq7) qq13) qq17 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ S _ (fun i => qq2 (qq7.run (qq13.run (qq17.run i)))) (@Transfer.Prog.models_empty qq17.stage) qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed Prop) _ (fun i => Prop) qq21 (@Transfer.tr_std qq17.stage Type Prop) :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) _ p _ (fun i => qq8 (qq13.run (qq17.run i))) qq22 (Rep.reidx
          (Rep.reidx qq9 qq13) qq17) :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ qq16 _ qq18 qq23 qq19 :); have qq25 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) p qq16) _ qq24 :);
          have qq26 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval p qq16) _ (fun i => qq8 (qq13.run (qq17.run i)) (qq18 i)) (@Transfer.Prog.models_empty qq17.stage) qq25 :); have qq27 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.2) _ _ qq26 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) _ q _ (fun i => qq14 (qq17.run i)) qq22 (Rep.reidx qq15 qq17) :); have qq29 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) S _ qq16 _ qq18 qq28 qq19 :); have qq30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) q qq16) _ qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _
          (ieval q qq16) _ (fun i => qq14 (qq17.run i) (qq18 i)) (@Transfer.Prog.models_empty qq17.stage) qq30 :); have qq32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq31 :); (Transfer.tr_arrow (qq16 ∈ p)
          (qq16 ∈ q) _ _ qq27 qq32 :) :); have qq35 := (Transfer.tr_all _ _ (fun x => x ∈ p → x ∈ q) (fun i x => qq8 (qq13.run i) x → qq14 i x) (Rep.reidx (Rep.reidx qq3 qq7) qq13) qq34 :); have qq73 := (fun (qq36 : Reidx qq13.stage)
          (qq37 : ∀ (i : ShelfModel.Sample) (x : qq2 (qq7.run (qq13.run (qq36.run i)))), qq8 (qq13.run (qq36.run i)) x → qq14 (qq36.run i) x) => have qq64 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq7) qq13) qq36 :);
          have qq65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => qq2 (qq7.run (qq13.run (qq36.run i)))) (@Transfer.Prog.models_empty qq36.stage) qq64 :); have qq66 := (Transfer.Prog.models_push _
          (fun ρ => ρ.2 → Prop) (IPred S) _ q _ (fun i => qq14 (qq36.run i)) qq65 (Rep.reidx qq15 qq36) :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ p _ (fun i => qq8 (qq13.run (qq36.run i))) qq66
          (Rep.reidx (Rep.reidx qq9 qq13) qq36) :); have qq68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq63) _ qq67 :); have qq69 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx (Rep.reidx qq9 qq13) qq36) qq68 :);
          have qq71 := (fun (qq70 : ShelfModel.Sample) => qqq0 (qq37 qq70) :); (Transfer.doneBase qq36.stage _ (Transfer.finish _ _ qq69 qq71) :) :); (Transfer.dischargeProof _ _ _ hp _ qq35 qq73 :) :); (Transfer.discharge _ _
          (IPred S) _ _ qq12 qq74 :) :); (Transfer.discharge _ _ (IPred S) _ _ qq6 qq75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq76 :)
        exact Transfer.doneClose _ _ qq78); rename_i qqc3 _ _ _; clear S qqc3 p q act h mask_le hp; intro S p q hp)
    exact funext fun _ => (propext (and_iff_right_of_imp (hp _))).symm
  rw [e, h.mul (rat_mask _) (rat_mask _), ← Hom.map_top, Hom.mul_map]
  exact Hom.map_le_range ..

lemma map_mask (hf : f.Rat n)
    (hp : ∀ x y g, f.coeff x y g ≠ 0 → y ∈ p → x ∈ q) :
    (act f).map (act (mask p)).range ≤ (act (mask q)).range := by
  rw [← Hom.map_top, ← Hom.mul_map, ← h.mul hf (rat_mask _),
    ← mask_mul_eq_of_coeff hp, h.mul (rat_mask _) (hf.mul (rat_mask _)), Hom.mul_map]
  exact Hom.map_le_range ..

variable [C.Full] {ι κ : Type} [Fintype ι] [Fintype κ]
    {b : S ⟶ᵢ fixed ι} {b' : S ⟶ᵢ fixed κ} {s : Set ι} {s' : Set κ}

lemma blocks_mask_le (hp : ∀ x : S, (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2) ∈ s) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) (fun ρ => (delta% (delta% ρ.1).2)) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty S) b) x)) → 
                                                 (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → κ)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2) ∈ s') (Transfer.Prog.push
                                                   ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → κ)) (fun ρ => (delta% (delta% ρ.1).2)) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → κ) (Arr S (fixed κ))
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b') x))) :
    (h.blocks b).mask s ≤ (h.blocks b').mask s' := by
  rw [blocks_mask, blocks_mask]
  apply h.mask_le
  (suffices q0 : ∀ {S : Type} {b : S → ι} {b' : S → κ}, (∀ (x : S), b x ∈ s → b' x ∈ s') → ∀ (x : S), (fun x => b x ∈ s) x → (fun x => b' x ∈ s') x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q35 := @blocks._proof_1 S ι b s
      let q36 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) (IPred S) q35
      have q46 := @blocks._proof_1 S κ b' s'
      let q47 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → κ)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s') (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → κ) (Arr S (fixed κ))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b') (IPred S) q46
      have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q4 (@Transfer.tr_std q1 Type ι) :); have q6 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q62 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ι) (q9 : Rep q7.stage b q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed κ) _ (fun i => κ) q10
        (@Transfer.tr_std q7.stage Type κ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q60 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → κ)
        (q15 : Rep q13.stage b' q14) => have q27 := (fun (q16 : El S) (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q17.run i)))) (q19 : Rep q17.stage q16 q18) => have q20 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q17) :); have q21 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ (fun i => q8 (q13.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q9 q13) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q16 _ q18 q21 q19 :);
        have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ s) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → κ) (Arr S (fixed κ)) _ b' _ (fun i => q14 (q17.run i)) q20 (Rep.reidx q15 q17) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q16 _ q18 q24 q19 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ s') _ _ q25 :); (Transfer.tr_arrow _ _ _ _ q23 q26 :) :);
        have q28 := (Transfer.tr_all _ _ (fun x => Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2 ∈ s) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2) S
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) x) → Transfer.Prog.readProp
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → κ)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2 ∈ s') (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → κ)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → κ)
        (Arr S (fixed κ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b') x)) (fun i x => q8 (q13.run i) x ∈ s → q14 i x ∈ s') (Rep.reidx (Rep.reidx q3 q7) q13) q27 :); have q59 := (fun
        (q29 : Reidx q13.stage) (q30 : ∀ (i : ShelfModel.Sample) (x : q2 (q7.run (q13.run (q29.run i)))), q8 (q13.run (q29.run i)) x ∈ s → q14 (q29.run i) x ∈ s') => have q55 := (fun (q31 : El S) (q32 : Reidx q29.stage)
        (q33 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q29.run (q32.run i))))) (q34 : Rep q32.stage q31 q33) => have q37 := (Transfer.Prog.rep_read _ _ _ _ _ q35 _ (@Transfer.Prog.models_push _ _ _ _ _ b _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q29) q32)) (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _
        (Rep.reidx q9 q13) q29) q32)) :); have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q29) q32 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run
        (q13.run (q29.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q39
        (@Transfer.tr_std q32.stage Type Prop) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) _ q36 _ (fun i x => q8 (q13.run (q29.run (q32.run i))) x ∈ s) q40 q37 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q31 _ q33 q41 q34 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) q36 q31) _ q42 :); have q44 := (Transfer.Prog.models_push _
        (fun ρ => Prop) (fixed Prop) _ (ieval q36 q31) _ (fun i => q8 (q13.run (q29.run (q32.run i))) (q33 i) ∈ s) (@Transfer.Prog.models_empty q32.stage) q43 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q44 :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ q46 _ (@Transfer.Prog.models_push _ _ _ _ _ b' _ _ q39 (@Rep.reidx _ _ _ b' _ (@Rep.reidx _ _ _ b' q14 q15 q29) q32)) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
        (Arr S (fixed Prop)) _ q47 _ (fun i x => q14 (q29.run (q32.run i)) x ∈ s') q40 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q31 _ q33 q49 q34 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 S (fixed Prop) q47 q31) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q47 q31) _ (fun i => q14 (q29.run (q32.run i)) (q33 i) ∈ s')
        (@Transfer.Prog.models_empty q32.stage) q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q52 :); (Transfer.tr_arrow (q31 ∈ q36) (q31 ∈ q47) _ _ q45 q53 :) :); have q56 := (Transfer.tr_all _ _ (fun x =>
        x ∈ q36 → x ∈ q47) (fun i x => q8 (q13.run (q29.run i)) x ∈ s → q14 (q29.run i) x ∈ s') (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q29) q55 :); have q58 := (Transfer.finish _ _ q56 (fun (q57 : ShelfModel.Sample) => q0
        (q30 q57)) :); (Transfer.doneBase q29.stage _ q58 :) :); (Transfer.dischargeProof _ _ _ hp _ q28 q59 :) :); (Transfer.discharge _ _ (Arr S (fixed κ)) _ _ q12 q60 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q6 q62 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q64 :)
      exact Transfer.doneClose _ _ q66); rename_i qc7 _ _ qc4 _ _ _ _; clear S qc7 qc4 act h b b' blocks_mask_le hp; intro S b b' hp)
  exact hp

lemma map_blocks_mask (hf : f.Rat n)
    (hp : ∀ x y g, f.coeff x y g ≠ 0 → (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2) ∈ s) (Transfer.Prog.push
       ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) (fun ρ => (delta% (delta% ρ.1).2)) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
       (GermKit.U.standard Type) Transfer.Prog.empty S) b) y)) → 
                                                    (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → κ)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2) ∈ s') (Transfer.Prog.push
                                                      ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → κ)) (fun ρ => (delta% (delta% ρ.1).2)) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → κ) (Arr S (fixed κ))
                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b') x))) :
    (act f).map ((h.blocks b).mask s) ≤ (h.blocks b').mask s' := by
  rw [blocks_mask, blocks_mask]
  apply h.map_mask hf
  (suffices q0 : ∀ {S : Type} {f : Matrix S S (MonoidAlgebra K G)} {b : S → ι} {b' : S → κ}, (∀ (x y : S) (g : G), ¬DFunLike.coe (f x y).coeff g = 0 → b y ∈ s → b' x ∈ s') → ∀ (x y : S) (g : G), ¬DFunLike.coe (f x y).coeff g = 0 → (fun x =>
     b x ∈ s) y → (fun x => b' x ∈ s') x from (by
      rename_i qi1 _ _ _ _ _ _
      set_option backward.isDefEq.respectTransparency false in
      have q80 := @blocks._proof_1 S ι b s
      let q81 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) (IPred S) q80
      have q90 := @blocks._proof_1 S κ b' s'
      let q91 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → κ)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s') (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → κ) (Arr S (fixed κ))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b') (IPred S) q90
      have q117 := fun (q1 : ShelfModel.Stage) => have q115 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q114 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage f q8) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _
        (fun i => ι) q10 (@Transfer.tr_std q7.stage Type ι) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q112 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run
        (q13.run i)) → ι) (q15 : Rep q13.stage b q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
        (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed κ) _ (fun i => κ) q16 (@Transfer.tr_std q13.stage Type κ) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q17 :); have q110 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q19.run i))) → κ) (q21 : Rep q19.stage b' q20) => have q55 := (fun (q22 : El S) (q23 : Reidx q19.stage)
        (q24 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q19.run (q23.run i))))) (q25 : Rep q23.stage q22 q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q19) q23 :); have q53 := (fun (q27 : El S)
        (q28 : Reidx q23.stage) (q29 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q19.run (q23.run (q28.run i)))))) (q30 : Rep q28.stage q27 q29) => have q35 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q8 q9 q13) q19) q23) q28 :); have q51 := (fun (q31 : Hy G) (q32 : Reidx q28.stage) (q33 : ShelfModel.Sample → G) (q34 : Rep q32.stage q31 q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q19.run (q23.run (q28.run (q32.run i))))))) (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ q26 q28) q32) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ f _ (fun i => q8 (q13.run (q19.run (q23.run (q28.run (q32.run i)))))) q36 (Rep.reidx q35 q32) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q22 _ (fun i => q24 (q28.run (q32.run i))) q37 (@Rep.reidx _ S _ q22 _ (@Rep.reidx _ S _ q22 q24 q25 q28) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) S _ q27 _ (fun i => q29 (q32.run i)) q38 (@Rep.reidx _ S _ q27 q29 q30 q32) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q31 _ q33 q39 q34 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
        (@coeff._proof_1 S K G qi1 f q22 q27 q31) _ q40 :); have q42 := (Transfer.tr_eq _ _ (coeff f q22 q27 q31) _ _ _ q41 (@Transfer.tr_std q32.stage K 0) :); have q43 := (Rep.reidx (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _
        (@Rep.reidx _ _ _ b q14 q15 q19) q23) q28) q32 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ (fun i => q14 (q19.run (q23.run (q28.run (q32.run i))))) q36 q43 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q27 _ (fun i => q29 (q32.run i)) q44 (@Rep.reidx _ S _ q27 q29 q30 q32) :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ s) _ _ q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → κ) (Arr S (fixed κ)) _ b' _ (fun i => q20 (q23.run (q28.run (q32.run i)))) q36 (@Rep.reidx _ _ _ b' _ (@Rep.reidx _ _ _ b' _ (@Rep.reidx _ _ _ b' q20 q21 q23) q28) q32) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q22 _ (fun i => q24 (q28.run (q32.run i))) q47 (@Rep.reidx _ S _ q22 _ (@Rep.reidx _ S _ q22 q24 q25 q28) q32) :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ρ.2 ∈ s') _ _ q48 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q42) (Transfer.tr_arrow _ _ _ _ q46 q49) :) :); (Transfer.tr_all _ _ (fun g => coeff f q22 q27 g ≠ 0 → Transfer.Prog.readProp
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2 ∈ s) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι)
        (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) q27) → Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → κ)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2 ∈ s')
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → κ)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → κ) (Arr S (fixed κ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) b') q22)) (fun i g => ¬DFunLike.coe (q8 (q13.run (q19.run (q23.run (q28.run i)))) (q24 (q28.run i)) (q29 i)).coeff g = 0 → q14 (q19.run (q23.run (q28.run i))) (q29 i) ∈ s → q20
        (q23.run (q28.run i)) (q24 (q28.run i)) ∈ s') (@Transfer.tr_std q28.stage Type G) q51 :) :); (Transfer.tr_all _ _ (fun y => ∀ (g : Hy G), coeff f q22 y g ≠ 0 → Transfer.Prog.readProp
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2 ∈ s) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι)
        (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) y) → Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → κ)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2 ∈ s')
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → κ)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → κ) (Arr S (fixed κ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) b') q22)) (fun i y => ∀ (g : G), ¬DFunLike.coe (q8 (q13.run (q19.run (q23.run i))) (q24 i) y).coeff g = 0 → q14 (q19.run (q23.run i)) y ∈ s → q20 (q23.run i)
        (q24 i) ∈ s') q26 q53 :) :); have q56 := (Transfer.tr_all _ _ (fun x => ∀ (y : El S) (g : Hy G), coeff f x y g ≠ 0 → Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2 ∈ s)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) b) y) → Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → κ)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2 ∈ s') (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → κ))
        (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → κ) (Arr S (fixed κ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b') x)) (fun i x => ∀ (y : q2
        (q7.run (q13.run (q19.run i)))) (g : G), ¬DFunLike.coe (q8 (q13.run (q19.run i)) x y).coeff g = 0 → q14 (q19.run i) y ∈ s → q20 i x ∈ s') (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q19) q55 :); have q109 := (fun
        (q57 : Reidx q19.stage) (q58 : ∀ (i : ShelfModel.Sample) (x y : q2 (q7.run (q13.run (q19.run (q57.run i))))) (g : G), ¬DFunLike.coe (q8 (q13.run (q19.run (q57.run i))) x y).coeff g = 0 → q14 (q19.run (q57.run i)) y ∈ s → q20
        (q57.run i) x ∈ s') => have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q19) q57 :); have q105 := (fun (q60 : El S) (q61 : Reidx q57.stage) (q62 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q19.run (q57.run
        (q61.run i)))))) (q63 : Rep q61.stage q60 q62) => have q73 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q8 q9 q13) q19) q57) q61 :); have q103 := (fun (q64 : El S) (q65 : Reidx q61.stage)
        (q66 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q19.run (q57.run (q61.run (q65.run i))))))) (q67 : Rep q65.stage q64 q66) => have q82 := (Rep.reidx (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _
        (@Rep.reidx _ _ _ b q14 q15 q19) q57) q61) q65 :); have q101 := (fun (q68 : Hy G) (q69 : Reidx q65.stage) (q70 : ShelfModel.Sample → G) (q71 : Rep q69.stage q68 q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q19.run (q57.run (q61.run (q65.run (q69.run i)))))))) (@Transfer.Prog.models_empty q69.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _
        (@Rep.reidx _ _ _ S _ q59 q61) q65) q69) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ f _ (fun i => q8 (q13.run (q19.run (q57.run (q61.run (q65.run (q69.run i))))))) q72
        (Rep.reidx (Rep.reidx q73 q65) q69) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q60 _ (fun i => q62 (q65.run (q69.run i))) q74 (@Rep.reidx _ S _ q60 _ (@Rep.reidx _ S _ q60 q62 q63 q65) q69) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q64 _ (fun i => q66 (q69.run i)) q75 (@Rep.reidx _ S _ q64 q66 q67 q69) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q68 _ q70 q76 q71 :);
        have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 f q60 q64 q68) _ q77 :); have q79 := (Transfer.tr_eq _ _ (coeff f q60 q64 q68) _ _ _ q78 (@Transfer.tr_std q69.stage K 0) :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ (fun i => q14 (q19.run (q57.run (q61.run (q65.run (q69.run i)))))) q72 (Rep.reidx q82 q69) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q72 (@Transfer.tr_std q69.stage Type Prop) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) _ q81 _ (fun i x => q14 (q19.run
        (q57.run (q61.run (q65.run (q69.run i))))) x ∈ s) q84 (Transfer.Prog.rep_read _ _ _ _ _ q80 _ q83) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q64 _ (fun i => q66 (q69.run i)) q85
        (@Rep.reidx _ S _ q64 q66 q67 q69) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) q81 q64) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q81 q64) _
        (fun i => q14 (q19.run (q57.run (q61.run (q65.run (q69.run i))))) (q66 (q69.run i)) ∈ s) (@Transfer.Prog.models_empty q69.stage) q87 :); have q89 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q88 :); have q92 := (Rep.reidx
        (@Rep.reidx _ _ _ b' _ (@Rep.reidx _ _ _ b' _ (@Rep.reidx _ _ _ b' q20 q21 q57) q61) q65) q69 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → κ) (Arr S (fixed κ)) _ b' _ (fun i => q20 (q57.run (q61.run (q65.run
        (q69.run i))))) q72 q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) _ q91 _ (fun i x => q20 (q57.run (q61.run (q65.run (q69.run i)))) x ∈ s') q84
        (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q93) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q60 _ (fun i => q62 (q65.run (q69.run i))) q94 (@Rep.reidx _ S _ q60 _ (@Rep.reidx _ S _ q60 q62 q63 q65) q69) :);
        have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) q91 q60) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q91 q60) _ (fun i => q20 (q57.run (q61.run (q65.run
        (q69.run i)))) (q62 (q65.run (q69.run i))) ∈ s') (@Transfer.Prog.models_empty q69.stage) q96 :); have q98 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q97 :); have q99 := (Transfer.tr_arrow (q64 ∈ q81)
        (q60 ∈ q91) _ _ q89 q98 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q79) q99 :) :); (Transfer.tr_all _ _ (fun g => coeff f q60 q64 g ≠ 0 → q64 ∈ q81 → q60 ∈ q91) (fun i g => ¬DFunLike.coe (q8 (q13.run (q19.run (q57.run
        (q61.run (q65.run i))))) (q62 (q65.run i)) (q66 i)).coeff g = 0 → q14 (q19.run (q57.run (q61.run (q65.run i)))) (q66 i) ∈ s → q20 (q57.run (q61.run (q65.run i))) (q62 (q65.run i)) ∈ s')
        (@Transfer.tr_std q65.stage Type G) q101 :) :); (Transfer.tr_all _ _ (fun y => ∀ (g : Hy G), coeff f q60 y g ≠ 0 → y ∈ q81 → q60 ∈ q91) (fun i y => ∀ (g : G), ¬DFunLike.coe (q8 (q13.run (q19.run (q57.run (q61.run i))))
        (q62 i) y).coeff g = 0 → q14 (q19.run (q57.run (q61.run i))) y ∈ s → q20 (q57.run (q61.run i)) (q62 i) ∈ s') (@Rep.reidx _ _ _ S _ q59 q61) q103 :) :); have q106 := (Transfer.tr_all _ _ (fun x => ∀ (y : El S)
        (g : Hy G), coeff f x y g ≠ 0 → y ∈ q81 → x ∈ q91) (fun i x => ∀ (y : q2 (q7.run (q13.run (q19.run (q57.run i))))) (g : G), ¬DFunLike.coe (q8 (q13.run (q19.run (q57.run i))) x y).coeff g = 0 → q14 (q19.run (q57.run i)) y ∈ s → q20
        (q57.run i) x ∈ s') q59 q105 :); have q108 := (Transfer.finish _ _ q106 (fun (q107 : ShelfModel.Sample) => q0 (q58 q107)) :); (Transfer.doneBase q57.stage _ q108 :) :); (Transfer.dischargeProof _ _ _ hp _ q56 q109 :) :);
        (Transfer.discharge _ _ (Arr S (fixed κ)) _ _ q18 q110 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q12 q112 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q114 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q115 :)
      exact Transfer.doneClose _ _ q117); rename_i qc6 _ _ qc4 _ _ _ _; clear S qc6 f qc4 act h b b' map_blocks_mask hf hp; intro S f b b' hp)
  exact hp

variable [FlagTheory.{1}] {a : ι → ℝ} {a' : κ → ℝ}

lemma flag_le_shift {c : ℝ} (hp : ∀ x : S, (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) × (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% ρ.1).1).2) → κ)) (fun ρ => a
  ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) ≤ a' ((delta% ρ.2) (delta% (delta% ρ.1).2)) + c) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) × (delta% (delta% ρ.1).2)) (fun ρ =>
  (delta% (delta% (delta% ρ.1).1).2) → κ) (Arr S (fixed κ)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) (fun ρ => (delta% (delta% ρ.1).2)) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
  (delta% ρ.2) → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) x) b'))) :
    (h.blocks b).flag a ≤ shift ((h.blocks b').flag a') c := by
  apply le_iff_cut.mpr
  intro r
  rw [cut_shift, Blocks.cut_flag, Blocks.cut_flag]
  apply h.blocks_mask_le
  (suffices q0 : ∀ {S : Type} {b : S → ι} {b' : S → κ}, (∀ (x : S), a (b x) ≤ a' (b' x) + c) → ∀ (x : S), b x ∈ {i | r ≤ a i} → b' x ∈ {i | r - c ≤ a' i} from (by
      set_option backward.isDefEq.respectTransparency false in
      have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q4 (@Transfer.tr_std q1 Type ι) :); have q6 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q48 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ι) (q9 : Rep q7.stage b q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed κ) _ (fun i => κ) q10
        (@Transfer.tr_std q7.stage Type κ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q46 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → κ)
        (q15 : Rep q13.stage b' q14) => have q25 := (fun (q16 : El S) (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q17.run i)))) (q19 : Rep q17.stage q16 q18) => have q20 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q17) :); have q21 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ (fun i => q8 (q13.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q9 q13) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q16 _ q18 q21 q19 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → κ) (Arr S (fixed κ)) _ b' _ (fun i => q14 (q17.run i)) q22 (Rep.reidx q15 q17) :); (Transfer.Prog.tr_readProp _ (fun ρ => a (ρ.1.1.2 ρ.1.2) ≤ a'
        (ρ.2 ρ.1.2) + c) _ _ q23 :) :); have q26 := (@Transfer.tr_all q13.stage S (fun i => q2 (q7.run (q13.run i))) (fun x => Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) × (ρ.1.1.2 → κ)) (fun ρ => a
        (ρ.1.1.2 ρ.1.2) ≤ a' (ρ.2 ρ.1.2) + c) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ => ρ.1.1.2 → κ) (Arr S (fixed κ)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ =>
        ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) x) b')) (fun i x => a (q8
        (q13.run i) x) ≤ a' (q14 i x) + c) (Rep.reidx (Rep.reidx q3 q7) q13) q25 :); have q45 := (fun (q27 : Reidx q13.stage) (q28 : ∀ (i : ShelfModel.Sample) (x : q2 (q7.run (q13.run (q27.run i)))), a (q8 (q13.run (q27.run i)) x) ≤ a' (q14
        (q27.run i) x) + c) => have q41 := (fun (q29 : El S) (q30 : Reidx q27.stage) (q31 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q27.run (q30.run i))))) (q32 : Rep q30.stage q29 q31) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q13) q27) q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q27.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q33 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ (fun i => q8 (q13.run (q27.run (q30.run i)))) q34 (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q27) q30) :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) S _ q29 _ q31 q35 q32 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ {i | r ≤ a i}) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → κ) (Arr S (fixed κ)) _ b' _ (fun i => q14
        (q27.run (q30.run i))) q34 (@Rep.reidx _ _ _ b' _ (@Rep.reidx _ _ _ b' q14 q15 q27) q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q29 _ q31 q38 q32 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ρ.2 ∈ {i | r - c ≤ a' i}) _ _ q39 :); (Transfer.tr_arrow _ _ _ _ q37 q40 :) :); have q42 := (Transfer.tr_all _ _ (fun x => Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ =>
        ρ.1.2 ρ.2 ∈ {i | r ≤ a i}) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) x) → Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → κ)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2 ∈ {i | r - c ≤ a' i}) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → κ)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → κ) (Arr S (fixed κ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) b') x)) (fun i x => q8 (q13.run (q27.run i)) x ∈ {i | r ≤ a i} → q14 (q27.run i) x ∈ {i | r - c ≤ a' i}) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q27) q41 :);
        have q44 := (Transfer.finish _ _ q42 (fun (q43 : ShelfModel.Sample) => q0 (q28 q43)) :); (Transfer.doneBase q27.stage _ q44 :) :); (Transfer.dischargeProof _ _ _ hp _ q26 q45 :) :); (Transfer.discharge _ _ (Arr S
        (fixed κ)) _ _ q12 q46 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q6 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
      exact Transfer.doneClose _ _ q52); rename_i qc8 _ _ qc5 _ _ _ _ _; clear S qc8 qc5 act h b b' flag_le_shift hp; intro S b b' hp)
  intro x hx
  exact sub_le_iff_le_add.mpr (le_trans hx (hp x))

lemma stable_flag (hf : f.Rat n)
    (hp : ∀ x y g, f.coeff x y g ≠ 0 → (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) × (delta% (delta% ρ.1).2)) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => a ((delta% (delta% (delta% ρ.1).1).2)
      (delta% (delta% ρ.1).2)) ≤ a ((delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) S
      (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) (fun ρ => (delta% (delta% ρ.1).2)) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ι) (Arr S (fixed ι))
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) y) x))) (r : ℝ) :
    (act f).Stable (cut ((h.blocks b).flag a) r) := by
  rw [Blocks.cut_flag]
  apply h.map_blocks_mask hf
  (suffices q0 : ∀ {S : Type} {f : Matrix S S (MonoidAlgebra K G)} {b : S → ι}, (∀ (x y : S) (g : G), ¬DFunLike.coe (f x y).coeff g = 0 → a (b y) ≤ a (b x)) → ∀ (x y : S) (g : G), ¬DFunLike.coe
     (f x y).coeff g = 0 → b y ∈ {i | r ≤ a i} → b x ∈ {i | r ≤ a i} from (by
      rename_i qi1 _ _ _ _ _ _
      set_option backward.isDefEq.respectTransparency false in
      have q91 := fun (q1 : ShelfModel.Stage) => have q89 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q88 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage f q8) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _
        (fun i => ι) q10 (@Transfer.tr_std q7.stage Type ι) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q86 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run
        (q13.run i)) → ι) (q15 : Rep q13.stage b q14) => have q45 := (fun (q16 : El S) (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q17.run i)))) (q19 : Rep q17.stage q16 q18) => have q43 := (fun
        (q20 : El S) (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q17.run (q21.run i))))) (q23 : Rep q21.stage q20 q22) => have q41 := (fun (q24 : Hy G) (q25 : Reidx q21.stage) (q26 : ShelfModel.Sample → G)
        (q27 : Rep q25.stage q24 q26) => have q28 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q8 q9 q13) q17) q21) q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q17.run (q21.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q13) q17) q21) q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ f _ (fun i => q8 (q13.run (q17.run (q21.run (q25.run i))))) q29 q28 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q16 _ (fun i => q18 (q21.run (q25.run i))) q30 (@Rep.reidx _ S _ q16 _ (@Rep.reidx _ S _ q16 q18 q19 q21) q25) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) S _ q20 _ (fun i => q22 (q25.run i)) q31 (@Rep.reidx _ S _ q20 q22 q23 q25) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q24 _ q26 q32 q27 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
        (@coeff._proof_1 S K G qi1 f q16 q20 q24) _ q33 :); have q35 := (Transfer.tr_eq _ _ (coeff f q16 q20 q24) _ _ _ q34 (@Transfer.tr_std q25.stage K 0) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S
        (fixed ι)) _ b _ (fun i => q14 (q17.run (q21.run (q25.run i)))) q29 (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b q14 q15 q17) q21) q25) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q20 _
        (fun i => q22 (q25.run i)) q36 (@Rep.reidx _ S _ q20 q22 q23 q25) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q16 _ (fun i => q18 (q21.run (q25.run i))) q37 (@Rep.reidx _ S _ q16 _
        (@Rep.reidx _ S _ q16 q18 q19 q21) q25) :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => a (ρ.1.1.2 ρ.1.2) ≤ a (ρ.1.1.2 ρ.2)) _ _ q38 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q35) q39 :) :); (Transfer.tr_all _ _
        (fun g => coeff f q16 q20 g ≠ 0 → Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) × ρ.1.1.2) (fun ρ => a (ρ.1.1.2 ρ.1.2) ≤ a (ρ.1.1.2 ρ.2)) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ => ρ.1.1.2) S (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S
        (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) q20) q16)) (fun i g => ¬DFunLike.coe (q8 (q13.run (q17.run (q21.run i))) (q18 (q21.run i)) (q22 i)).coeff g = 0 → a (q14
        (q17.run (q21.run i)) (q22 i)) ≤ a (q14 (q17.run (q21.run i)) (q18 (q21.run i)))) (@Transfer.tr_std q21.stage Type G) q41 :) :); (Transfer.tr_all _ _ (fun y => ∀ (g : Hy G), coeff f q16 y g ≠ 0 → Transfer.Prog.readProp
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) × ρ.1.1.2) (fun ρ => a (ρ.1.1.2 ρ.1.2) ≤ a (ρ.1.1.2 ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ => ρ.1.1.2) S
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) b) y) q16)) (fun i y => ∀ (g : G), ¬DFunLike.coe (q8 (q13.run (q17.run i)) (q18 i) y).coeff g = 0 → a (q14 (q17.run i) y) ≤ a (q14 (q17.run i) (q18 i))) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q13) q17) q43 :) :); have q46 := (Transfer.tr_all _ _ (fun x => ∀ (y : El S) (g : Hy G), coeff f x y g ≠ 0 → Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) × ρ.1.1.2) (fun ρ =>
        a (ρ.1.1.2 ρ.1.2) ≤ a (ρ.1.1.2 ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ => ρ.1.1.2) S (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2) S
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) y) x)) (fun i x => ∀ (y : q2 (q7.run (q13.run i)))
        (g : G), ¬DFunLike.coe (q8 (q13.run i) x y).coeff g = 0 → a (q14 i y) ≤ a (q14 i x)) (Rep.reidx (Rep.reidx q3 q7) q13) q45 :); have q85 := (fun (q47 : Reidx q13.stage) (q48 : ∀ (i : ShelfModel.Sample) (x y : q2 (q7.run (q13.run
        (q47.run i)))) (g : G), ¬DFunLike.coe (q8 (q13.run (q47.run i)) x y).coeff g = 0 → a (q14 (q47.run i) y) ≤ a (q14 (q47.run i) x)) => have q81 := (fun (q49 : El S) (q50 : Reidx q47.stage) (q51 : (i : ShelfModel.Sample) → q2 (q7.run
        (q13.run (q47.run (q50.run i))))) (q52 : Rep q50.stage q49 q51) => have q53 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q47) q50 :); have q79 := (fun (q54 : El S) (q55 : Reidx q50.stage)
        (q56 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q47.run (q50.run (q55.run i)))))) (q57 : Rep q55.stage q54 q56) => have q62 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q8 q9 q13) q47) q50) q55 :); have q77 := (fun (q58 : Hy G) (q59 : Reidx q55.stage) (q60 : ShelfModel.Sample → G) (q61 : Rep q59.stage q58 q60) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q47.run (q50.run (q55.run (q59.run i))))))) (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ q53 q55) q59) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ f _ (fun i => q8 (q13.run (q47.run (q50.run (q55.run (q59.run i)))))) q63 (Rep.reidx q62 q59) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q49 _ (fun i => q51 (q55.run (q59.run i))) q64 (@Rep.reidx _ S _ q49 _ (@Rep.reidx _ S _ q49 q51 q52 q55) q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) S _ q54 _ (fun i => q56 (q59.run i)) q65 (@Rep.reidx _ S _ q54 q56 q57 q59) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q58 _ q60 q66 q61 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
        (@coeff._proof_1 S K G qi1 f q49 q54 q58) _ q67 :); have q69 := (Transfer.tr_eq _ _ (coeff f q49 q54 q58) _ _ _ q68 (@Transfer.tr_std q59.stage K 0) :); have q70 := (Rep.reidx (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _
        (@Rep.reidx _ _ _ b q14 q15 q47) q50) q55) q59 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ (fun i => q14 (q47.run (q50.run (q55.run (q59.run i))))) q63 q70 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q54 _ (fun i => q56 (q59.run i)) q71 (@Rep.reidx _ S _ q54 q56 q57 q59) :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ {i | r ≤ a i}) _ _ q72 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q49 _ (fun i => q51 (q55.run (q59.run i))) q71 (@Rep.reidx _ S _ q49 _ (@Rep.reidx _ S _ q49 q51 q52 q55) q59) :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ρ.2 ∈ {i | r ≤ a i}) _ _ q74 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q69) (Transfer.tr_arrow _ _ _ _ q73 q75) :) :); (Transfer.tr_all _ _ (fun g => coeff f q49 q54 g ≠ 0 → Transfer.Prog.readProp
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2 ∈ {i | r ≤ a i}) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) q54) → Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ =>
        ρ.1.2 ρ.2 ∈ {i | r ≤ a i}) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) q49)) (fun i g => ¬DFunLike.coe (q8 (q13.run (q47.run (q50.run (q55.run i)))) (q51 (q55.run i)) (q56 i)).coeff g = 0 → q14 (q47.run (q50.run (q55.run i)))
        (q56 i) ∈ {i | r ≤ a i} → q14 (q47.run (q50.run (q55.run i))) (q51 (q55.run i)) ∈ {i | r ≤ a i}) (@Transfer.tr_std q55.stage Type G) q77 :) :); (Transfer.tr_all _ _ (fun y =>
        ∀ (g : Hy G), coeff f q49 y g ≠ 0 → Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2 ∈ {i | r ≤ a i}) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ =>
        ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) y) → Transfer.Prog.readProp
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2 ∈ {i | r ≤ a i}) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) q49)) (fun i y => ∀ (g : G), ¬DFunLike.coe (q8 (q13.run (q47.run (q50.run i))) (q51 i) y).coeff g = 0 → q14
        (q47.run (q50.run i)) y ∈ {i | r ≤ a i} → q14 (q47.run (q50.run i)) (q51 i) ∈ {i | r ≤ a i}) q53 q79 :) :); have q82 := (Transfer.tr_all _ _ (fun x => ∀ (y : El S) (g : Hy G), coeff f x y g ≠ 0 → Transfer.Prog.readProp
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2 ∈ {i | r ≤ a i}) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) y) → Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × ρ.1.2) (fun ρ =>
        ρ.1.2 ρ.2 ∈ {i | r ≤ a i}) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) x)) (fun i x => ∀ (y : q2 (q7.run (q13.run (q47.run i)))) (g : G), ¬DFunLike.coe (q8 (q13.run (q47.run i)) x y).coeff g = 0 → q14 (q47.run i) y ∈ {i | r ≤ a i} → q14
        (q47.run i) x ∈ {i | r ≤ a i}) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q47) q81 :); have q84 := (Transfer.finish _ _ q82 (fun (q83 : ShelfModel.Sample) => q0 (q48 q83)) :); (Transfer.doneBase q47.stage _ q84 :) :);
        (Transfer.dischargeProof _ _ _ hp _ q46 q85 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q12 q86 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q88 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q89 :)
      exact Transfer.doneClose _ _ q91); rename_i qc6 _ _ qc4 _ _ _ _; clear S qc6 f qc4 act h b stable_flag hf hp; intro S f b hp)
  exact fun x y g he hy => le_trans hy (hp x y g he)

end SpecAction

omit h

lemma dist_le_of_shift {X : Type*} [Flags X] {x y : X} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ≤ shift y c) (hy : y ≤ shift x c) :
    dist x y ≤ √(rate X) * c := by
  have : x ⊔ y ≤ shift (x ⊓ y) c := by
    rw [shift_inf]
    exact sup_le (le_inf (le_shift _ hc) hx) (le_inf hy (le_shift _ hc))
  rw [← dist_inf_sup]
  refine (dist_mono_left (inf_le_left.trans le_sup_left) this).trans_eq ?_
  rw [dist_comm, dist_to_shift, abs_of_nonneg hc]

end OAI.NumberTheory.ShaFiniteness
