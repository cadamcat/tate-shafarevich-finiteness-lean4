-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Board

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

abbrev Run (V : C.Obj) := ℕˢ → Stream → Mask → World → V.Flag

/-- Small fee per update. -/
def fee (r : G.R) := r / G.res cols ^ 10

/-- Second midpoint program, starting on the padded flags. Combine by
adjoining the left or right block to a reading set, then taking an approximate
midpoint. Exact dependence constraints (on deck, only read S-columns of input;
stream uses only earlier draws). -/
structure Good (f : File) (X : Vertex → V.Flag) (r : G.R) (Y : Run V) : Prop where
  charge : Charge f X r
  legal : Legal Y
  unit : ∀ t w S z, (Y t w S z).Within 0 1
  reads : ∀ t w S x x' y,
    (∀ r i, (i ∈ deck → i ∈ S) → x r i = x' r i) →
      Y t w S (ipair x y) = Y t w S (ipair x' y)
  start : ∀ w S z, Y 0 w S z = X (pad S z)
  wipe : ∀ t w, Y t (wipe t w) = Y t w
  step : ∀ t < rounds, ∀ w S z,
    (Y (t+1) w S z).d ((Y t w (S ∪ left t (peek t w)) z).mid
      (Y t w (S ∪ rhs t (peek t w)) z)) ≤ fee r

def blank (S : Mask) (z : World) :=
  ipair (mask (S ∪ oppSet deck) (ifst z)) (isnd z)
theorem legal_blank : Legal blank := by unfold blank; exact fun I => plot_fun (α := fun i => NSA.Obj.El Mask) (β := fun i x => NSA.Obj.El World → NSA.Obj.El (Tape Col Row ×ᵢ Vertex)) fun J r x a => plot_fun (α := fun i => NSA.Obj.El World)
                                          (β := fun i x => NSA.Obj.El (Tape Col Row ×ᵢ Vertex)) fun J_1 r x_1 a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2)
                                          (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2)
  (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tape Col Row)) Vertex) J_1)
  (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.2) × (ρ.1.1.2 → ρ.1.2 → Bool)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Bool) (fun ρ r i => ite (Membership.mem (γ := Finset ρ.1.1.2) ρ.1.2 i)
  (h := Finset.decidableMem (_h := fun a b => Classical.propDecidable (a = b)) i ρ.1.2) (ρ.2 r i) false) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.2) (fun ρ => ρ.1.1.2 → ρ.1.2 → Bool)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty Row) Col) J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => Union.union (self := @Finset.instUnion _ fun a b =>
  Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El Mask) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal
  (α := fun i => NSA.Obj.El Mask) ‹Plot (α := fun i => NSA.Obj.El Mask) (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto
  (oppSet deck) J_1)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tape Col Row)) Vertex) J_1) ‹Plot (α := fun i =>
  NSA.Obj.El World) (S := internalSpace Dyn) x_1›))))) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Vertex) Vertex) J_1) ‹Plot (α := fun i => NSA.Obj.El World) (S := internalSpace Dyn) x_1›)))

theorem blank_sq (S z) : blank S (blank S z) = blank S z := by
  unfold blank; (suffices q0 : ∀ (capture : ℕ), ∀ (x4 : ℕ), ∀ (x5 : ℕ), ∀ (x6 : Finset (Fin x5)), ∀ (x7 : Finset (Fin x5)), ∀ (x8 : Finite
                   (Fin x5)), ∀ (x9 : (Fin capture × Fin x4 → Fin x5 → Bool) × (Fin capture × Fin x4 → Fin x5 → Bool)), @Eq ((Fin capture × Fin x4 → Fin x5 → Bool) × (Fin capture × Fin x4 → Fin x5 → Bool)) (@Prod.mk
                   (Fin capture × Fin x4 → Fin x5 → Bool) (Fin capture × Fin x4 → Fin x5 → Bool) (fun (r : Fin capture × Fin x4) => fun (i : Fin x5) => @ite Bool (@Membership.mem (Fin x5) (Finset (Fin x5)) _ (@Union.union (Finset (Fin x5))
                   (@Finset.instUnion (Fin x5) (fun a b => Classical.propDecidable (a = b))) x6 (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin x5⟩, x7⟩, x8⟩))) i) (@Finset.decidableMem (Fin x5) (fun a b => Classical.propDecidable
                   (a = b)) i (@Union.union (Finset (Fin x5)) (@Finset.instUnion (Fin x5) (fun a b => Classical.propDecidable (a = b))) x6 (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin x5⟩, x7⟩, x8⟩)))) (@Prod.fst
                   (Fin capture × Fin x4 → Fin x5 → Bool) (Fin capture × Fin x4 → Fin x5 → Bool) (@Prod.mk (Fin capture × Fin x4 → Fin x5 → Bool) (Fin capture × Fin x4 → Fin x5 → Bool) (fun (x12 : Fin capture × Fin x4) => fun
                   (x13 : Fin x5) => @ite Bool (@Membership.mem (Fin x5) (Finset (Fin x5)) _ (@Union.union (Finset (Fin x5)) (@Finset.instUnion (Fin x5) (fun a b => Classical.propDecidable (a = b))) x6 (Set.Finite.toFinset (oppSet._proof_1
                   ⟨⟨⟨PUnit.unit, Fin x5⟩, x7⟩, x8⟩))) x13) (@Finset.decidableMem (Fin x5) (fun a b => Classical.propDecidable (a = b)) x13 (@Union.union (Finset (Fin x5)) (@Finset.instUnion (Fin x5) (fun a b => Classical.propDecidable
                   (a = b))) x6 (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin x5⟩, x7⟩, x8⟩)))) (x9.1 x12 x13) false) x9.2) r i) false) ((fun r i => if i ∈ x6 ∪ Set.Finite.toFinset (oppSet._proof_1
                   ⟨⟨⟨PUnit.unit, Fin x5⟩, x7⟩, x8⟩) then x9.1 r i else false, x9.2).2)) (@Prod.mk (Fin capture × Fin x4 → Fin x5 → Bool) (Fin capture × Fin x4 → Fin x5 → Bool) (fun (r : Fin capture × Fin x4) => fun (i : Fin x5) =>
                   @ite Bool (@Membership.mem (Fin x5) (Finset (Fin x5)) _ (@Union.union (Finset (Fin x5)) (@Finset.instUnion (Fin x5) (fun a b => Classical.propDecidable (a = b))) x6 (Set.Finite.toFinset (oppSet._proof_1
                   ⟨⟨⟨PUnit.unit, Fin x5⟩, x7⟩, x8⟩))) i) (@Finset.decidableMem (Fin x5) (fun a b => Classical.propDecidable (a = b)) i (@Union.union (Finset (Fin x5)) (@Finset.instUnion (Fin x5) (fun a b => Classical.propDecidable
                   (a = b))) x6 (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin x5⟩, x7⟩, x8⟩)))) (x9.1 r i) false) x9.2) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q8 := GermKit.U.standard Type
                    let q46 := Tape Col Row
                    have q47 := instHFiniteHFin cols
                    let q48 := S ∪ oppSet deck
                    let q49 := mask q48 (ifst z)
                    let q50 := ipair q49 (isnd z)
                    let q51 := ifst q50
                    let q52 := mask q48 q51
                    let q53 := isnd q50
                    have q68 := @HFinset.instUnionEl._proof_1 Col S (oppSet deck)
                    have q109 := fun (q1 : ShelfModel.Stage) => have q107 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 chunks q2) => have q105 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 height q4) => have q103 := (fun
                      (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 cols q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _
                      (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      Finset ρ.2) _ _ q11 :); have q102 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Finset (Fin (q6 (q13.run i)))) (q15 : Rep q13.stage S q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                      Type) q8 _ Col _ (fun i => Fin (q6 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                      (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q6 q7 q13))) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q16 :); have q101 := (fun (q18 : Reidx q13.stage)
                      (q19 : (i : ShelfModel.Sample) → Finset (Fin (q6 (q13.run (q18.run i))))) (q20 : Rep q18.stage deck q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6 (q13.run (q18.run i)))
                      (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q7 q13) q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                      Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q23 :); have q99 := (fun
                      (q25 : Reidx q18.stage) (q26 : ∀ (i : ShelfModel.Sample), Finite (Fin (q6 (q13.run (q18.run (q25.run i)))))) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2 (q13.run (q18.run
                      (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q18) q25) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :);
                      have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin (q2 (q13.run (q18.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q28 :); have q30 := (Transfer.Prog.models_push _
                      (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q13.run (q18.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q18) q25) :); have q31 := (Transfer.Prog.rep_readType _
                      (fun ρ => Fin ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run (q18.run (q25.run i))))) q29 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q2 (q13.run (q18.run (q25.run i)))) × Fin (q4 (q13.run (q18.run (q25.run i)))))
                      (@Transfer.Prog.models_empty q25.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q18.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage)
                      (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q7 q13) q18) q25))) :);
                      have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q35 (@Transfer.tr_std q25.stage Type Bool) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :);
                      have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Col) _ (fun i => Fin (q6 (q13.run (q18.run (q25.run i)))) → Bool) q34 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      ρ.1.2 → ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run (q18.run (q25.run i)))) × Fin (q4 (q13.run (q18.run (q25.run i)))) → Fin (q6 (q13.run (q18.run
                      (q25.run i)))) → Bool) (@Transfer.Prog.models_empty q25.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run (q18.run (q25.run i)))) × Fin (q4 (q13.run
                      (q18.run (q25.run i)))) → Fin (q6 (q13.run (q18.run (q25.run i)))) → Bool) q40 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q41 :); have q98 := (fun (q43 : Reidx q25.stage)
                      (q44 : (i : ShelfModel.Sample) → (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) × (Fin (q2 (q13.run
                      (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool)) (q45 : Rep q43.stage z q44) =>
                      have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin (q2 (q13.run (q18.run (q25.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q18) q25) q43))) :); have q55 := (Transfer.Prog.models_push _
                      (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run (q18.run (q25.run (q43.run i)))))) q54 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                      (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q18) q25) q43))) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q55 :);
                      have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))))
                      (@Transfer.Prog.models_empty q43.stage) q56 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q18) q25) q43 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6
                      (q13.run (q18.run (q25.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                      Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q61
                      (@Transfer.tr_std q43.stage Type Bool) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Col) _ (fun i => Fin (q6
                      (q13.run (q18.run (q25.run (q43.run i))))) → Bool) q57 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q46 _ (fun i =>
                      Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) (@Transfer.Prog.models_empty q43.stage) q65 :);
                      have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run
                      (q25.run (q43.run i))))) → Bool) q66 q65 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Col) _ S _ (fun i => q14 (q18.run (q25.run (q43.run i)))) q61 (@Rep.reidx _ _ _ S _
                      (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S q14 q15 q18) q25) q43) :); have q71 := (fun (q70 : ShelfModel.Sample) => q26 (q43.run q70) :); have q72 := (@Transfer.Prog.models_assumeProof q43.stage
                      ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                      Type) q8 Transfer.Prog.empty Col) deck) q47 (fun i => ⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩) q71 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q61
                      (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q19 q20 q25) q43)) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@oppSet._proof_2 _ q47 deck) _ q72 :); have q74 := (@Transfer.Prog.models_push q43.stage
                      ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (HFinset Col) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                      Type) q8 Transfer.Prog.empty Col) S) (oppSet deck) (fun i => ⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q14 (q18.run (q25.run (q43.run i)))⟩) (fun i => Set.Finite.toFinset (oppSet._proof_1
                      ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩)) q69 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6
                      (q13.run (q18.run (q25.run (q43.run i)))))) q57 q60 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Col) _ q48 _ (fun (i : ShelfModel.Sample) => @Union.union (Finset (Fin (q6 (q13.run
                      (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset
                      (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩))) q75 (Transfer.Prog.rep_read _ _ _ _ _ q68 _ q74) :);
                      have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q46 Vertex z) _ (@Transfer.Prog.models_push _ _ _ _ _ z _ q44 q67 q45) :); have q78 := (@Transfer.Prog.models_push q43.stage
                      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.2) (fun ρ => ρ.1.1.2 → ρ.1.2 → Bool) q46 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push
                      ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Row) Col) q48) (ifst z) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type)
                      (fun ρ => Finset ρ.2) (⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i)))))⟩, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩) (@Union.union (Finset
                      (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i))))
                      (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩)))) (fun i => (q44 i).1) q76 q77 :);
                      have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 Col Row q48 (ifst z)) _ q78 :); have q80 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q46
                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q46) Vertex) q49 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q25.run
                      (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run
                      (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩) (fun (i : ShelfModel.Sample) => fun (r : Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run
                      (q43.run i)))))) => fun (x84 : Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) => @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (Finset (Fin (q6 (q13.run (q18.run (q25.run
                      (q43.run i))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14
                      (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩))) x84) (@Finset.decidableMem (Fin
                      (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b)) x84 (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run
                      (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run
                      (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩)))) ((q44 i).1 r x84) false) q67 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Vertex Vertex z) _
                      (@Transfer.Prog.models_push _ _ _ _ _ z _ q44 (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q8 _ _ _ _ (@Transfer.Prog.models_empty q43.stage) q65) q65) q45) :);
                      have q82 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Vertex (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q46
                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q46) Vertex) q49) (isnd z) (fun (i : ShelfModel.Sample) => @Sigma.mk
                      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run
                      (q43.run i))))) → Bool⟩, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩) (fun (r : Fin (q2 (q13.run
                      (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i)))))) => fun (x86 : Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) => @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run
                      (q25.run (q43.run i)))))) (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run
                      (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run
                      (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩))) x86) (@Finset.decidableMem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b)) x86 (@Union.union (Finset
                      (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i))))
                      (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩)))) ((q44 i).1 r x86) false)) (fun i => (q44 i).2) q80 q81 :);
                      have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q46 Vertex q49 (isnd z)) _ q82 :); have q84 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                      (ProdObj q46 Vertex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q46) Vertex) q50 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q13.run
                      (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run
                      (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩) (fun (i : ShelfModel.Sample) => @Prod.mk (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run
                      (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run
                      (q25.run (q43.run i))))) → Bool) (fun (r : Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i)))))) => fun (x88 : Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) =>
                      @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run
                      (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1
                      ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩))) x88) (@Finset.decidableMem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b =>
                      Classical.propDecidable (a = b)) x88 (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b =>
                      Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26
                      (q43.run i)⟩)))) ((q44 i).1 r x88) false) ((q44 i).2)) q67 q83 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q46 Vertex q50) _ q84 :); have q86 := (@Transfer.Prog.models_push q43.stage
                      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.2) (fun ρ => ρ.1.1.2 → ρ.1.2 → Bool) q46 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push
                      ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Row) Col) q48) q51 (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type)
                      (fun ρ => Finset ρ.2) (⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i)))))⟩, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩) (@Union.union (Finset
                      (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i))))
                      (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩)))) (fun (i : ShelfModel.Sample) => @Prod.fst (Fin (q2 (q13.run
                      (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run
                      (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) (@Prod.mk (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin
                      (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run
                      (q43.run i))))) → Bool) (fun (r : Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i)))))) => fun (x90 : Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) => @ite Bool
                      (@Membership.mem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))))
                      (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6
                      (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩))) x90) (@Finset.decidableMem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable
                      (a = b)) x90 (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14
                      (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩)))) ((q44 i).1 r x90) false)
                      ((q44 i).2))) q76 q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 Col Row q48 q51) _ q86 :); have q88 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                      ρ.1.2) q46 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q46) Vertex) q52 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run
                      (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run
                      (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩) (fun (i : ShelfModel.Sample) => fun (r : Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run
                      (q43.run i)))))) => fun (x92 : Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) => @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (Finset (Fin (q6 (q13.run (q18.run (q25.run
                      (q43.run i))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14
                      (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩))) x92) (@Finset.decidableMem (Fin
                      (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b)) x92 (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run
                      (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run
                      (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩)))) (@Prod.fst (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run
                      (q25.run (q43.run i))))) → Bool) (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) (@Prod.mk (Fin (q2
                      (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4
                      (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) (fun (x93 : Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run
                      (q43.run i)))))) => fun (x94 : Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) => @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (Finset (Fin (q6 (q13.run (q18.run (q25.run
                      (q43.run i))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14
                      (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩))) x94) (@Finset.decidableMem (Fin
                      (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b)) x94 (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run
                      (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run
                      (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩)))) ((q44 i).1 x93 x94) false) ((q44 i).2)) r x92) false) q67 q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Vertex Vertex q50) _
                      (@Transfer.Prog.models_push _ _ _ _ _ q50 _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q8 _ _ _ _ (@Transfer.Prog.models_empty q43.stage) q65) q65) q83) :);
                      have q90 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Vertex (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q46
                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q46) Vertex) q52) q53 (fun (i : ShelfModel.Sample) => @Sigma.mk
                      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run
                      (q43.run i))))) → Bool⟩, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩) (fun (r : Fin (q2 (q13.run
                      (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i)))))) => fun (x94 : Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) => @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run
                      (q25.run (q43.run i)))))) (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run
                      (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run
                      (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩))) x94) (@Finset.decidableMem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b)) x94 (@Union.union (Finset
                      (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i))))
                      (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩)))) (@Prod.fst (Fin (q2 (q13.run (q18.run (q25.run
                      (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run
                      (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) (@Prod.mk (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run
                      (q18.run (q25.run (q43.run i))))) → Bool) (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) (fun
                      (x95 : Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i)))))) => fun (x96 : Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) => @ite Bool (@Membership.mem (Fin (q6
                      (q13.run (q18.run (q25.run (q43.run i)))))) (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6
                      (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run
                      (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩))) x96) (@Finset.decidableMem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b)) x96 (@Union.union (Finset
                      (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i))))
                      (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩)))) ((q44 i).1 x95 x96) false) ((q44 i).2)) r x94) false))
                      (fun i => (fun r i_1 => if i_1 ∈ q14 (q18.run (q25.run (q43.run i))) ∪ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26
                      (q43.run i)⟩) then (q44 i).1 r i_1 else false, (q44 i).2).2) q88 q89 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q46 Vertex q52 q53) _ q90 :); have q92 := (Transfer.tr_eq _ _
                      (ipair q52 q53) q50 _ _ q91 q83 :); have q96 : (∀ (q93 : ShelfModel.Sample), @Eq ((Fin (q2 (q13.run (q18.run (q25.run (q43.run q93))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run q93))))) → Fin (q6 (q13.run (q18.run
                                                            (q25.run (q43.run q93))))) → Bool) × (Fin (q2 (q13.run (q18.run (q25.run (q43.run q93))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run q93))))) → Fin (q6 (q13.run (q18.run
                                                            (q25.run (q43.run q93))))) → Bool)) (@Prod.mk (Fin (q2 (q13.run (q18.run (q25.run (q43.run q93))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run q93))))) → Fin (q6 (q13.run
                                                            (q18.run (q25.run (q43.run q93))))) → Bool) (Fin (q2 (q13.run (q18.run (q25.run (q43.run q93))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run q93))))) → Fin (q6 (q13.run (q18.run
                                                            (q25.run (q43.run q93))))) → Bool) (fun (r : Fin (q2 (q13.run (q18.run (q25.run (q43.run q93))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run q93)))))) => fun (i : Fin (q6
                                                            (q13.run (q18.run (q25.run (q43.run q93)))))) => @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))) (Finset (Fin (q6 (q13.run (q18.run (q25.run
                                                            (q43.run q93))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93))))))
                                                            (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run q93)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run
                                                            (q43.run q93)))))⟩, q19 (q25.run (q43.run q93))⟩, q26 (q43.run q93)⟩))) i) (@Finset.decidableMem (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))) (fun a b =>
                                                            Classical.propDecidable (a = b)) i (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run
                                                            (q43.run q93)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run q93)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run
                                                            (q18.run (q25.run (q43.run q93)))))⟩, q19 (q25.run (q43.run q93))⟩, q26 (q43.run q93)⟩)))) (@Prod.fst (Fin (q2 (q13.run (q18.run (q25.run (q43.run q93))))) × Fin (q4 (q13.run
                                                            (q18.run (q25.run (q43.run q93))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run q93))))) → Bool) (Fin (q2 (q13.run (q18.run (q25.run (q43.run q93))))) × Fin (q4 (q13.run (q18.run
                                                            (q25.run (q43.run q93))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run q93))))) → Bool) (@Prod.mk (Fin (q2 (q13.run (q18.run (q25.run (q43.run q93))))) × Fin (q4 (q13.run
                                                            (q18.run (q25.run (q43.run q93))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run q93))))) → Bool) (Fin (q2 (q13.run (q18.run (q25.run (q43.run q93))))) × Fin (q4 (q13.run (q18.run
                                                            (q25.run (q43.run q93))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run q93))))) → Bool) (fun (x98 : Fin (q2 (q13.run (q18.run (q25.run (q43.run q93))))) × Fin (q4 (q13.run
                                                            (q18.run (q25.run (q43.run q93)))))) => fun (x99 : Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))) => @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run (q25.run
                                                            (q43.run q93)))))) (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))))
                                                            (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run q93)))) (Set.Finite.toFinset
                                                            (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))⟩, q19 (q25.run (q43.run q93))⟩, q26 (q43.run q93)⟩))) x99) (@Finset.decidableMem (Fin (q6
                                                            (q13.run (q18.run (q25.run (q43.run q93)))))) (fun a b => Classical.propDecidable (a = b)) x99 (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))))
                                                            (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run q93)))) (Set.Finite.toFinset
                                                            (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))⟩, q19 (q25.run (q43.run q93))⟩, q26 (q43.run q93)⟩)))) ((q44 q93).1 x98 x99) false)
                                                            ((q44 q93).2)) r i) false) ((fun r i => if i ∈ q14 (q18.run (q25.run (q43.run q93))) ∪ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run
                                                            (q43.run q93)))))⟩, q19 (q25.run (q43.run q93))⟩, q26 (q43.run q93)⟩) then (q44 q93).1 r i else false, (q44 q93).2).2)) (@Prod.mk (Fin (q2 (q13.run (q18.run (q25.run
                                                            (q43.run q93))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run q93))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run q93))))) → Bool) (Fin (q2 (q13.run (q18.run (q25.run
                                                            (q43.run q93))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run q93))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run q93))))) → Bool) (fun (r : Fin (q2 (q13.run (q18.run (q25.run
                                                            (q43.run q93))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run q93)))))) => fun (i : Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))) => @ite Bool (@Membership.mem (Fin (q6
                                                            (q13.run (q18.run (q25.run (q43.run q93)))))) (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run
                                                            (q43.run q93))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run q93))))
                                                            (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))⟩, q19 (q25.run (q43.run q93))⟩, q26 (q43.run q93)⟩))) i)
                                                            (@Finset.decidableMem (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))) (fun a b => Classical.propDecidable (a = b)) i (@Union.union (Finset (Fin (q6 (q13.run (q18.run
                                                            (q25.run (q43.run q93))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run
                                                            (q43.run q93)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run q93)))))⟩, q19 (q25.run (q43.run q93))⟩, q26 (q43.run q93)⟩))))
                                                            ((q44 q93).1 r i) false) ((q44 q93).2))) := (fun (q93 : ShelfModel.Sample) => let q94 := (q18.run (q25.run (q43.run q93)) :); (q0 (q2 (q13.run q94)) (q4 (q13.run q94)) _ (q14 q94)
                      (q19 (q25.run (q43.run q93))) (q26 (q43.run q93)) (q44 q93) :) :); (Transfer.doneBase q43.stage _ (Transfer.finish _ _ q92 q96) :) :); (Transfer.discharge _ _ World _ _ q42 q98 :) :); (Transfer.dischargeProof _ _ _ (id
                      (instHFiniteHFin cols)) _ (Transfer.tr_fact (IsHFinite Col) _ q24) q99 :) :); (Transfer.discharge _ _ Mask _ _ q17 q101 :) :); (Transfer.discharge _ _ Mask _ _ q12 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _
                      (@Transfer.tr_std q1 Type ℕ) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q107 :)
                    exact Transfer.doneClose _ _ q109); clear S z; intro capture capture capture S capture capture z); ext <;> simp

theorem blank_join {S T} (m : ∀ i, i ∈ deck → i ∉ T) :
    blank (S ∪ T) = blank S := by
  have : S ∪ T ∪ oppSet deck = S ∪ oppSet deck := HFinset.ext (by
    intro i; simp; specialize m i; tauto)
  unfold blank; simp [this]

set_option maxRecDepth 100000 in
theorem play {f} {X : Vertex → V.Flag} {r} (h : Charge f X r) (go : Gossip V) :
    ∃ Y, Good f X r Y := by
  have hn : rounds ≤ iterCap := by unfold iterCap; (set_option backward.isDefEq.respectTransparency false in
                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                    let q5 := Tropic.Step.one q4
                                                    have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                    let q8 := Q 509999999
                                                    let q9 := Slack 700000000
                                                    let q10 := Slack 680000000
                                                    let q11 : (Hy ℝ) := hnatCast Current.base
                                                    let q12 := q11 ^ 50
                                                    have q13 := Tropic.spot_intro q4 ({ base := 307, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8)
                                                                                          fun h => q9)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q9) fun h => q10) (Tropic.fork q4 6 (fun h => q11) fun h => q12)) }) 2
                                                      (Tropic.Step.cost q4 q8) 307 rfl rfl
                                                    let q14 := Tropic.Step.two q4
                                                    have q15 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q14 q8) q9)
                                                    have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                    let q18 := Tropic.Step.zero q4
                                                    have q20 := fun (q17 : Tropic.Good q4 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 q18 q8) (@And.left _ _ (@Q_large _))
                                                      (Tropic.Step.of_zero q4 q8 true q17)
                                                    have q21 := Tropic.Mag.weak _ _ _ q14 _ _ (@Tropic.spot_intro q4 _ 1 q8 307 rfl rfl) _ _ q13 (Tropic.Step.cost_lb q4 q8) q20 (@Tropic.Mag.leftMark q4 _ q14 q8
                                                      (Tropic.Mag.leftMark _ _ _ _ q15))
                                                    have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q13 q16) _ q21
                                                    have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q5 307 rfl rfl))) _ q22
                                                    have q24 := Tropic.spot_intro q4 ({ base := 307, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8)
                                                                                          fun h => q9)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q9) fun h => q10) (Tropic.fork q4 6 (fun h => q11) fun h =>
                                                      q12)) }) 0 q5 307 rfl rfl
                                                    have q25 := Tropic.spot_intro q4 ({ base := 307, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8)
                                                                                          fun h => q9)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q9) fun h => q10) (Tropic.fork q4 6 (fun h => q11) fun h =>
                                                      q12)) }) 1 q8 307 rfl rfl
                                                    have q26 := @Iff.mp _ (¬Tropic.Cmp q4 q14 q8 q5) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                    have q27 := Tropic.checked q4 ({ base := 307, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8)
                                                                                       fun h => q9)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q9) fun h => q10) (Tropic.fork q4 6 (fun h => q11) fun h => q12)) })
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 307 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 307 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 307 0))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 307 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 307 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 307 1))))))) 307 rfl rfl
                                                    have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q25 q26 q7 _ q23 q27
                                                    have q29 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q9 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                    have q32 := fun (q30 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q18 q9) (@And.left _ _ (@Slack_growth _))
                                                      (Tropic.Step.of_zero q4 q9 true q30)
                                                    have q33 := Tropic.spot_intro q4 ({ base := 307, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8)
                                                                                          fun h => q9)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q9) fun h => q10) (Tropic.fork q4 6 (fun h => q11) fun h =>
                                                      q12)) }) 3 q9 307 rfl rfl
                                                    have q34 := Tropic.spot_intro q4 ({ base := 307, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8)
                                                                                          fun h => q9)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q9) fun h => q10) (Tropic.fork q4 6 (fun h => q11) fun h => q12)) }) 4
                                                      (Tropic.Step.cost q4 q9) 307 rfl rfl
                                                    have q35 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                    have q36 := Tropic.Mag.weak _ _ _ q14 _ _ q33 _ _ q34 (Tropic.Step.cost_lb q4 q9) q32 q35
                                                    have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q9 _ (@Tropic.spot_intro q4 _ 4 _ 307 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q9 q15)) _ q36
                                                    have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q24)) _ q37
                                                    have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (@Tropic.spot_intro q4 _ 3 q9 307 rfl rfl) q29 q7 _ q38 (@Tropic.checked q4 _ _ 307 rfl rfl)
                                                    have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩)
                                                      (⟨1, 0, 0⟩) rfl
                                                    let q42 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                    have q43 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q42
                                                    have q44 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q41 q43
                                                    have q45 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q11 q9) (Tropic.X.NF.atom q4 q11) (Tropic.X.NF.atom q4 q9) q44
                                                    have q46 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q11 q9) base_cast)
                                                    have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩)
                                                      (⟨0, 1, 0⟩) rfl
                                                    have q49 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩)
                                                      (⟨1, 0, 0⟩) rfl
                                                    have q50 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q9 (nat_lit 1)
                                                      (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                    have q51 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q49 q50
                                                    have q55 := fun (q40 : ¬Tropic.Cmp q4 q14 q9 q11) => have q47 := (Tropic.X.D.small q4 true q9 true q11 q42 (Tropic.X.NF.atom q4 q11) q40 :); have q52 := (Tropic.X.D.plus _ _ _ _ _ _
                                                      (Tropic.X.D.negate _ _ _ _ _ q47 q48) (Tropic.X.D.good _ _ q9 _ _ _ q45 q46) q51 :); have q53 := (Tropic.X.D.doneNeg _ _ _ _ _ q52 (Tropic.X.NF.atom q4 q9) q41 :);
                                                      (@Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q18 q9) (@And.left _ _ (@Slack_growth _)) q53 :)
                                                    have q56 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q32
                                                    have q57 := Tropic.spot_intro q4 ({ base := 307, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8)
                                                                                          fun h => q9)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q9) fun h => q10) (Tropic.fork q4 6 (fun h => q11) fun h =>
                                                      q12)) }) 6 q11 307 rfl rfl
                                                    have q58 := Tropic.spot_intro q4 ({ base := 307, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8)
                                                                                          fun h => q9)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q9) fun h => q10) (Tropic.fork q4 6 (fun h => q11) fun h =>
                                                      q12)) }) 7 q12 307 rfl rfl
                                                    have q59 := Tropic.Mag.ofPow _ _ _ _ q57 _ _ q58 _ (@Eq.refl (Hy ℝ) q12) q56
                                                    have q60 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 q14 q8) q9) _ q59
                                                    have q61 := Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.times q4 _ _ _ (@Tropic.Mag.marked q4 _ _ q9 _ q34 (@Tropic.Mag.rightMark q4 _ _ q9 q15)) 50)
                                                    have q62 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q24)) _ q61
                                                    have q67 := Tropic.Op.subRow q4 (hnatCast rounds) (hnatCast (SlackN 680000000))
                                                    have q68 := Tropic.X.NF.atom q4 (hnatCast (SlackN 680000000))
                                                    have q69 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast (SlackN 680000000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                      (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q70 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast rounds)
                                                      (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                    have q71 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q69 q70
                                                    have q72 := Tropic.X.NF.sub _ _ _ _ _ _ _ q67 (Tropic.X.NF.atom q4 (hnatCast rounds)) q68 q71
                                                    have q74 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                                    have q75 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q11 _ _ _ 1 1 q74
                                                    have q76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                                                    have q77 := Tropic.X.NF.powDouble _ q42 1 _ _ (Tropic.X.NF.powFirst q4 q42) q76
                                                    have q78 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q11 _ _ _ 2 1 q74
                                                    have q79 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
                                                    have q80 := Tropic.X.NF.powStep q4 q42 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ)
                                                      (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ)
                                                      (Tropic.X.NF.setup q4)))) q77 q79
                                                    have q81 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q11 _ _ _ 3 3 q74
                                                    have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
                                                    have q83 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q11 _ _ _ 6 6 q74
                                                    have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
                                                    have q85 := Tropic.X.NF.powDouble _ q42 6 _ _ (Tropic.X.NF.powDouble _ q42 3 _ _ q80 q82) q84
                                                    have q86 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q11 _ _ _ 12 12 q74
                                                    have q87 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                                                    have q88 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q11 _ _ _ 24 1 q74
                                                    have q89 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                                                    let q90 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 24) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                    let q91 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 25) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                    have q92 := Tropic.X.NF.powStep q4 q42 24 q90 q91 (Tropic.X.NF.powDouble _ q42 12 _ _ q85 q87) q89
                                                    have q93 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q11 _ _ _ 25 25 q74
                                                    have q94 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
                                                    let q95 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                    have q96 := Tropic.X.NF.powEnd q4 q11 q12 50 q42 q95 rfl (Tropic.X.NF.atom q4 q11) (Tropic.X.NF.powDouble _ q42 25 _ _ q92 q94)
                                                    have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩)
                                                      (⟨0, 1, 0⟩) rfl
                                                    have q99 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast
                                                      (SlackN 680000000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                      (Tropic.X.NF.setup q4) q11 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                    have q100 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                      (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                      (Tropic.X.NF.setup q4) (hnatCast (SlackN 680000000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩)
                                                      (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast rounds) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                    have q101 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q99 q100
                                                    have q103 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩)
                                                      (⟨1, 0, 0⟩) rfl
                                                    have q104 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q103 q70
                                                    have q105 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (hnatCast rounds) q12) (Tropic.X.NF.atom q4 (hnatCast rounds)) q96 q104
                                                    have q106 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q12) rounds_cast)
                                                    have q107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast rounds) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                      (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q108 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                                    have q109 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q103 q107 q108
                                                    have q110 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q105 q106) q109
                                                    have q111 := Tropic.Op.subRow q4 (hnatCast (SlackN 680000000)) q10
                                                    have q112 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩)
                                                      (⟨1, 0, 0⟩) rfl
                                                    have q113 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast
                                                      (SlackN 680000000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                    have q114 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q112 q113
                                                    have q115 := Tropic.X.NF.sub _ _ _ _ _ _ _ q111 q68 (Tropic.X.NF.atom q4 q10) q114
                                                    have q116 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q10) (@SlackN_cast _))
                                                    have q117 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q95 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast
                                                      (SlackN 680000000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                    have q118 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast rounds)
                                                      (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1)
                                                      (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                    have q119 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q95 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                      (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast (SlackN 680000000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4)
                                                      (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast rounds) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                      (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
                                                    have q120 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q117 q118 q119
                                                    have q121 := Tropic.X.D.plus _ _ _ _ _ _ q110 (Tropic.X.D.good _ _ q10 _ _ _ q115 q116) q120
                                                    have q122 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q103 q69 q108
                                                    have q123 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1)
                                                      (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                    have q124 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q107 q123
                                                    have q125 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q122 q124 q123
                                                    have q129 := @Nat.le_of_ble_eq_true (Nat.succ 680000000) 700000000 rfl
                                                    have q130 := @Iff.mp _ (¬Tropic.Cmp q4 q9 q10 q5) (@Iff.refl _) (Slack_gap q129)
                                                    have q133 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q11 q9) base_cast)
                                                    have q134 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q48 q41 q108
                                                    have q135 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q45 q133) q134
                                                    have q136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩)
                                                      (⟨0, 1, 0⟩) rfl
                                                    have q138 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1)
                                                      (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                    have q139 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q41 q138
                                                    have q144 := fun (q132 : ¬Tropic.Cmp q4 q14 q11 q9) => have q137 := (Tropic.X.D.small q4 true q11 true q9 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                      (Hy ℝ) (Tropic.X.NF.setup q4) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q9) q132 :); have q140 := (Tropic.X.D.plus _ _ _ _ _ _
                                                      (Tropic.X.D.negate _ _ _ _ _ q137 q136) q135 q139 :); have q141 := (Tropic.X.D.doneNeg _ _ _ _ _ q140 (Tropic.X.NF.atom q4 q11) q49 :); have q142 := (Tropic.Step.sign_zero q4 q11
                                                      (Cash.NSARules.nat_nonneg (SlackN 700000000)) q141 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q32 q142 :)
                                                    have q145 := Tropic.Mag.weak _ _ _ _ _ _ q57 _ _ q33 (Classical.byContradiction q144) q56 q35
                                                    have q148 := Tropic.spot_intro q4 ({ base := 307, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8)
                                                                                           fun h => q9)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q9) fun h => q10) (Tropic.fork q4 6 (fun h => q11) fun h =>
                                                      q12)) }) 5 q10 307 rfl rfl
                                                    have q149 := Tropic.checked q4 ({ base := 307, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8)
                                                                                        fun h => q9)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q9) fun h => q10) (Tropic.fork q4 6 (fun h => q11) fun h => q12)) })
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 307 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 307 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 307 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 307 6)) 50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 307 7)))) (Tropic.Pack.times
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 307 4))) 50))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 307 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 307 3)))) 50) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 307 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 307 5)))) (Tropic.Pack.times (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 307 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 307 6)))) 50))))) 307 rfl rfl
                                                    have q152 := fun (q1 : ¬rounds ≤ SlackN 680000000) => have q66 := (fun (q64 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (hnatCast rounds) (hnatCast (SlackN 680000000)))) => q1
                                                      (@Iff.mpr _ _ (@Tropic.X.Map.weak q4 _ _ _ _) (@Tropic.Step.sign_cover q4 _ q64)) :); have q73 := (Tropic.X.D.good _ _ q10 _ _ _ q72 (Classical.byContradiction q66) :); have q128 := (fun
                                                      (q63 : ¬Tropic.Cmp q4 q14 q10 q12) => have q97 := (Tropic.X.D.small q4 true q10 true q12 q95 q96 q63 :); have q102 := (Tropic.X.D.plus _ _ _ _ _ _ q73
                                                      (Tropic.X.D.negate _ _ _ _ _ q97 q98) q101 :); have q126 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q102 q121 q125) (Tropic.X.NF.atom q4 q10) q112 :); (@Iff.mp
                                                      (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 q18 q10) (@And.left _ _ (@Slack_growth _)) q126 :) :); have q131 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (@Tropic.spot_intro q4 _ 5 q10 307 rfl rfl) _ _ q58 (Classical.byContradiction q128) (Tropic.Step.cmp_z _ _ _ _ q130) q35 :); have q146 := (Tropic.Mag.plus _ _ _ _ q131 _
                                                      (Tropic.Mag.times _ _ _ _ q145 50) :); have q147 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ _ _ q36 50) _ q146 :);
                                                      have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q148 q130 q7 _ (Tropic.Mag.plus _ _ _ _ q62 _ q147) q149 :); have q151 := (Tropic.Mag.joinOut _ _ _ _
                                                      (Tropic.Mag.joinOut _ _ _ _ q28 q39) q150 :); (Tropic.Mag.finish _ _ q151 :)
                                                    exact Classical.byContradiction q152)
  have lx : Legal X := h.lx
  have u := root_le_ledger.trans h.coarse
  have pf : 0 < fee r := by unfold fee; (set_option backward.isDefEq.respectTransparency false in
                                         let q2 : (Hy ℝ) := hnatCast cols
                                         let q3 := Scale.res G q2
                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                         let q7 := Tropic.Step.one q6
                                         let q9 := Slack 700000000
                                         let q10 := Tropic.Step.zero q6
                                         have q12 := fun (q8 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 q10 q9) (@And.left _ _ (@Slack_growth _))
                                           (Tropic.Step.of_zero q6 q9 true q8)
                                         have q13 := Tropic.Step.cmp_link q6 (Scale.v root) q9 q7 (@And.right _ _ (@SlackS_cmp _)) q12
                                         let q14 := Scale.R.val q3
                                         let q15 := q2 - q14
                                         let q16 := Tropic.Step.cost q6 (hnatCast Current.base)
                                         let q17 : (Hy ℝ) := hnatCast Current.base ^ 100
                                         let q18 := Tropic.Step.cost q6 (Scale.v root)
                                         have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q20 : (Tropic.Basis q6) := { base := 409, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => q16)) (Tropic.fork q6 4
                                                                            (Tropic.fork q6 3 (fun h => hnatCast Current.base) fun h => q17) (Tropic.fork q6 5 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q17))) (Tropic.fork q6 10
                                           (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (hnatCast Current.base) q9) fun h => q9) (Tropic.fork q6 9 (fun h => q18) fun h => Scale.v root)) (Tropic.fork q6 12
                                           (Tropic.fork q6 11 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v root)) (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 q9) fun h => q14))) }
                                         have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl)
                                         have q22 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q21)
                                         have q23 := Tropic.spot_intro q6 q20 3 (hnatCast Current.base) 409 rfl rfl
                                         let q25 := Tropic.Step.two q6
                                         have q27 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q9 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                         have q28 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ q21)
                                         have q33 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ q21
                                         have q35 := fun (q26 : Tropic.Cmp q6 q25 (Tropic.Step.cost q6 q9) q7) => have q29 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q6 q20 _ q25 _ _
                                           (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q7 _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) q26 (@Tropic.Step.cmp_link q6 q25 q9 _ (@Tropic.Step.cost_lb q6 q9) q12)
                                           (@Tropic.Mag.twoMark q6 _)) :); have q30 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) _ q29 (@Tropic.checked q6 q20 _ 409 rfl rfl) :);
                                           have q31 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q30 :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.weak q6 q20 _ q25 q9 _
                                           (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) (@Tropic.Step.cost_lb q6 q9) q12 (@Tropic.Mag.twoMark q6 _)) :);
                                           have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) q27 q13 _ (Tropic.Mag.plus _ _ _ _ q33 _ q32)
                                           (@Tropic.checked q6 q20 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :)
                                         have q36 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q21)
                                         have q39 := fun (q37 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                                         have q45 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 7 _ 409 rfl rfl) q9 _
                                           (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) _ _ q23 (@Tropic.Op.subRow q6 _ q9)))
                                         have q46 := Tropic.spot_intro q6 q20 7 (Tropic.Op.sub q6 (hnatCast Current.base) q9) 409 rfl rfl
                                         have q47 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) base_cast)
                                         have q50 := fun (q44 : ¬Tropic.Cmp q6 q25 q9 (hnatCast Current.base)) => have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 3)))
                                           (Tropic.Lin.ofSmall _ _ true _ true _ _ q23 q44) (Tropic.Pack.spot (Nat.pow 409 7)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q46 q47) :);
                                           (Tropic.Lin.finish q6 q20 true q9 true (Tropic.Pack.spot (Nat.pow 409 8)) (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 409 7)) (Tropic.Pack.spot (Nat.pow 409 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 409 3))) (Tropic.Pack.spot (Nat.pow 409 7)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q48) 0 (@Tropic.checked q6 q20 _ 409 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q10 q9) (@And.left _ _
                                           (@Slack_growth _))) :)
                                         have q51 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q12
                                         have q52 := Tropic.Mag.weak _ _ _ q25 _ _ q23 _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) (Tropic.Step.cost_lb q6 (hnatCast Current.base)) q51 (Tropic.Mag.rootMark q6 q25)
                                         have q53 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) _ _ q23 (Classical.byContradiction q50) q12 (Tropic.Mag.rootMark q6 q25)
                                         have q59 := fun (q24 : Tropic.Cmp q6 q25 q16 q7) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) q24 q39
                                           (Tropic.Mag.rootMark q6 q25) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q40)
                                           (@Tropic.checked q6 q20 _ 409 rfl rfl) :); have q42 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) q41 :); have q43 := (Tropic.Mag.plus _ _ _ _
                                           (@Tropic.Mag.weak q6 q20 q25 q25 _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q9 _ (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) (@Tropic.Step.cost_ub q6 q9 q35)
                                           (@Tropic.Step.cmp_link q6 q25 q9 _ (@Tropic.Step.cost_lb q6 q9) q12) (@Tropic.Mag.rootMark q6 q25)) _ q42 :); have q54 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q52 _ q53) :);
                                           have q55 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) _ q54 (@Tropic.checked q6 q20 _ 409 rfl rfl) :); have q56 := (Tropic.Mag.marked _ _ _ _ _
                                           (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q55 :); have q57 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q21) _ q56 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q35 q13 _ q57 (@Tropic.checked q6 q20 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
                                         have q60 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) _ _ q23 (Tropic.Step.cost_ub _ _ q59) q39 (Tropic.Mag.twoMark q6 (Scale.v G))
                                         have q61 := Tropic.spot_intro q6 q20 10 (Scale.v root) 409 rfl rfl
                                         have q63 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q20 _ (@Tropic.Lin.rscale q6 q20 _ _ (@Tropic.spot_intro q6 q20 11 _ 409 rfl rfl) q7 _
                                           (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 12 _ 409 rfl rfl) _ _ q61 _ _
                                           (@Tropic.spot_intro q6 q20 11 _ 409 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                         have q64 := Tropic.spot_intro q6 q20 12 (Tropic.Op.sub q6 2 (Scale.v root)) 409 rfl rfl
                                         have q65 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v root))) (Tropic.Op.leSub q6 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                                         have q68 := fun (q62 : ¬Tropic.Promo q6 true q7 (Scale.v root)) => have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 10)))
                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q61 q62) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 12))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q64 q65) :);
                                           (Tropic.Lin.finish q6 q20 true q7 true (Tropic.Pack.spot (Nat.pow 409 1)) (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                              (Tropic.Pack.spot (Nat.pow 409 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 12))
                                              (Tropic.Pack.spot (Nat.pow 409 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 10))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 409 12))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q66) 1 (@Tropic.checked q6 q20 _ 409 rfl rfl) (Tropic.Step.pos_one q6) :)
                                         have q69 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68)
                                         have q70 := Tropic.Mag.weak _ _ _ _ _ _ q61 _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) u (Tropic.Step.cmp_link _ q25 _ _ q69 q13) (Tropic.Mag.rootMark q6 (Scale.v G))
                                         have q74 := fun (q72 : Tropic.Good q6 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q72)
                                         have q83 := fun (q71 : Tropic.Cmp q6 q25 q18 q7) => have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 9 q18 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) q71 q74
                                           (Tropic.Mag.rootMark q6 q25) :); have q76 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 9 q18 409 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q75)
                                           (@Tropic.checked q6 q20 _ 409 rfl rfl) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) (@And.right _ _
                                           (@SlackS_cmp _)) q12 q76 :); have q78 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q20 q25 q25 _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q9 _ (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl)
                                           (@Tropic.Step.cost_ub q6 q9 q35) (@Tropic.Step.cmp_link q6 q25 q9 _ (@Tropic.Step.cost_lb q6 q9) q12) (Tropic.Mag.rootMark q6 q25)) _ q77 :); have q79 := (Tropic.Mag.forceMark _ _ _ _ _
                                           (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q78) (@Tropic.checked q6 q20 _ 409 rfl rfl) :); have q80 := (Tropic.Mag.marked _ _ _ _ _
                                           (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q79 :); have q81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q21) _ q80 :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q35 q13 _ q81 (@Tropic.checked q6 q20 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :)
                                         have q84 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q6 q20 9 q18 409 rfl rfl) _ _ q61 (Tropic.Step.cost_ub _ _ q83) q74 (Tropic.Mag.twoMark q6 (Scale.v G))
                                         have q85 := Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.plus _ _ _ _ q70 _ q84)
                                         have q86 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 9 q18 409 rfl rfl) _ q85 (@Tropic.checked q6 q20 _ 409 rfl rfl)
                                         have q87 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) (@And.right _ _ root_cmp) q51 q86
                                         have q88 := Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.plus _ _ _ _ q60 _ q87)
                                         have q89 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 409 rfl rfl) _ q88 (@Tropic.checked q6 q20 _ 409 rfl rfl)
                                         have q90 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) q89
                                         have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 409 rfl rfl))) _ (Tropic.Mag.times _ _ _ _ q90 100)
                                         have q94 := Tropic.spot_intro q6 q20 6 (Tropic.Op.sub q6 q2 q17) 409 rfl rfl
                                         have q95 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q17) cols_cast)
                                         have q100 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ q94 q17 _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) q2 _
                                           (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) (@Tropic.Op.subRow q6 q2 q17)))
                                         have q102 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q17) cols_cast)
                                         have q106 := fun (q104 : Tropic.Good q6 true true q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q12 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q17 99 rfl)
                                           (@Tropic.Step.sign_zero q6 q17 (@Tropic.Step.pow_even q6 _ q17 50 rfl) q104))
                                         have q108 := fun (q99 : ¬Tropic.Cmp q6 q25 q17 q2) => have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) q99 :); have q103 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))) q101 (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q94 q102) :);
                                           (Tropic.Lin.finish q6 q20 true q17 true (Tropic.Pack.spot (Nat.pow 409 4)) (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 409 5))) (Tropic.Pack.spot (Nat.pow 409 6)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q103) 0 (@Tropic.checked q6 q20 _ 409 rfl rfl) q106 :)
                                         have q111 := fun (q109 : Tropic.Good q6 false false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q12 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q17 99 rfl) q109)
                                         have q114 := fun (q98 : Tropic.Good q6 true true q2) => have q112 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast cols) q98 :);
                                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q111 q112 :)
                                         have q116 := fun (q92 : ¬Tropic.Cmp q6 q25 q2 q17) => have q93 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) q92 :); have q96 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4))) q93 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 6))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q94 q95) :); have q97 := (Tropic.Lin.plus _ _ _ _ _
                                           (@Tropic.Lin.ofZero q6 q20 _ q2 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 6 _ 409 rfl rfl) q17 _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) q2 _
                                           (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) (@Tropic.Op.subRow q6 q2 q17))) _ q96 :);
                                           (Tropic.Lin.finish q6 q20 true q2 true (Tropic.Pack.spot (Nat.pow 409 5)) (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 409 6)) (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 6))))) q97 0 (@Tropic.checked q6 q20 _ 409 rfl rfl) q114 :)
                                         have q117 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q111
                                         have q118 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) (Classical.byContradiction q116) q117 (Tropic.Mag.twoMark q6
                                           (Scale.v G))
                                         have q119 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofPow q6 q20 _ _ q23 q17 _ (@Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) 100 rfl q51)) _ q118
                                         have q120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q20 _ _ (@Tropic.Mag.weak q6 q20 _ q25 _ _ q23 q16 _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) (Tropic.Step.cost_lb q6
                                           (hnatCast Current.base)) q51 (Tropic.Mag.twoMark q6 (Scale.v G))) 100) _ q119
                                         have q122 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 409 rfl rfl) _ _
                                           (@Tropic.spot_intro q6 _ 5 q2 409 rfl rfl) q4 q13 _ (Tropic.Mag.plus _ _ _ _ q91 _ q120) (@Tropic.checked q6 q20 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q121 :)
                                         have q123 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q122)
                                         have q124 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q123
                                         have q126 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q20 0 q15 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 14 q14 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl)
                                           (Tropic.Op.subRow q6 q2 q14)
                                         have q127 := Tropic.Lin.rzPlus _ _ _ q126 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ q94 q17 _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) q2 _
                                           (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) (@Tropic.Op.subRow q6 q2 q17)))
                                         let q129 := q14 ^ 10
                                         let q130 := Tropic.Op.inv q6 q129
                                         have q133 := fun (q131 : Tropic.Good q6 false false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q6 true true (Scale.R.val r))
                                           (Tropic.Op.ltNot q6 q10 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos h)) (Tropic.Step.of_zero q6 (Scale.R.val r) true q131)
                                         have q136 := fun (q134 : ¬Tropic.Good q6 true false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q6 true true (Scale.R.val r))
                                           (Tropic.Op.ltNot q6 q10 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos h)) (Tropic.Step.sign_cover _ _ q134)
                                         let q137 := Scale.R.val r / Scale.R.val (q3 ^ 10)
                                         have q138 := Tropic.Step.prod_sign q6 (Scale.R.val r) q130 q137 (Tropic.Op.divRow q6 (Scale.R.val r) q129) false false (Classical.byContradiction q136) (@Iff.mpr _ _
                                           (@Tropic.Step.inv_good q6 q129 q130 rfl _ _) (@Tropic.Step.pow_even q6 q14 q129 5 rfl))
                                         have q154 := Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.times q6 q20 _ _ (@Tropic.Mag.scaleLB q6 q20 _ _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl)) 100) _
                                           (@Tropic.Mag.times q6 q20 _ _ q60 100))
                                         have q155 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) (Classical.byContradiction q108) q111 (Tropic.Mag.twoMark q6
                                           (Scale.v G))
                                         have q161 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))))) (Tropic.Pack.swap
                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))) 1))) 409 rfl rfl
                                         have q166 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 2)) 100) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 409 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 2)))) 100))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 3)) 100)
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4))))
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))))))) 409 rfl rfl
                                         have q168 := fun (q1 : (¬0 < r / q3 ^ 10 :)) => have q141 := (fun (q139 : ¬Tropic.Good q6 true true q137) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 q10 q137) q139)) :);
                                           have q142 := (Tropic.Step.sign_zero _ _ q138 (Classical.byContradiction q141) :); have q144 := (fun (q128 : ¬Tropic.Good q6 false false q130) => Tropic.Step.prod_nz q6 (Scale.R.val r) q130 q137
                                           (Tropic.Op.divRow q6 (Scale.R.val r) q129) q133 q128 q142 :); have q145 := (Iff.mp (@Tropic.Step.inv_good q6 _ _ rfl _ _) (Classical.byContradiction q144) :); have q146 := (@Iff.mp
                                           (Tropic.Good q6 false false q129) (Tropic.Good q6 false false q14) (@Tropic.Step.pow_zero_link q6 q14 _ 9 rfl) q145 :); have q147 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _
                                           (Tropic.spot_intro q6 q20 14 q14 409 rfl rfl) (Tropic.Step.of_zero q6 q14 true q146) :); have q148 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q127) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 409 14))) q147 :); have q152 := (fun (q125 : ¬Tropic.Promo q6 true q17 q15) => have q149 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                           (Tropic.spot_intro q6 q20 0 q15 409 rfl rfl) q125 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))) q149 (Tropic.Pack.spot (Nat.pow 409 6))
                                           (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q94 q102) :); (Tropic.Lin.finish q6 q20 true q17 true (Tropic.Pack.spot (Nat.pow 409 4)) (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 409 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 409 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))) (Tropic.Pack.spot (Nat.pow 409 6))))
                                           (Tropic.Lin.plus _ _ _ _ _ q148 _ q150) 0 (@Tropic.checked q6 q20 _ 409 rfl rfl) q106 :) :); have q153 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q152) :);
                                           have q157 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q6 q20 14 q14 409 rfl rfl) (Tropic.Step.of_zero q6 q14 true q146) :); have q163 := (fun (q156 : ¬Tropic.Cmp q6 q25 q2 q15) =>
                                           have q158 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 0 q15 409 rfl rfl) q156 :); have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 409 14))) q157 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))) q158 :); have q160 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q2 _ q126) _ q159 :);
                                           (Tropic.Lin.finish q6 q20 true q2 true (Tropic.Pack.spot (Nat.pow 409 5)) (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 409 0)) (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))))) q160 0 q161 q114 :) :); have q164 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) _ _
                                           (Tropic.spot_intro q6 q20 0 q15 409 rfl rfl) (Classical.byContradiction q163) q117 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q165 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _
                                           (@Tropic.Mag.negUnit q6 q20 _ (@Tropic.Mag.ofPow q6 q20 _ _ q23 q17 _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) 100 rfl q51))) _ (Tropic.Mag.plus _ _ _ _ q155 _ q164) :);
                                           have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q15 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) q124 (Tropic.Step.cmp_link _ q25 _ _ q153 q111) _
                                           (Tropic.Mag.plus _ _ _ _ q154 _ q165) q166 :); (Tropic.Mag.finish _ _ q167 :)
                                         exact Classical.byContradiction q168)
  obtain ⟨Z,lz,wz,z0,m,step⟩ := route (lm := by exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (fixed ℕ)) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                  (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El (Stream ×ᵢ Mask ×ᵢ World)) (a : Plot x_1) => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun
                                                  (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) => ρ.1.1.1.2 × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) => (ρ.1.2, ρ.2))
                                                  (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) => ρ.1.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Stream) (Mask ×ᵢ World)) J_1)
    (Transfer.Prog.plot_read { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 } (fun
    (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }) => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun
    (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }) (i : Fin ρ.1.1.1.1.2) => if ↑i < ρ.1.1.2 then ρ.1.2 i else Classical.choice (wipe._proof_1 ρ)) (Transfer.Prog.plot_assumeProof
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) => Nonempty ρ.1.1.2) (Transfer.Prog.plot_push
    ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin ρ.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ)
    (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty rounds) Pair) J_1) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) =>
    ρ.1.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty
    (Draw rounds Pair)) (Mask ×ᵢ World)) J_1) ‹Plot x_1›)))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) => ρ.1.1.1.2 × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Mask) World) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.1.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Mask) World) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Stream) (Mask ×ᵢ World)) J_1) ‹Plot x_1›))))) (Plot.app (Plot.app (legal_blank J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.1.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Mask) World) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.1.2) (fun
    (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) =>
      ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Stream) (Mask ×ᵢ World)) J_1) ‹Plot x_1›))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Mask) World) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Stream) (Mask ×ᵢ World)) J_1) ‹Plot x_1›)))))))))
    (la := by (set_option backward.isDefEq.respectTransparency false in
               let q6 := internalSpace Dyn
               let q10 := ProdObj Mask World
               let q11 := ProdObj Stream q10
               have q14 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
               have q17 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
               let q18 := GermKit.U.standard Type
               have q31 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
               exact fun (q1 : Probe) => have q64 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℕ)) (q5 : Plot q4) => have q62 := (fun (q7 : Probe) (q8 : NSA.Obj.El
                 (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q11) (q12 : Plot q9) => have q16 := (fun (q13 : NSA.Obj.El q7.obj) => @ipair._proof_1 Stream q10 (ifst (q9 q13)) (ipair (ifst (isnd (q9 q13)) ∪ left (q4
                 (ieval q8 q13)) (peek (q4 (ieval q8 q13)) (ifst (q9 q13)))) (isnd (isnd (q9 q13)))) :); have q19 := (@legal_auto _ _ _ q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q18
                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q18 Transfer.Prog.empty Stream) q10) q7 :); have q21 := (fun (q20 : NSA.Obj.El q7.obj) => @ifst._proof_1 Stream q10 (q9 q20) :);
                 have q22 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 (@Transfer.Prog.plot_push q7 _ _ _ _ q9 q19 q12) :); have q23 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ifst (q9 i)) q19 q22 :); have q26 := (fun
                 (q24 : NSA.Obj.El q7.obj) => @ipair._proof_1 Mask World (ifst (isnd (q9 q24)) ∪ left (q4 (ieval q8 q24)) (peek (q4 (ieval q8 q24)) (ifst (q9 q24)))) (isnd (isnd (q9 q24))) :); have q27 := (@legal_auto _ _ _ q17
                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q18 Transfer.Prog.empty Mask) World) q7 :); have q30 := (fun (q28 : NSA.Obj.El q7.obj) =>
                 @HFinset.instUnionEl._proof_1 Col (ifst (isnd (q9 q28))) (left (q4 (ieval q8 q28)) (peek (q4 (ieval q8 q28)) (ifst (q9 q28)))) :); have q32 := (@legal_auto _ _ _ q31 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                 Type) q18 Transfer.Prog.empty Col) q7 :); have q34 := (fun (q33 : NSA.Obj.El q7.obj) => @ifst._proof_1 Mask World (isnd (q9 q33)) :); have q36 := (fun (q35 : NSA.Obj.El q7.obj) => @isnd._proof_1 Stream q10 (q9 q35) :);
                 have q37 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 (@Transfer.Prog.plot_push q7 _ _ _ _ q9 q19 q12) :); have q38 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 × ρ.2) _ _ (fun i => isnd (q9 i)) q27 q37 :);
                 have q39 := (@Transfer.Prog.plot_push _ _ (fun ρ => Finset ρ.2) _ _ (fun i => ifst (isnd (q9 i))) q32 (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q38) :); have q40 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7)
                 (plot_id q7) :); have q41 := (Plot.app (legal_left q7) (Plot.app (Plot.asLegal q5 q7) q40) :); have q44 := (fun (q42 : NSA.Obj.El q7.obj) => @peek._proof_2 rounds _ q14 (q4 (ieval q8 q42)) (ifst (q9 q42)) :);
                 have q46 := (@legal_auto _ _ _ q31 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q18 Transfer.Prog.empty Pair) q7 :); have q47 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q46 (Plot.app (Plot.asLegal q5 q7) q40) :);
                 have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) rounds q7 :); have q50 := (fun (q49 : NSA.Obj.El q7.obj) => @ifst._proof_1 (Draw rounds Pair) q10 (q9 q49) :); have q51 := (@legal_auto _ _ _ q17
                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q18 Transfer.Prog.empty (Draw rounds Pair)) q10) q7 :); have q52 := (Transfer.Prog.plot_push _ (fun ρ =>
                 ρ.1.2 × ρ.2) q51 q12 :); have q53 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.2 → ρ.1.1.2) _ _ (fun i => ifst (q9 i)) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q47 q48) (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 q52) :);
                 have q54 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Nonempty ρ.1.1.1.2) _ _ (fun (q45 : NSA.Obj.El q7.obj) => q14) q53 :); have q55 := (@Plot.app _ _ _ _ _ _ _ _ q41 (fun i => peek (q4 (ieval q8 i)) (ifst (q9 i)))
                 (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q54) :); have q56 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q39 q55 :); have q57 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q27
                 (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q56) :); have q59 := (fun (q58 : NSA.Obj.El q7.obj) => @isnd._proof_1 Mask World (isnd (q9 q58)) :); have q60 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => isnd
                 (isnd (q9 i))) q57 (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 q38) :); have q61 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (ifst (isnd (q9 i)) ∪ left (q4 (ieval q8 i)) (peek (q4 (ieval q8 i)) (ifst
                 (q9 i)))) (isnd (isnd (q9 i)))) q23 (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q60) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q16 q61 :) :); (@plot_fun q2 (fun i => NSA.Obj.El q11) (fun i x => NSA.Obj.El q11) q6 q6 (fun i =>
                 instLawElInternalSpaceDyn q11) (fun i x => instLawElInternalSpaceDyn q11) (fun i p => ipair (ifst p) (ipair (ifst (isnd p) ∪ left (q4 i) (peek (q4 i) (ifst p))) (isnd (isnd p)))) q62 :) :);
                 (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => NSA.Obj.El q11 → NSA.Obj.El q11) q6 (Space.hom q6 q6) (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun i t p => ipair (ifst p)
                    (ipair (ifst (isnd p) ∪ left t (peek t (ifst p))) (isnd (isnd p)))) q64 :)))
    (lb := by (set_option backward.isDefEq.respectTransparency false in
               let q6 := internalSpace Dyn
               let q10 := ProdObj Mask World
               let q11 := ProdObj Stream q10
               have q14 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
               have q17 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
               let q18 := GermKit.U.standard Type
               have q31 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
               exact fun (q1 : Probe) => have q64 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℕ)) (q5 : Plot q4) => have q62 := (fun (q7 : Probe) (q8 : NSA.Obj.El
                 (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q11) (q12 : Plot q9) => have q16 := (fun (q13 : NSA.Obj.El q7.obj) => @ipair._proof_1 Stream q10 (ifst (q9 q13)) (ipair (ifst (isnd (q9 q13)) ∪ rhs (q4
                 (ieval q8 q13)) (peek (q4 (ieval q8 q13)) (ifst (q9 q13)))) (isnd (isnd (q9 q13)))) :); have q19 := (@legal_auto _ _ _ q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q18
                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q18 Transfer.Prog.empty Stream) q10) q7 :); have q21 := (fun (q20 : NSA.Obj.El q7.obj) => @ifst._proof_1 Stream q10 (q9 q20) :);
                 have q22 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 (@Transfer.Prog.plot_push q7 _ _ _ _ q9 q19 q12) :); have q23 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ifst (q9 i)) q19 q22 :); have q26 := (fun
                 (q24 : NSA.Obj.El q7.obj) => @ipair._proof_1 Mask World (ifst (isnd (q9 q24)) ∪ rhs (q4 (ieval q8 q24)) (peek (q4 (ieval q8 q24)) (ifst (q9 q24)))) (isnd (isnd (q9 q24))) :); have q27 := (@legal_auto _ _ _ q17
                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q18 Transfer.Prog.empty Mask) World) q7 :); have q30 := (fun (q28 : NSA.Obj.El q7.obj) =>
                 @HFinset.instUnionEl._proof_1 Col (ifst (isnd (q9 q28))) (rhs (q4 (ieval q8 q28)) (peek (q4 (ieval q8 q28)) (ifst (q9 q28)))) :); have q32 := (@legal_auto _ _ _ q31 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                 Type) q18 Transfer.Prog.empty Col) q7 :); have q34 := (fun (q33 : NSA.Obj.El q7.obj) => @ifst._proof_1 Mask World (isnd (q9 q33)) :); have q36 := (fun (q35 : NSA.Obj.El q7.obj) => @isnd._proof_1 Stream q10 (q9 q35) :);
                 have q37 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 (@Transfer.Prog.plot_push q7 _ _ _ _ q9 q19 q12) :); have q38 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 × ρ.2) _ _ (fun i => isnd (q9 i)) q27 q37 :);
                 have q39 := (@Transfer.Prog.plot_push _ _ (fun ρ => Finset ρ.2) _ _ (fun i => ifst (isnd (q9 i))) q32 (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q38) :); have q40 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7)
                 (plot_id q7) :); have q41 := (Plot.app (legal_rhs q7) (Plot.app (Plot.asLegal q5 q7) q40) :); have q44 := (fun (q42 : NSA.Obj.El q7.obj) => @peek._proof_2 rounds _ q14 (q4 (ieval q8 q42)) (ifst (q9 q42)) :);
                 have q46 := (@legal_auto _ _ _ q31 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q18 Transfer.Prog.empty Pair) q7 :); have q47 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q46 (Plot.app (Plot.asLegal q5 q7) q40) :);
                 have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) rounds q7 :); have q50 := (fun (q49 : NSA.Obj.El q7.obj) => @ifst._proof_1 (Draw rounds Pair) q10 (q9 q49) :); have q51 := (@legal_auto _ _ _ q17
                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q18 Transfer.Prog.empty (Draw rounds Pair)) q10) q7 :); have q52 := (Transfer.Prog.plot_push _ (fun ρ =>
                 ρ.1.2 × ρ.2) q51 q12 :); have q53 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.2 → ρ.1.1.2) _ _ (fun i => ifst (q9 i)) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q47 q48) (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 q52) :);
                 have q54 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Nonempty ρ.1.1.1.2) _ _ (fun (q45 : NSA.Obj.El q7.obj) => q14) q53 :); have q55 := (@Plot.app _ _ _ _ _ _ _ _ q41 (fun i => peek (q4 (ieval q8 i)) (ifst (q9 i)))
                 (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q54) :); have q56 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q39 q55 :); have q57 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q27
                 (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q56) :); have q59 := (fun (q58 : NSA.Obj.El q7.obj) => @isnd._proof_1 Mask World (isnd (q9 q58)) :); have q60 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => isnd
                 (isnd (q9 i))) q57 (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 q38) :); have q61 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (ifst (isnd (q9 i)) ∪ rhs (q4 (ieval q8 i)) (peek (q4 (ieval q8 i)) (ifst
                 (q9 i)))) (isnd (isnd (q9 i)))) q23 (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q60) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q16 q61 :) :); (@plot_fun q2 (fun i => NSA.Obj.El q11) (fun i x => NSA.Obj.El q11) q6 q6 (fun i =>
                 instLawElInternalSpaceDyn q11) (fun i x => instLawElInternalSpaceDyn q11) (fun i p => ipair (ifst p) (ipair (ifst (isnd p) ∪ rhs (q4 i) (peek (q4 i) (ifst p))) (isnd (isnd p)))) q62 :) :);
                 (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => NSA.Obj.El q11 → NSA.Obj.El q11) q6 (Space.hom q6 q6) (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun i t p => ipair (ifst p)
                    (ipair (ifst (isnd p) ∪ rhs t (peek t (ifst p))) (isnd
                    (isnd p)))) q64 :))) (lx := by exact fun I => plot_fun fun J r x a => Plot.app (lx J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J) (legal_auto World J)) (legal_auto Vertex J)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Finset (Fin ρ.2)) (fun ρ => (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) × (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) → Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) (fun ρ z r i => if i ∈ ρ.2 then z.1 r i else z.2 r ((Core.slot ρ.2) i)) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finset (Fin ρ.2)) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty chunks) height) cols) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
    (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Mask) World) J)
      (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Stream)
      (Mask ×ᵢ World)) J) ‹Plot x›))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Mask) World) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Stream) (Mask ×ᵢ World)) J) ‹Plot x›)))))) go hn
    (fun t (p : Stream ×ᵢ Mask ×ᵢ World) => ipair (wipe t (ifst p))
      (ipair (ifst (isnd p)) (blank (ifst (isnd p)) (isnd (isnd p)))))
    (fun t p => ipair (ifst p) (ipair
      (ifst (isnd p) ∪ left t (peek t (ifst p))) (isnd (isnd p))))
    (fun t p => ipair (ifst p) (ipair
      (ifst (isnd p) ∪ rhs t (peek t (ifst p))) (isnd (isnd p))))
    (fun p => X (pad (ifst (isnd p)) (isnd (isnd p))))
    (fun _ => h.unit _) (by simp [blank_sq]) pf
  let Y t w S z := Z t (ipair w (ipair S z))
  have e t w S z : Y t (wipe t w) S (blank S z) = Y t w S z := by
    simpa [Y] using m t (ipair w (ipair S z))
  refine ⟨Y,h,by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (lz J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
                   (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
                   ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2)
                   (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Stream) (Mask ×ᵢ World)) J_3)
                   (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Transfer.Prog.plot_read
                   ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
                   (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                   Type) (GermKit.U.standard Type) Transfer.Prog.empty Mask) World) J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)))),fun _ _ _ _ => wz _ _, ?_, ?_, ?_, ?_⟩
  · intro t w S x x' y eq
    have a : blank S (ipair x y) = blank S (ipair x' y) := by
      unfold blank; (suffices q0 : ∀ (capture : ℕ), ∀ (x30 : ℕ), ∀ (x31 : ℕ), ∀ (x32 : Finset (Fin x31)), ∀ (x33 : Finset
                       (Fin x31)), ∀ (x34 : Fin capture × Fin x30 → Fin x31 → Bool), ∀ (x35 : Fin capture × Fin x30 → Fin x31 → Bool), (∀ (r : Fin capture × Fin x30) (i : Fin x31), (i ∈ x32 → i ∈ x33) → x34 r i = x35 r i) → ∀ (x37 : Finite
                       (Fin x31)), ∀ (x38 : Fin capture × Fin x30 → Fin x31 → Bool), @Eq ((Fin capture × Fin x30 → Fin x31 → Bool) × (Fin capture × Fin x30 → Fin x31 → Bool)) (@Prod.mk (Fin capture × Fin x30 → Fin x31 → Bool)
                       (Fin capture × Fin x30 → Fin x31 → Bool) (fun (x39 : Fin capture × Fin x30) => fun (i : Fin x31) => @ite Bool (@Membership.mem (Fin x31) (Finset (Fin x31)) _ (@Union.union (Finset (Fin x31)) (@Finset.instUnion
                       (Fin x31) (fun a b => Classical.propDecidable (a = b))) x33 (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin x31⟩, x32⟩, x37⟩))) i) (@Finset.decidableMem (Fin x31) (fun a b => Classical.propDecidable
                       (a = b)) i (@Union.union (Finset (Fin x31)) (@Finset.instUnion (Fin x31) (fun a b => Classical.propDecidable (a = b))) x33 (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin x31⟩, x32⟩, x37⟩))))
                       ((x34, x38).1 x39 i) false) ((x34, x38).2)) (@Prod.mk (Fin capture × Fin x30 → Fin x31 → Bool) (Fin capture × Fin x30 → Fin x31 → Bool) (fun (x39 : Fin capture × Fin x30) => fun (i : Fin x31) => @ite Bool
                       (@Membership.mem (Fin x31) (Finset (Fin x31)) _ (@Union.union (Finset (Fin x31)) (@Finset.instUnion (Fin x31) (fun a b => Classical.propDecidable (a = b))) x33 (Set.Finite.toFinset (oppSet._proof_1
                       ⟨⟨⟨PUnit.unit, Fin x31⟩, x32⟩, x37⟩))) i) (@Finset.decidableMem (Fin x31) (fun a b => Classical.propDecidable (a = b)) i (@Union.union (Finset (Fin x31)) (@Finset.instUnion (Fin x31) (fun a b =>
                       Classical.propDecidable (a = b))) x33 (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin x31⟩, x32⟩, x37⟩)))) ((x35, x38).1 x39 i) false) ((x35, x38).2)) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q8 := GermKit.U.standard Type
                        let q34 := Packet Col
                        let q76 := HFinset Col
                        let q139 := Tape Col Row
                        have q140 := instHFiniteHFin cols
                        let q141 := S ∪ oppSet deck
                        let q142 := ipair x y
                        let q143 := mask q141 (ifst q142)
                        have q160 := @HFinset.instUnionEl._proof_1 Col S (oppSet deck)
                        let q185 := ipair x' y
                        let q186 := mask q141 (ifst q185)
                        have q217 := fun (q1 : ShelfModel.Stage) => have q215 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 chunks q2) => have q213 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 height q4) => have q211 := (fun
                          (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 cols q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _
                          (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                          Finset ρ.2) _ _ q11 :); have q210 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Finset (Fin (q6 (q13.run i)))) (q15 : Rep q13.stage deck q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                          Type) q8 _ Col _ (fun i => Fin (q6 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                          (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q6 q7 q13))) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q16 :); have q209 := (fun (q18 : Reidx q13.stage)
                          (q19 : (i : ShelfModel.Sample) → Finset (Fin (q6 (q13.run (q18.run i))))) (q20 : Rep q18.stage S q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2 (q13.run
                          (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q13) q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _
                          (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin (q2 (q13.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4
                          (q13.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q5 q13) q18) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :);
                          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run (q18.run i)))) q23 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :);
                          have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q2 (q13.run (q18.run i))) × Fin (q4 (q13.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q27 :);
                          have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6 (q13.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q7 q13) q18) :);
                          have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q18.run i))))
                          (@Transfer.Prog.models_empty q18.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q31 (@Transfer.tr_std q18.stage Type Bool) :);
                          have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q34 _ (fun i => Fin (q6 (q13.run (q18.run i))) → Bool) q28 q33 :);
                          have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q208 := (fun (q37 : Reidx q18.stage) (q38 : (i : ShelfModel.Sample) → Fin (q2 (q13.run (q18.run (q37.run i)))) × Fin (q4 (q13.run
                          (q18.run (q37.run i)))) → Fin (q6 (q13.run (q18.run (q37.run i)))) → Bool) (q39 : Rep q37.stage x q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin (q2 (q13.run
                          (q18.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q37.stage)
                          (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q13) q18) q37))) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run (q18.run (q37.run i))))) q40
                          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q13) q18) q37))) :);
                          have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q2 (q13.run (q18.run (q37.run i)))) × Fin (q4 (q13.run
                          (q18.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q18.run (q37.run i)))))
                          (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
                          (Rep.reidx q7 q13) q18) q37))) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q44 (@Transfer.tr_std q37.stage Type Bool) :); have q46 := (Transfer.Prog.rep_readType _
                          (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q34 _ (fun i => Fin (q6 (q13.run (q18.run (q37.run i)))) → Bool) q43 q46 :);
                          have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q207 := (fun (q49 : Reidx q37.stage) (q50 : (i : ShelfModel.Sample) → Fin (q2 (q13.run (q18.run (q37.run (q49.run i))))) × Fin (q4
                          (q13.run (q18.run (q37.run (q49.run i))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run i))))) → Bool) (q51 : Rep q49.stage x' q50) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx
                          (Rep.reidx q3 q13) q18) q37) q49 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2 (q13.run (q18.run (q37.run (q49.run i)))))
                          (@Transfer.Prog.models_empty q49.stage) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin
                          (q2 (q13.run (q18.run (q37.run (q49.run i)))))) (@Transfer.Prog.models_empty q49.stage) q54 :); have q56 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q18) q37) q49 :);
                          have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q13.run (q18.run (q37.run (q49.run i))))) (@Transfer.Prog.models_empty q49.stage) q56 :);
                          have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run (q18.run (q37.run
                          (q49.run i)))))) q55 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :); have q110 := (fun (q61 : NSA.Obj.El Row) (q62 : Reidx q49.stage) (q63 : (i : ShelfModel.Sample) → Fin (q2
                          (q13.run (q18.run (q37.run (q49.run (q62.run i)))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q62.run i))))))) (q64 : Rep q62.stage q61 q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                          (fixed ℕ) _ cols _ (fun i => q6 (q13.run (q18.run (q37.run (q49.run (q62.run i)))))) (@Transfer.Prog.models_empty q62.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
                          (Rep.reidx q7 q13) q18) q37) q49) q62) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q65 :); have q75 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
                          (@Rep.reidx _ _ _ _ q14 q15 q18) q37) q49) q62 :); have q108 := (fun (q67 : NSA.Obj.El Col) (q68 : Reidx q62.stage) (q69 : (i : ShelfModel.Sample) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q62.run
                          (q68.run i)))))))) (q70 : Rep q68.stage q67 q69) => have q71 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q7 q13) q18) q37) q49) q62) q68 :);
                          have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6 (q13.run (q18.run (q37.run (q49.run (q62.run (q68.run i))))))) (@Transfer.Prog.models_empty q68.stage) q71 :);
                          have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q18.run (q37.run (q49.run (q62.run
                          (q68.run i)))))))) (@Transfer.Prog.models_empty q68.stage) q73 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q76 _ deck _ (fun i => q14 (q18.run (q37.run (q49.run (q62.run (q68.run i)))))) q74
                          (Rep.reidx q75 q68) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q67 _ q69 q77 q70 :); have q79 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q78 :); have q80 := (Rep.reidx
                          (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S q19 q20 q37) q49) q62) q68 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q76 _ S _ (fun i => q19 (q37.run (q49.run (q62.run
                          (q68.run i))))) q74 q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q67 _ q69 q81 q70 :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q82 :);
                          have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2 (q13.run (q18.run (q37.run (q49.run (q62.run (q68.run i))))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ _ _ _ _
                          (@Rep.reidx _ _ _ _ _ q52 q62) q68) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin (q2
                          (q13.run (q18.run (q37.run (q49.run (q62.run (q68.run i)))))))) (@Transfer.Prog.models_empty q68.stage) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q13.run
                          (q18.run (q37.run (q49.run (q62.run (q68.run i))))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q56 q62) q68) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ =>
                          Fin ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run (q18.run (q37.run (q49.run (q62.run (q68.run i)))))))) q86 q88 :);
                          have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q2 (q13.run (q18.run (q37.run (q49.run (q62.run
                          (q68.run i))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q62.run (q68.run i)))))))) (@Transfer.Prog.models_empty q68.stage) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q34 _
                          (fun i => Fin (q6 (q13.run (q18.run (q37.run (q49.run (q62.run (q68.run i))))))) → Bool) q91 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q74
                          (@Transfer.tr_std _ Type Bool))) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Row q34) _ x _ (fun i => q38 (q49.run (q62.run (q68.run i)))) q92 (@Rep.reidx _ _ _ x _
                          (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q38 q39 q49) q62) q68) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Row _ q61 _ (fun i => q63 (q68.run i)) q93 (@Rep.reidx _ _ _ q61 q63 q64 q68) :);
                          have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Row q34 x q61) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q74
                          (@Transfer.tr_std q68.stage Type Bool) :); have q97 := (@Transfer.Prog.models_push q68.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Col Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                          (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Col) Bit) (ieval x q61) (fun i => ⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q37.run (q49.run (q62.run
                          (q68.run i)))))))⟩, Bool⟩) (fun i => q38 (q49.run (q62.run (q68.run i))) (q63 (q68.run i))) q96 q95 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Col _ q67 _ q69 q97 q70 :);
                          have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Col Bit (ieval x q61) q67) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Row q34) _ x' _ (fun i => q50 (q62.run
                          (q68.run i))) q92 (@Rep.reidx _ _ _ x' _ (@Rep.reidx _ _ _ x' q50 q51 q62) q68) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Row _ q61 _ (fun i => q63 (q68.run i)) q100 (Rep.reidx q64 q68) :);
                          have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Row q34 x' q61) _ q101 :); have q103 := (@Transfer.Prog.models_push q68.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                          (Arr Col Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Col) Bit) (ieval x' q61) (fun i => ⟨⟨PUnit.unit, Fin (q6 (q13.run
                          (q18.run (q37.run (q49.run (q62.run (q68.run i)))))))⟩, Bool⟩) (fun i => q50 (q62.run (q68.run i)) (q63 (q68.run i))) q96 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
                          ρ.1.1.2) Col _ q67 _ q69 q103 q70 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Col Bit (ieval x' q61) q67) _ q104 :); have q106 := (Transfer.tr_eq _ _ (ieval (ieval x q61) q67) (ieval
                          (ieval x' q61) q67) _ _ q99 q105 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_arrow _ _ _ _ q79 q83) q106 :) :); (Transfer.tr_all Col _ (fun i => (i ∈ deck → i ∈ S) → ieval (ieval x q61) i = ieval (ieval x' q61) i)
                          (fun i i_1 => (i_1 ∈ q14 (q18.run (q37.run (q49.run (q62.run i)))) → i_1 ∈ q19 (q37.run (q49.run (q62.run i)))) → q38 (q49.run (q62.run i)) (q63 i) i_1 = q50 (q62.run i) (q63 i) i_1) q66 q108 :) :);
                          have q111 := (Transfer.tr_all Row _ (fun r => ∀ (i : NSA.Obj.El Col), (i ∈ deck → i ∈ S) → ieval (ieval x r) i = ieval (ieval x' r) i) (fun i r => ∀ (i_1 : Fin (q6 (q13.run (q18.run (q37.run
                          (q49.run i)))))), (i_1 ∈ q14 (q18.run (q37.run (q49.run i))) → i_1 ∈ q19 (q37.run (q49.run i))) → q38 (q49.run i) r i_1 = q50 i r i_1) q60 q110 :); have q206 := (fun (q112 : Reidx q49.stage)
                          (q113 : ∀ (i : ShelfModel.Sample) (r : Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run i)))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run i))))))) (i_1 : Fin (q6 (q13.run (q18.run (q37.run
                          (q49.run (q112.run i))))))), (i_1 ∈ q14 (q18.run (q37.run (q49.run (q112.run i)))) → i_1 ∈ q19 (q37.run (q49.run (q112.run i)))) → q38 (q49.run (q112.run i)) r i_1 = q50 (q112.run i) r i_1) =>
                          have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6 (q13.run (q18.run (q37.run (q49.run (q112.run i)))))) (@Transfer.Prog.models_empty q112.stage) (@Rep.reidx _ _ _ _ _
                          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q7 q13) q18) q37) q49) q112) :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q114 :);
                          have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run i))))))) (@Transfer.Prog.models_empty q112.stage) q115 :);
                          have q117 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q116 :); have q165 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q14 q15 q18) q37) q49) q112 :); have q204 := (fun
                          (q118 : Reidx q112.stage) (q119 : ∀ (i : ShelfModel.Sample), Finite (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run i))))))))) => have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                          (fixed ℕ) _ chunks _ (fun i => q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run i))))))) (@Transfer.Prog.models_empty q118.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q52 q112) q118) :);
                          have q121 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin (q2 (q13.run (q18.run (q37.run (q49.run
                          (q112.run (q118.run i)))))))) (@Transfer.Prog.models_empty q118.stage) q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run i))))))) (@Transfer.Prog.models_empty q118.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q56 q112) q118) :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q123 :);
                          have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run i)))))))) q122 q124 :); have q126 := (Transfer.Prog.rep_readType _
                          (fun ρ => ρ.1.2 × ρ.2) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run i))))))) × Fin (q4 (q13.run
                          (q18.run (q37.run (q49.run (q112.run (q118.run i)))))))) (@Transfer.Prog.models_empty q118.stage) q126 :); have q128 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
                          (Rep.reidx q7 q13) q18) q37) q49) q112) q118 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run i)))))))
                          (@Transfer.Prog.models_empty q118.stage) q128 :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6
                          (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run i)))))))) (@Transfer.Prog.models_empty q118.stage) q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q131
                          (@Transfer.tr_std q118.stage Type Bool) :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q34 _ (fun i => Fin (q6
                          (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run i))))))) → Bool) q127 q133 :); have q135 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q134 :); have q161 := (Rep.reidx (@Rep.reidx _ _ _ S _
                          (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S q19 q20 q37) q49) q112) q118 :); have q203 := (fun (q136 : Reidx q118.stage) (q137 : (i : ShelfModel.Sample) → Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool)
                          (q138 : Rep q136.stage y q137) => have q144 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))
                          (@Transfer.Prog.models_empty q136.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q52 q112) q118) q136) :); have q145 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q144 :);
                          have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))))
                          (@Transfer.Prog.models_empty q136.stage) q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))
                          (@Transfer.Prog.models_empty q136.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q56 q112) q118) q136) :); have q148 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q147 :);
                          have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) q146 q148 :);
                          have q150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (@Transfer.Prog.models_empty q136.stage) q150 :); have q152 := (Transfer.Prog.models_push _
                          (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (@Transfer.Prog.models_empty q136.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q136.stage) (@Rep.reidx _ _ _ _ _ q128 q136))) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i =>
                          Bool) q152 (@Transfer.tr_std q136.stage Type Bool) :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q34 _ (fun i =>
                          Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool) q151 q154 :); have q156 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q155 :);
                          have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q139 _ (fun i => Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run
                          (q112.run (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool) (@Transfer.Prog.models_empty q136.stage) q156 :);
                          have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run
                          (q112.run (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool) q157 q156 :); have q159 := (Transfer.Prog.models_push _ (fun ρ =>
                          Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) q151 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                          (@Transfer.Prog.models_empty q136.stage) (@Rep.reidx _ _ _ _ _ q128 q136))) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q76 _ S _ (fun i => q19 (q37.run (q49.run (q112.run (q118.run
                          (q136.run i)))))) q152 (Rep.reidx q161 q136) :); have q164 := (fun (q163 : ShelfModel.Sample) => q119 (q136.run q163) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q76 _ deck _ (fun i => q14
                          (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))) q152 (Rep.reidx (Rep.reidx q165 q118) q136) :); have q167 := (@Transfer.Prog.models_assumeProof q136.stage
                          ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q76 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                          Type) q8 Transfer.Prog.empty Col) deck) q140 (fun i => ⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q14 (q18.run (q37.run (q49.run (q112.run (q118.run
                          (q136.run i))))))⟩) q164 q166 :); have q168 := (Transfer.Prog.rep_read _ _ _ _ _ (@oppSet._proof_2 _ q140 deck) _ q167 :); have q169 := (@Transfer.Prog.models_push q136.stage
                          ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q76 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q76 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                          Type) q8 Transfer.Prog.empty Col) S) (oppSet deck) (fun i => ⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q19 (q37.run (q49.run (q112.run (q118.run
                          (q136.run i)))))⟩) (fun i => Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q14 (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i))))))⟩, q119 (q136.run i)⟩)) q162 q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q76 _ q141 _ (fun (i : ShelfModel.Sample) => @Union.union (Finset (Fin (q6 (q13.run
                          (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (fun a b => Classical.propDecidable
                          (a = b))) (q19 (q37.run (q49.run (q112.run (q118.run (q136.run i)))))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q14
                          (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))⟩, q119 (q136.run i)⟩))) q159 (Transfer.Prog.rep_read _ _ _ _ _ q160 _ q169) :); have q171 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
                          (@Rep.reidx _ _ _ x q38 q39 q49) q112) q118) q136 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run
                          (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool)
                          (@Transfer.Prog.models_empty q136.stage) q156 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run
                          (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool) q172 q156 :);
                          have q174 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Vertex _ x _ (fun i => q38 (q49.run (q112.run (q118.run (q136.run i))))) q173 q171 :); have q175 := (Transfer.Prog.models_push _ (fun ρ =>
                          ρ.1.2) Vertex _ y _ q137 q174 q138 :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Vertex Vertex x y) _ q175 :); have q177 := (@Transfer.Prog.models_push q136.stage
                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj q139 Vertex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                          Type) q8 Transfer.Prog.empty q139) Vertex) q142 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool⟩, Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin
                          (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool⟩) (fun i => (q38 (q49.run (q112.run
                          (q118.run (q136.run i)))), q137 i)) q158 q176 :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q139 Vertex q142) _ q177 :); have q179 := (@Transfer.Prog.models_push q136.stage
                          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.2) (fun ρ => ρ.1.1.2 → ρ.1.2 → Bool) q139 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.2) q76 (Transfer.Prog.push
                          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Row) Col) q141) (ifst q142) (fun (i : ShelfModel.Sample) => @Sigma.mk
                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.2) (⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i))))))))⟩, Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩) (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run
                          (q136.run i)))))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (fun a b => Classical.propDecidable (a = b))) (q19 (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q14 (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i))))))⟩, q119 (q136.run i)⟩)))) (fun i => (q38 (q49.run (q112.run (q118.run (q136.run i)))), q137 i).1) q170 q178 :); have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 Col Row q141
                          (ifst q142)) _ q179 :); have q181 := (@Transfer.Prog.models_push q136.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q139 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
                          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q139) Vertex) q143 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run
                          (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool⟩, Fin (q2 (q13.run (q18.run (q37.run (q49.run
                          (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run
                          (q136.run i)))))))) → Bool⟩) (fun (i : ShelfModel.Sample) => fun (x162 : Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i))))))))) => fun (x163 : Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) => @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run (q37.run (q49.run
                          (q112.run (q118.run (q136.run i))))))))) (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (fun a b => Classical.propDecidable (a = b))) (q19 (q37.run (q49.run
                          (q112.run (q118.run (q136.run i)))))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q14 (q18.run (q37.run (q49.run
                          (q112.run (q118.run (q136.run i))))))⟩, q119 (q136.run i)⟩))) x163) (@Finset.decidableMem (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (fun a b => Classical.propDecidable
                          (a = b)) x163 (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run
                          (q136.run i))))))))) (fun a b => Classical.propDecidable (a = b))) (q19 (q37.run (q49.run (q112.run (q118.run (q136.run i)))))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run
                          (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q14 (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))⟩, q119 (q136.run i)⟩)))) ((q38 (q49.run (q112.run (q118.run
                          (q136.run i)))), q137 i).1 x162 x163) false) q158 q180 :); have q182 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Vertex Vertex q142) _ (@Transfer.Prog.models_push _ _ _ _ _ q142 _ _ q173 q176) :);
                          have q183 := (@Transfer.Prog.models_push q136.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Vertex (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q139
                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q139) Vertex) q143) (isnd q142) (fun (i : ShelfModel.Sample) => @Sigma.mk
                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool⟩, Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin
                          (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool⟩) (fun (x164 : Fin (q2 (q13.run (q18.run
                          (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) => fun (x165 : Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i))))))))) => @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q37.run (q49.run
                          (q112.run (q118.run (q136.run i))))))))) (fun a b => Classical.propDecidable (a = b))) (q19 (q37.run (q49.run (q112.run (q118.run (q136.run i)))))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6
                          (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q14 (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))⟩, q119 (q136.run i)⟩))) x165) (@Finset.decidableMem (Fin (q6
                          (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (fun a b => Classical.propDecidable (a = b)) x165 (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run
                          (q136.run i)))))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (fun a b => Classical.propDecidable (a = b))) (q19 (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q14 (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i))))))⟩, q119 (q136.run i)⟩)))) ((q38 (q49.run (q112.run (q118.run (q136.run i)))), q137 i).1 x164 x165) false)) (fun i => (q38 (q49.run (q112.run (q118.run
                          (q136.run i)))), q137 i).2) q181 q182 :); have q184 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q139 Vertex q143 (isnd q142)) _ q183 :); have q187 := (Transfer.Prog.models_push _ (fun ρ =>
                          ρ.1.2) Vertex _ x' _ (fun i => q50 (q112.run (q118.run (q136.run i)))) q173 (@Rep.reidx _ _ _ x' _ (@Rep.reidx _ _ _ x' _ (@Rep.reidx _ _ _ x' q50 q51 q112) q118) q136) :); have q188 := (Transfer.Prog.models_push _
                          (fun ρ => ρ.1.2) Vertex _ y _ q137 q187 q138 :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Vertex Vertex x' y) _ q188 :); have q190 := (@Transfer.Prog.models_push q136.stage
                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj q139 Vertex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                          Type) q8 Transfer.Prog.empty q139) Vertex) q185 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool⟩, Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin
                          (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool⟩) (fun i => (q50 (q112.run (q118.run
                          (q136.run i))), q137 i)) q158 q189 :); have q191 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q139 Vertex q185) _ q190 :); have q192 := (@Transfer.Prog.models_push q136.stage
                          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.2) (fun ρ => ρ.1.1.2 → ρ.1.2 → Bool) q139 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.2) q76 (Transfer.Prog.push
                          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Row) Col) q141) (ifst q185) (fun (i : ShelfModel.Sample) => @Sigma.mk
                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.2) (⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i))))))))⟩, Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩) (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run
                          (q136.run i)))))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (fun a b => Classical.propDecidable (a = b))) (q19 (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q14 (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i))))))⟩, q119 (q136.run i)⟩)))) (fun i => (q50 (q112.run (q118.run (q136.run i))), q137 i).1) q170 q191 :); have q193 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 Col Row q141
                          (ifst q185)) _ q192 :); have q194 := (@Transfer.Prog.models_push q136.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q139 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
                          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q139) Vertex) q186 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run
                          (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool⟩, Fin (q2 (q13.run (q18.run (q37.run (q49.run
                          (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run
                          (q136.run i)))))))) → Bool⟩) (fun (i : ShelfModel.Sample) => fun (x175 : Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i))))))))) => fun (x176 : Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) => @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run (q37.run (q49.run
                          (q112.run (q118.run (q136.run i))))))))) (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (fun a b => Classical.propDecidable (a = b))) (q19 (q37.run (q49.run
                          (q112.run (q118.run (q136.run i)))))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q14 (q18.run (q37.run (q49.run
                          (q112.run (q118.run (q136.run i))))))⟩, q119 (q136.run i)⟩))) x176) (@Finset.decidableMem (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (fun a b => Classical.propDecidable
                          (a = b)) x176 (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run
                          (q136.run i))))))))) (fun a b => Classical.propDecidable (a = b))) (q19 (q37.run (q49.run (q112.run (q118.run (q136.run i)))))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run
                          (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q14 (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))⟩, q119 (q136.run i)⟩)))) ((q50 (q112.run (q118.run
                          (q136.run i))), q137 i).1 x175 x176) false) q158 q193 :); have q195 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Vertex Vertex q185) _ (@Transfer.Prog.models_push _ _ _ _ _ q185 _ _ q173 q189) :);
                          have q196 := (@Transfer.Prog.models_push q136.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Vertex (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q139
                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q139) Vertex) q186) (isnd q185) (fun (i : ShelfModel.Sample) => @Sigma.mk
                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool⟩, Fin (q2 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin
                          (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) → Bool⟩) (fun (x177 : Fin (q2 (q13.run (q18.run
                          (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))) × Fin (q4 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) => fun (x178 : Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i))))))))) => @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i)))))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q37.run (q49.run
                          (q112.run (q118.run (q136.run i))))))))) (fun a b => Classical.propDecidable (a = b))) (q19 (q37.run (q49.run (q112.run (q118.run (q136.run i)))))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6
                          (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q14 (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))⟩, q119 (q136.run i)⟩))) x178) (@Finset.decidableMem (Fin (q6
                          (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (fun a b => Classical.propDecidable (a = b)) x178 (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run
                          (q136.run i)))))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))) (fun a b => Classical.propDecidable (a = b))) (q19 (q37.run (q49.run (q112.run
                          (q118.run (q136.run i)))))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q37.run (q49.run (q112.run (q118.run (q136.run i))))))))⟩, q14 (q18.run (q37.run (q49.run (q112.run
                          (q118.run (q136.run i))))))⟩, q119 (q136.run i)⟩)))) ((q50 (q112.run (q118.run (q136.run i))), q137 i).1 x177 x178) false)) (fun i => (q50 (q112.run (q118.run (q136.run i))), q137 i).2) q194 q195 :);
                          have q197 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q139 Vertex q186 (isnd q185)) _ q196 :); have q198 := (Transfer.tr_eq _ _ (ipair q143 (isnd q142)) (ipair q186 (isnd q185)) _ _ q184 q197 :);
                          have q201 := (fun (q199 : ShelfModel.Sample) => q0 _ _ _ _ _ _ _ (q113 (q118.run (q136.run q199))) (q119 (q136.run q199)) (q137 q199) :); (Transfer.doneBase q136.stage _ (Transfer.finish _ _ q198 q201) :) :);
                          (Transfer.discharge _ _ Vertex _ _ q135 q203 :) :); (Transfer.dischargeProof _ _ _ (id (instHFiniteHFin cols)) _ (Transfer.tr_fact (IsHFinite Col) _ q117) q204 :) :);
                          (Transfer.dischargeProof _ _ _ eq _ q111 q206 :) :); (Transfer.discharge _ _ Vertex _ _ q48 q207 :) :); (Transfer.discharge _ _ Vertex _ _ q36 q208 :) :); (Transfer.discharge _ _ Mask _ _ q17 q209 :) :);
                          (Transfer.discharge _ _ Mask _ _ q12 q210 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q211 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q213 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q215 :)
                        exact Transfer.doneClose _ _ q217); clear S x x' y eq; intro capture capture capture capture S x x' eq capture y)
      ext r i <;> dsimp
      split
      · next hi => simp at hi; exact eq r i (by tauto)
      rfl
    rw [← e,a,e]
  · intro w S z
    unfold Y; rw [z0]
    have a : pad S (blank S z) = pad S z := by
      unfold blank; (suffices q0 : ∀ (capture : ℕ), ∀ (x26 : ℕ), ∀ (x27 : ℕ), ∀ (x28 : Finset (Fin x27)), ∀ (x29 : Finset (Fin x27)), ∀ (x30 : Finite
                       (Fin x27)), ∀ (x31 : (Fin capture × Fin x26 → Fin x27 → Bool) × (Fin capture × Fin x26 → Fin x27 → Bool)), @Eq (Fin capture × Fin x26 → Fin x27 → Bool) ((fun (z : Prod (Prod (Fin capture) (Fin x26) → Fin x27 → Bool)
                       (Prod (Fin capture) (Fin x26) → Fin x27 → Bool)) (r : Prod (Fin capture) (Fin x26)) (i : Fin x27) => @ite Bool (@Membership.mem (Fin x27) (Finset (Fin x27)) (@SetLike.instMembership (Finset (Fin x27)) (Fin x27)
                       (@Finset.instSetLike (Fin x27))) x28 i) (@Finset.decidableMem (Fin x27) (instDecidableEqFin x27) i x28) (@Prod.fst (Prod (Fin capture) (Fin x26) → Fin x27 → Bool) (Prod (Fin capture) (Fin x26) → Fin x27 → Bool) z r i)
                       (@Prod.snd (Prod (Fin capture) (Fin x26) → Fin x27 → Bool) (Prod (Fin capture) (Fin x26) → Fin x27 → Bool) z r (@DFunLike.coe (Equiv.Perm (Fin x27)) (Fin x27) (fun (x : Fin x27) => Fin x27) (@EquivLike.toFunLike
                       (Equiv.Perm (Fin x27)) (Fin x27) (Fin x27) (@Equiv.instEquivLike (Fin x27) (Fin x27))) (@Core.slot x27 x28) i))) (@Prod.mk (Prod (Fin capture) (Fin x26) → Fin x27 → Bool) (Prod (Fin capture)
                       (Fin x26) → Fin x27 → Bool) (fun (r : Prod (Fin capture) (Fin x26)) (i : Fin x27) => @ite Bool (@Membership.mem (Fin x27) (Finset (Fin x27)) (@SetLike.instMembership (Finset (Fin x27)) (Fin x27) (@Finset.instSetLike
                       (Fin x27))) (@Union.union (Finset (Fin x27)) (@Finset.instUnion (Fin x27) fun (a b : Fin x27) => Classical.propDecidable (@Eq (Fin x27) a b)) x28 (@Set.Finite.toFinset (Fin x27) (@compl (Set (Fin x27)) (@Set.instCompl
                       (Fin x27)) (@SetLike.coe (Finset (Fin x27)) (Fin x27) (@Finset.instSetLike (Fin x27)) x29)) (oppSet._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun
                       (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) => Finite ρ.1.2) (@Sigma.mk
                       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin x27)) x29) x30)))) i)
                       (@Finset.decidableMem (Fin x27) (fun (a b : Fin x27) => Classical.propDecidable (@Eq (Fin x27) a b)) i (@Union.union (Finset (Fin x27)) (@Finset.instUnion (Fin x27) fun (a b : Fin x27) => Classical.propDecidable (@Eq
                       (Fin x27) a b)) x28 (@Set.Finite.toFinset (Fin x27) (@compl (Set (Fin x27)) (@Set.instCompl (Fin x27)) (@SetLike.coe (Finset (Fin x27)) (Fin x27) (@Finset.instSetLike (Fin x27)) x29)) (oppSet._proof_1 (@Subtype.mk
                       (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
                       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) => Finite ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2)
                       (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin x27)) x29) x30))))) (@Prod.fst (Prod (Fin capture) (Fin x26) → Fin x27 → Bool) (Prod (Fin capture) (Fin x26) → Fin x27 → Bool) x31 r i) false)
                       (@Prod.snd (Prod (Fin capture) (Fin x26) → Fin x27 → Bool) (Prod (Fin capture) (Fin x26) → Fin x27 → Bool) x31))) ((fun z r i => if i ∈ x28 then z.1 r i else z.2 r (DFunLike.coe (Core.slot x28) i)) x31) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q8 := GermKit.U.standard Type
                        let q46 := Tape Col Row
                        have q47 := instHFiniteHFin cols
                        let q48 := S ∪ oppSet deck
                        let q49 := mask q48 (ifst z)
                        let q50 := ipair q49 (isnd z)
                        have q76 := @HFinset.instUnionEl._proof_1 Col S (oppSet deck)
                        have q114 := fun (q1 : ShelfModel.Stage) => have q112 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 chunks q2) => have q110 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 height q4) => have q108 := (fun
                          (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 cols q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _
                          (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                          Finset ρ.2) _ _ q11 :); have q107 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Finset (Fin (q6 (q13.run i)))) (q15 : Rep q13.stage S q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                          Type) q8 _ Col _ (fun i => Fin (q6 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                          (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q6 q7 q13))) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q16 :); have q106 := (fun (q18 : Reidx q13.stage)
                          (q19 : (i : ShelfModel.Sample) → Finset (Fin (q6 (q13.run (q18.run i))))) (q20 : Rep q18.stage deck q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6 (q13.run
                          (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q7 q13) q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _
                          (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q23 :); have q104 := (fun
                          (q25 : Reidx q18.stage) (q26 : ∀ (i : ShelfModel.Sample), Finite (Fin (q6 (q13.run (q18.run (q25.run i)))))) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2 (q13.run
                          (q18.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q18) q25) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :);
                          have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin (q2 (q13.run (q18.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q28 :);
                          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q13.run (q18.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx
                          (Rep.reidx q5 q13) q18) q25) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run (q18.run
                          (q25.run i))))) q29 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q2 (q13.run (q18.run
                          (q25.run i)))) × Fin (q4 (q13.run (q18.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q18.run
                          (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ _ _
                          (Rep.reidx (Rep.reidx q7 q13) q18) q25))) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q35 (@Transfer.tr_std q25.stage Type Bool) :);
                          have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Col) _ (fun i => Fin (q6 (q13.run (q18.run
                          (q25.run i)))) → Bool) q34 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run
                          (q18.run (q25.run i)))) × Fin (q4 (q13.run (q18.run (q25.run i)))) → Fin (q6 (q13.run (q18.run (q25.run i)))) → Bool) (@Transfer.Prog.models_empty q25.stage) q39 :); have q41 := (Transfer.Prog.models_push _
                          (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run (q18.run (q25.run i)))) × Fin (q4 (q13.run (q18.run (q25.run i)))) → Fin (q6 (q13.run (q18.run (q25.run i)))) → Bool) q40 q39 :);
                          have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q41 :); have q103 := (fun (q43 : Reidx q25.stage) (q44 : (i : ShelfModel.Sample) → (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4
                          (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) × (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run
                          (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool)) (q45 : Rep q43.stage z q44) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin (q2 (q13.run
                          (q18.run (q25.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q43.stage)
                          (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q18) q25) q43))) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run (q18.run (q25.run
                          (q43.run i)))))) q51 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
                          (Rep.reidx q5 q13) q18) q25) q43))) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q2 (q13.run
                          (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) q53 :); have q55 := (Rep.reidx (Rep.reidx (Rep.reidx
                          (Rep.reidx q7 q13) q18) q25) q43 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6 (q13.run (q18.run (q25.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) q55 :);
                          have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))
                          (@Transfer.Prog.models_empty q43.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q58 (@Transfer.tr_std q43.stage Type Bool) :);
                          have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Col) _ (fun i => Fin (q6 (q13.run (q18.run (q25.run
                          (q43.run i))))) → Bool) q54 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run
                          (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) (@Transfer.Prog.models_empty q43.stage) q62 :);
                          have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run
                          (q25.run (q43.run i))))) → Bool) q63 q62 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ World _ (fun i => (Fin (q2
                          (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) × (Fin (q2 (q13.run (q18.run (q25.run
                          (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool)) (@Transfer.Prog.models_empty q43.stage) q65 :);
                          have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run
                          (q25.run (q43.run i))))) → Bool) q66 q62 :); have q68 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q18) q25) q43 :); have q69 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q18) q25) q43 :);
                          have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2 (q13.run (q18.run (q25.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) q69 :);
                          have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q13.run (q18.run (q25.run (q43.run i))))) q70 q68 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                          (fixed ℕ) _ cols _ (fun i => q6 (q13.run (q18.run (q25.run (q43.run i))))) q71 q55 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Finset (Fin ρ.2)) Mask _ S _ (fun i => q14 (q18.run (q25.run
                          (q43.run i)))) q72 (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S q14 q15 q18) q25) q43) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (pad._proof_1 S) _ q73 :);
                          have q75 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr World Vertex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
                          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty World) Vertex) (pad S) (fun i => ⟨⟨PUnit.unit, (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run
                          (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) × (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run
                          (q25.run (q43.run i))))) → Bool)⟩, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩)
                          (fun i z r i_1 => if i_1 ∈ q14 (q18.run (q25.run (q43.run i))) then z.1 r i_1 else z.2 r (DFunLike.coe (Core.slot (q14 (q18.run (q25.run (q43.run i))))) i_1)) q67 q74 :); have q77 := (Transfer.Prog.models_push _
                          (fun ρ => Finset ρ.2) (HFinset Col) _ S _ (fun i => q14 (q18.run (q25.run (q43.run i)))) q58 (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S q14 q15 q18) q25) q43) :); have q79 := (fun
                          (q78 : ShelfModel.Sample) => q26 (q43.run q78) :); have q80 := (@Transfer.Prog.models_assumeProof q43.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push
                          ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Col) deck) q47 (fun i => ⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run
                          (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩) q79 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q58 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q19 q20 q25) q43)) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@oppSet._proof_2 _ q47 deck) _ q80 :); have q82 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (HFinset Col) (Transfer.Prog.push
                          ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Col) S) (oppSet deck) (fun i => ⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run
                          (q43.run i)))))⟩, q14 (q18.run (q25.run (q43.run i)))⟩) (fun i => Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26
                          (q43.run i)⟩)) q77 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) q54 q57 :); have q84 := (Transfer.Prog.models_push _
                          (fun ρ => Finset ρ.2) (HFinset Col) _ q48 _ (fun (i : ShelfModel.Sample) => @Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run
                          (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19
                          (q25.run (q43.run i))⟩, q26 (q43.run i)⟩))) q83 (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q82) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q46 Vertex z) _
                          (@Transfer.Prog.models_push _ _ _ _ _ z _ q44 (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q8 _ q46 _ _ (@Transfer.Prog.models_empty q43.stage) q62) q62) q45) :);
                          have q86 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.2) (fun ρ => ρ.1.1.2 → ρ.1.2 → Bool) q46 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                          Finset ρ.2) (HFinset Col) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Row) Col) q48) (ifst z) (fun (i : ShelfModel.Sample) =>
                          @Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.2) (⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i)))))⟩, Fin (q6 (q13.run
                          (q18.run (q25.run (q43.run i)))))⟩) (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b =>
                          Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26
                          (q43.run i)⟩)))) (fun i => (q44 i).1) q84 q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 Col Row q48 (ifst z)) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q46 _
                          (fun i => Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool)
                          (@Transfer.Prog.models_empty q43.stage) q62 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run
                          (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) q88 q62 :); have q90 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q46
                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q46) Vertex) q49 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q25.run
                          (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run
                          (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩) (fun (i : ShelfModel.Sample) => fun (x113 : Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run
                          (q25.run (q43.run i)))))) => fun (x114 : Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) => @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (Finset (Fin (q6 (q13.run (q18.run
                          (q25.run (q43.run i))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable
                          (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩))) x114)
                          (@Finset.decidableMem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b)) x114 (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))))
                          (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin
                          (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩)))) ((q44 i).1 x113 x114) false) q89 q87 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@isnd._proof_1 Vertex Vertex z) _ (@Transfer.Prog.models_push _ _ _ _ _ z _ q44 q64 q45) :); have q92 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ =>
                          ρ.1.2) Vertex (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q46 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                          Type) q8 Transfer.Prog.empty q46) Vertex) q49) (isnd z) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (⟨⟨PUnit.unit, Fin (q2 (q13.run (q18.run (q25.run
                          (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run
                          (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩) (fun (x117 : Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i)))))) => fun
                          (x118 : Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) => @ite Bool (@Membership.mem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) _
                          (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run
                          (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩))) x118) (@Finset.decidableMem (Fin (q6
                          (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b)) x118 (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run
                          (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run
                          (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩)))) ((q44 i).1 x117 x118) false)) (fun i => (q44 i).2) q90 q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q46 Vertex q49
                          (isnd z)) _ q92 :); have q94 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) World (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                          (fun ρ => ρ.1.2 → ρ.2) (Arr World Vertex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty World) Vertex) (pad S)) q50 (fun i =>
                          ⟨⟨⟨PUnit.unit, (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) × (Fin (q2 (q13.run (q18.run
                          (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool)⟩, Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run
                          (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool⟩, fun z r i_1 => if i_1 ∈ q14 (q18.run (q25.run (q43.run i))) then z.1 r i_1 else z.2 r (DFunLike.coe (Core.slot (q14
                          (q18.run (q25.run (q43.run i))))) i_1)⟩) (fun (i : ShelfModel.Sample) => @Prod.mk (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run
                          (q25.run (q43.run i))))) → Bool) (Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i))))) → Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))) → Bool) (fun
                          (x119 : Fin (q2 (q13.run (q18.run (q25.run (q43.run i))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run i)))))) => fun (x120 : Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) => @ite Bool (@Membership.mem (Fin
                          (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) _ (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin
                          (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run
                          (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩))) x120) (@Finset.decidableMem (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b)) x120
                          (@Union.union (Finset (Fin (q6 (q13.run (q18.run (q25.run (q43.run i))))))) (@Finset.instUnion (Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q14 (q18.run
                          (q25.run (q43.run i)))) (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q6 (q13.run (q18.run (q25.run (q43.run i)))))⟩, q19 (q25.run (q43.run i))⟩, q26 (q43.run i)⟩)))) ((q44 i).1 x119 x120) false)
                          ((q44 i).2)) q75 q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 World Vertex (pad S) q50) _ q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 World Vertex (pad S) z) _
                          (@Transfer.Prog.models_push _ _ _ _ _ z _ q44 q75 q45) :); have q97 := (Transfer.tr_eq _ _ (ieval (pad S) q50) (ieval (pad S) z) _ _ q95 q96 :);
                          have q101 : (∀ (q98 : ShelfModel.Sample), @Eq (Fin (q2 (q13.run (q18.run (q25.run (q43.run q98))))) × Fin (q4 (q13.run (q18.run (q25.run (q43.run q98))))) → Fin (q6 (q13.run (q18.run (q25.run
                            (q43.run q98))))) → Bool) ((fun (z : Prod (Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) → Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98))))) → Bool) (Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) → Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) → Bool)) (r : Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (i : Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25
                            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) => @ite Bool (@Membership.mem (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Finset (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (@SetLike.instMembership (Finset (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run
                            (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run
                            (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (@Finset.instSetLike (Fin (q6
                            (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))))) (q14
                            (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))) i) (@Finset.decidableMem (Fin (q6
                            (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))
                            (instDecidableEqFin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) i (q14 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98))))) (@Prod.fst (Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) → Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) → Bool) (Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) → Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) → Bool) z r i) (@Prod.snd (Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) → Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) → Bool) (Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) → Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) → Bool) z r (@DFunLike.coe (Equiv.Perm (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run
                            (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run
                            (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (fun (x : Fin (q6 (@Reidx.run q1 q13
                            (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) => Fin (q6 (@Reidx.run q1 q13
                            (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (@EquivLike.toFunLike
                            (Equiv.Perm (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (@Equiv.instEquivLike (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))))) (@Core.slot (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25
                            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) (q14 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) i))) (@Prod.mk (Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25
                            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25
                            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) → Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25
                            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) → Bool) (Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) → Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) → Bool) (fun (r : Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18
                            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18
                            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (i : Fin (q6 (@Reidx.run q1 q13 (@Reidx.run
                            (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) => @ite Bool (@Membership.mem (Fin (q6
                            (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Finset (Fin
                            (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))))
                            (@SetLike.instMembership (Finset (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (@Finset.instSetLike (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))))) (@Union.union (Finset (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (@Finset.instUnion (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18
                            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) fun (a b : Fin (q6 (@Reidx.run q1 q13 (@Reidx.run
                            (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) => Classical.propDecidable (@Eq (Fin (q6
                            (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) a b)) (q14
                            (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))) (@Set.Finite.toFinset (Fin (q6
                            (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (@compl (Set
                            (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))))
                            (@Set.instCompl (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (@SetLike.coe (Finset (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (@Finset.instSetLike (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (q19 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) (oppSet._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) =>
                            Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) => Finite ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun
                            (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run
                            (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (q19 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))) (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) i)
                            (@Finset.decidableMem (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (fun (a b : Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) => Classical.propDecidable (@Eq (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) a b)) i (@Union.union (Finset (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18
                            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (@Finset.instUnion (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run
                            (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) fun (a b : Fin (q6 (@Reidx.run q1 q13
                            (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) => Classical.propDecidable (@Eq
                            (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) a b)) (q14 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98)))) (@Set.Finite.toFinset (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (@compl (Set (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25
                            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (@Set.instCompl (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (@SetLike.coe (Finset (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18
                            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18
                            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (@Finset.instSetLike (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run
                            (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (q19 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) (oppSet._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
                            (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) =>
                            Finite ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin
                            (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (q19
                            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))) (q26 (@Reidx.run (@Reidx.stage (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25) q43 q98))))))) (@Prod.fst (Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) → Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) → Bool) (Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) → Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) → Bool) (q44 q98) r i) false) (@Prod.snd (Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) → Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run (@Reidx.stage
                            (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) → Bool) (Prod (Fin (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) (Fin (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98)))))) → Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 (@Reidx.run
                            (@Reidx.stage (@Reidx.stage q1 q13) q18) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q18) q25) q43 q98))))) → Bool) (q44 q98)))) ((fun z r i => if i ∈ q14 (q18.run (q25.run
                            (q43.run q98))) then z.1 r i else z.2 r (DFunLike.coe (Core.slot (q14 (q18.run (q25.run (q43.run q98))))) i)) (q44 q98))) := (fun (q98 : ShelfModel.Sample) => let q99 := (q18.run (q25.run (q43.run q98)) :); (q0
                          (q2 (q13.run q99)) (q4 (q13.run q99)) _ (q14 q99) (q19 (q25.run (q43.run q98))) (q26 (q43.run q98)) (q44 q98) :) :); (Transfer.doneBase q43.stage _ (Transfer.finish _ _ q97 q101) :) :);
                          (Transfer.discharge _ _ World _ _ q42 q103 :) :); (Transfer.dischargeProof _ _ _ (id (instHFiniteHFin cols)) _ (Transfer.tr_fact (IsHFinite Col) _ q24) q104 :) :); (Transfer.discharge _ _ Mask _ _ q17 q106 :) :);
                          (Transfer.discharge _ _ Mask _ _ q12 q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q110 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q112 :)
                        exact Transfer.doneClose _ _ q114); clear S z; intro capture capture capture S capture capture z); funext r i
      by_cases iS : i ∈ S <;> simp [iS]
    simp [a]
  · intro t w; funext S z; rw [← e,wipe_idem,e]
  · intro t l w S z
    have clear (T) (m : T ⊆ past (t+1) \ past t) :
        Z t (ipair (wipe (t+1) w) (ipair (S ∪ T) (blank S z))) = Y t w (S ∪ T) z := by
      have a : blank (S ∪ T) = blank S :=
        blank_join (fun i d b => deck_clear d _ (HFinset.mem_sdiff.mp (m b)).1)
      change Y t _ _ _ = _
      rw [← e, wipe_step,a,blank_sq,← a,e]
    simpa only [ifst_ipair,isnd_ipair,peek_step,clear _ (blocks t (peek t w)).1,
      clear _ (blocks t (peek t w)).2.1] using step t l (ipair w (ipair S z))
