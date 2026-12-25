-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Program

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open HX

namespace Runs
variable {I P : NSA.Obj.{0}} {V : (C z).Obj}

/-- Compiling a lattice schematic onto clamped inputs. -/
theorem compile [tp : Testable P] {f : P → (I → V.Sub) → V.Sub}
    (h : HX.Obj.Schematic f) :
    Runs (fun p x => (f p (fun i => V.hull (x i))).zone) := by
  induction h generalizing tp with
  | read h =>
    exact ((read h).inf (const (u := fun _ => V.num) (by exact fun I => plot_fun fun J r x a => legal_auto V.num J))).sup
      (const (u := fun _ => V.den) (by exact fun I => plot_fun fun J r x a => legal_auto V.den J))
  | const h => exact const (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Obj.Sub.legal_zone J) (legal_auto V J)) (Plot.app (h J) ‹Plot x›))
  | inf _ _ a b => exact a.inf b
  | sup _ _ a b => exact a.sup b
  | @join P J _ f h ih =>
    have lf := h.legal
    refine output (((many (fun p i x => (f p i (fun j => V.hull (x j))).zone) ih).image
      (codiag J V.wire)).sup (const (u := fun _ => V.den) (by exact fun I => plot_fun fun J r x a => legal_auto V.den J))) ?_
    intro p x hx
    have k : Legal (fun i => f p i (fun j => V.hull (x j))) := by
      let g := fun y : P ×ᵢ J => f (ifst y) (isnd y)
      have : Legal g := lf
      have : Legal (fun i => g (ipair p i) (fun j => V.hull (x j))) := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (this J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)
                                                                            (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto
                                                                            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) P (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) J) p) J_1) ‹Plot x_1›))) (plot_fun fun J r x_2 a => Plot.app
        (Plot.app (Obj.legal_hull J) (legal_auto V J)) (Plot.app (hx J) ‹Plot x_2›))
      simpa [g] using this
    beta_reduce
    rw [HX.Obj.Sub.join_eq k,Hom.codiag, Descends.zone_image,HX.Obj.Sub.zone_pi (hA := by exact fun I => plot_fun fun J_1 r x a => legal_auto V J_1) (hU := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (k J_1) ‹Plot x_1›)]

private theorem trace_stamps (N : ℕˢ) {T : NSA.Obj}
    (k : (HFin (N+1) ×ᵢ I) ⟶ᵢ ((I ⟶ᵢ T) ⟶ᵢ T)) (s : I ⟶ᵢ T) :
    ∃ t : ℕˢ ⟶ᵢ (I ⟶ᵢ T), t 0 = s ∧
      ∀ (n : HFin (N+1)), hval n < N → ∀ i,
        t (hval n+1) i = k (ipair n i) (t (hval n)) := by
  (suffices q0 : ∀ {I : Type} {T : Type u_1} (s : I → T) (N : ℕ) (k : Fin (N + OfNat.ofNat (nat_lit 1)) × I → (I → T) → T), ∃ (t : ℕ → I → T), t (OfNat.ofNat (nat_lit 0)) = s ∧ ∀ (n : Fin (N + OfNat.ofNat
     (nat_lit 1))), n.val < N → ∀ (i : I), t (n.val + OfNat.ofNat (nat_lit 1)) i = k (n, i) (t n.val) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := GermKit.U.standard (Type u_1)
      let q14 := NSA.Arr I T
      let q20 := N + 1
      let q23 := HFin q20
      let q27 := ProdObj q23 I
      let q32 := NSA.Arr q14 T
      let q38 := NSA.Arr q27 q32
      let q46 := NSA.Arr (fixed ℕ) q14
      have q138 := fun (q1 : ShelfModel.Stage) => have q136 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q134 := (fun (q5 : ShelfModel.Sample → Type u_1) (q6 : Rep q1 T q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ T _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q9 :); have q133 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → q5 (q11.run i)) (q13 : Rep q11.stage s q12) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ q14 _
        (fun i => q2 (q11.run i) → q5 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q7 _ T _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
        (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11)) (@Rep.reidx q1 q7 _ T q5 q6 q11))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ T _ (fun i => q5 (q11.run i)) q29 (Rep.reidx q6 q11) :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q131 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q11.stage N q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q15
        (@Transfer.Prog.models_empty q11.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q17 (@Transfer.tr_std q11.stage ℕ 1) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat N 1) _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q15 i + 1) (@Transfer.Prog.models_empty q11.stage) q19 :); have q22 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => Fin (q15 i + 1)) (@Transfer.Prog.models_empty q11.stage) q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ I _ (fun i => q2 (q11.run i)) q24 (Rep.reidx q3 q11) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => Fin
        (q15 i + 1) × q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q26 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ q32 _ (fun i => (q2 (q11.run i) → q5 (q11.run i)) → q5 (q11.run i)) q28 q31 :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q130 := (fun (q35 : Reidx q11.stage) (q36 : (i : ShelfModel.Sample) → Fin (q15 (q35.run i) + 1) × q2 (q11.run (q35.run i)) → (q2 (q11.run
        (q35.run i)) → q5 (q11.run (q35.run i))) → q5 (q11.run (q35.run i))) (q37 : Rep q35.stage k q36) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q35.stage)
        (@Transfer.tr_std q35.stage Type ℕ) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q11.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q3 q11) q35) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ T _ (fun i => q5 (q11.run (q35.run i))) q40 (Rep.reidx (Rep.reidx q6 q11) q35) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ q14 _ (fun i => q2 (q11.run (q35.run i)) → q5 (q11.run (q35.run i))) q39 q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :);
        have q124 := (fun (q45 : NSA.Obj.El q46) (q47 : Reidx q35.stage) (q48 : (i : ShelfModel.Sample) → ℕ → q2 (q11.run (q35.run (q47.run i))) → q5 (q11.run (q35.run (q47.run i)))) (q49 : Rep q47.stage q45 q48) =>
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q47.stage) (@Transfer.tr_std q47.stage Type ℕ) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
        (fun i => q2 (q11.run (q35.run (q47.run i)))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q35) q47) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ T _ (fun i => q5 (q11.run
        (q35.run (q47.run i)))) q51 (Rep.reidx (Rep.reidx (Rep.reidx q6 q11) q35) q47) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ q14 _
        (fun i => q2 (q11.run (q35.run (q47.run i))) → q5 (q11.run (q35.run (q47.run i)))) q50 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q46 _ q45 _ q48 q54 q49 :); have q56 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) (fixed ℕ) _ 0 _ (fun i => 0) q55 (@Transfer.tr_std q47.stage ℕ 0) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q14 q45 0) _ q56 :); have q58 := (Transfer.tr_eq _ _
        (ieval q45 0) _ _ _ q57 (@Rep.reidx _ q14 _ s _ (@Rep.reidx _ q14 _ s q12 q13 q35) q47) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q15 (q35.run (q47.run i)))
        (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q16 q35) q47) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q59 (@Transfer.tr_std q47.stage ℕ 1) :);
        have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q15 (q35.run (q47.run i)) + 1)
        (@Transfer.Prog.models_empty q47.stage) q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q62 :);
        have q122 : (∀ (q64 : NSA.Obj.El q23) (q65 : Reidx q47.stage) (q66 : (i : ShelfModel.Sample) → Fin (q15 (q35.run (q47.run (q65.run i))) + OfNat.ofNat (nat_lit 1))), Rep q65.stage (α := fun (i : ShelfModel.Sample) => Fin (q15
          (q35.run (q47.run (q65.run i))) + OfNat.ofNat (nat_lit 1))) q64 q66 → Transfer.Tr q65.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℕ) × ℕ) (fun (ρ : (_ : (_ : Unit) × ℕ) × ℕ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ).snd
          (β := fun (ρ : Unit) => ℕ) < ρ.snd (β := fun (ρ : (_ : Unit) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : Unit) × ℕ) (fun (ρ : (_ : Unit) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push Unit (fun (ρ : Unit) => ℕ) (fixed ℕ) Transfer.Prog.empty
          (hval q64)) N) → ∀ (x : NSA.Obj.El I), ieval (ieval q45 (hval q64 + OfNat.ofNat (nat_lit 1))) x = ieval (ieval k (ipair q64 x)) (ieval q45 (hval q64))) fun (i : ShelfModel.Sample) => LT.lt (α := ℕ) (Sigma.snd (β := fun
          (ρ : Unit) => ℕ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q66 i).val) (q15 (q35.run (q47.run (q65.run i)))))) : ℕ) (Sigma.snd (β := fun
          (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q66 i).val) (q15 (q35.run (q47.run (q65.run i))))) : ℕ) → ∀ (y : q2 (q11.run (q35.run (q47.run (q65.run i))))), q48
          (q65.run i) ((q66 i).val + OfNat.ofNat (nat_lit 1)) y = q36 (q47.run (q65.run i)) (q66 i, y) (q48 (q65.run i) (q66 i).val)) := (fun (q64 : NSA.Obj.El q23) (q65 : Reidx q47.stage) (q66 : (i : ShelfModel.Sample) → Fin (q15 (q35.run
        (q47.run (q65.run i))) + 1)) (q67 : Rep q65.stage q64 q66) => have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ N _ _ (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx _ _ _ N _ (Rep.reidx (Rep.reidx q16 q35) q47) q65)) (@Transfer.tr_std _ ℕ _)) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _
        (fun i => q15 (q35.run (q47.run (q65.run i))) + 1) (@Transfer.Prog.models_empty q65.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q23 _ q64 _ q66 q69 q67 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 q20 q64) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q64) _ (fun i => (q66 i).val) (@Transfer.Prog.models_empty q65.stage) q71 :); have q73 := (Rep.reidx (Rep.reidx
        (Rep.reidx q16 q35) q47) q65 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q15 (q35.run (q47.run (q65.run i)))) q72 q73 :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q74 :); have q76 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q35) q47) q65 :); let q81 := (ieval q45 (hval q64 + 1) :); have q84 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q11) q35) q47) q65 :);
        have q120 := (fun (q77 : NSA.Obj.El I) (q78 : Reidx q65.stage) (q79 : (i : ShelfModel.Sample) → q2 (q11.run (q35.run (q47.run (q65.run (q78.run i)))))) (q80 : Rep q78.stage q77 q79) => have q82 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q78.stage) (@Transfer.tr_std q78.stage Type ℕ) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q11.run (q35.run (q47.run
        (q65.run (q78.run i)))))) (@Transfer.Prog.models_empty q78.stage) (@Rep.reidx _ q4 _ I _ q76 q78) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ T _ (fun i => q5 (q11.run (q35.run (q47.run (q65.run
        (q78.run i)))))) q83 (Rep.reidx q84 q78) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ q14 _ (fun i => q2 (q11.run (q35.run
        (q47.run (q65.run (q78.run i))))) → q5 (q11.run (q35.run (q47.run (q65.run (q78.run i)))))) q82 q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q46 _ q45 _ (fun i => q48 (q65.run (q78.run i))) q87
        (@Rep.reidx _ q46 _ q45 _ (@Rep.reidx _ q46 _ q45 q48 q49 q65) q78) :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ N _ _ (@Transfer.Prog.models_empty q78.stage) (@Rep.reidx _ _ _ N _ q73 q78)) (@Transfer.tr_std _ ℕ _)) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q15 (q35.run (q47.run
        (q65.run (q78.run i)))) + 1) (@Transfer.Prog.models_empty q78.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q23 _ q64 _ (fun i => q66 (q78.run i)) q90 (@Rep.reidx _ q23 _ q64 q66 q67 q78) :);
        have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q20 q64) _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q64) _ (fun i => (q66 (q78.run i)).val)
        (@Transfer.Prog.models_empty q78.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q93 (@Transfer.tr_std q78.stage ℕ 1) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat (hval q64) 1) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ (hval q64 + 1) _ (fun i => (q66 (q78.run i)).val + 1) q88 q95 :);
        have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q14 q45 (hval q64 + 1)) _ q96 :); have q98 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Type u_1) (fun ρ => ρ.1.2 → ρ.2) q14
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type u_1) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) T) q81 (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q35.run (q47.run (q65.run (q78.run i)))))⟩, q5
        (q11.run (q35.run (q47.run (q65.run (q78.run i)))))⟩) (fun i => q48 (q65.run (q78.run i)) ((q66 (q78.run i)).val + 1)) q85 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q77 _ q79 q98 q80 :);
        have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I T q81 q77) _ q99 :); have q101 := (@ieval._proof_1 q14 T (ieval k (ipair q64 q77)) (ieval q45 (hval q64)) :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q23 _ (fun i => Fin (q15 (q35.run (q47.run (q65.run (q78.run i)))) + 1)) (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q90) :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ I _ (fun i => q2 (q11.run (q35.run (q47.run (q65.run (q78.run i)))))) q102 (Rep.reidx q76 q78) :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q27 _ (fun i => Fin (q15 (q35.run (q47.run (q65.run (q78.run i)))) + 1) × q2 (q11.run (q35.run (q47.run (q65.run (q78.run i)))))) (@Transfer.Prog.models_empty q78.stage) q104 :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ q14 _ (fun i => q2 (q11.run (q35.run (q47.run (q65.run (q78.run i))))) → q5 (q11.run (q35.run (q47.run (q65.run (q78.run i))))))
        (@Transfer.Prog.models_empty q78.stage) q86 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ T _ (fun i => q5 (q11.run (q35.run (q47.run (q65.run (q78.run i)))))) q106 (Rep.reidx q84 q78) :);
        have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ q32 _ (fun i => (q2 (q11.run (q35.run (q47.run (q65.run (q78.run i))))) → q5 (q11.run
        (q35.run (q47.run (q65.run (q78.run i)))))) → q5 (q11.run (q35.run (q47.run (q65.run (q78.run i)))))) q105 q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q38 _ k _ (fun i => q36 (q47.run (q65.run
        (q78.run i)))) q109 (@Rep.reidx _ q38 _ k _ (@Rep.reidx _ q38 _ k _ (@Rep.reidx _ q38 _ k q36 q37 q47) q65) q78) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q23 _ q64 _ (fun i => q66 (q78.run i)) q103
        (@Rep.reidx _ q23 _ q64 q66 q67 q78) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q77 _ q79 q111 q80 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q23 I q64 q77) _ q112 :);
        have q114 := (@Transfer.Prog.models_push q78.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type u_1) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q27 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type u_1) (fun ρ => ρ.1.2 → ρ.2) q38
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type u_1) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q27) q32) k) (ipair q64 q77) (fun i => ⟨⟨⟨PUnit.unit, Fin (q15 (q35.run (q47.run (q65.run
        (q78.run i)))) + 1) × q2 (q11.run (q35.run (q47.run (q65.run (q78.run i)))))⟩, (q2 (q11.run (q35.run (q47.run (q65.run (q78.run i))))) → q5 (q11.run (q35.run (q47.run (q65.run (q78.run i)))))) → q5 (q11.run (q35.run (q47.run
        (q65.run (q78.run i)))))⟩, q36 (q47.run (q65.run (q78.run i)))⟩) (fun i => (q66 (q78.run i), q79 i)) q110 q113 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 q32 k (ipair q64 q77)) _ q114 :);
        have q116 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_1) (fun ρ => ρ.1.2 → ρ.2) q32 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_1) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q7 Transfer.Prog.empty q14) T) (ieval k (ipair q64 q77)) (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q35.run (q47.run (q65.run (q78.run i))))) → q5 (q11.run (q35.run (q47.run (q65.run
        (q78.run i)))))⟩, q5 (q11.run (q35.run (q47.run (q65.run (q78.run i)))))⟩) (fun i => q36 (q47.run (q65.run (q78.run i))) (q66 (q78.run i), q79 i)) q107 q115 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
        (fixed ℕ) q14 q45 (hval q64)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q88 q92) :); have q118 := (@Transfer.Prog.models_push q78.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_1) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q14
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_1) (fun ρ => ρ.1.2 → ρ.2) q32 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_1) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u_1) q7 Transfer.Prog.empty q14) T) (ieval k (ipair q64 q77))) (ieval q45 (hval q64)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q35.run (q47.run (q65.run (q78.run i))))) → q5 (q11.run (q35.run (q47.run (q65.run (q78.run i)))))⟩, q5
        (q11.run (q35.run (q47.run (q65.run (q78.run i)))))⟩, q36 (q47.run (q65.run (q78.run i))) (q66 (q78.run i), q79 i)⟩) (fun i => q48 (q65.run (q78.run i)) (q66 (q78.run i)).val) q116 q117 :); (Transfer.tr_eq _ _ (ieval q81 q77) (ieval
        (ieval k (ipair q64 q77)) (ieval q45 (hval q64))) _ _ q100 (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q118) :) :); have q121 := (@Transfer.tr_all q65.stage I (fun i => q2 (q11.run (q35.run (q47.run (q65.run i))))) (fun i =>
        ieval q81 i = ieval (ieval k (ipair q64 i)) (ieval q45 (hval q64))) (fun i i_1 => q48 (q65.run i) ((q66 i).val + 1) i_1 = q36 (q47.run (q65.run i)) (q66 i, i_1) (q48 (q65.run i) (q66 i).val)) q76 q120 :);
        (Transfer.tr_arrow _ _ _ _ q75 q121 :) :); have q123 := (@Transfer.tr_all q47.stage q23 (fun i => Fin (q15 (q35.run (q47.run i)) + 1)) (fun n => hval n < N → ∀ (i : NSA.Obj.El I), ieval (ieval q45 (hval n + 1)) i = ieval (ieval k
        (ipair n i)) (ieval q45 (hval n))) (fun i n => n.val < q15 (q35.run (q47.run i)) → ∀ (i_1 : q2 (q11.run (q35.run (q47.run i)))), q48 i (n.val + 1) i_1 = q36 (q47.run i) (n, i_1) (q48 i n.val)) q63 q122 :);
        (Transfer.tr_and _ _ _ _ q58 q123 :) :); have q125 := (@Transfer.tr_ex q35.stage q46 (fun i => ℕ → q2 (q11.run (q35.run i)) → q5 (q11.run (q35.run i))) (fun t =>
        ieval t 0 = s ∧ ∀ (n : NSA.Obj.El q23), hval n < N → ∀ (i : NSA.Obj.El I), ieval (ieval t (hval n + 1)) i = ieval (ieval k (ipair n i)) (ieval t (hval n))) (fun i t => t 0 = q12 (q35.run i) ∧ ∀ (n : Fin (q15
        (q35.run i) + 1)), n.val < q15 (q35.run i) → ∀ (i_1 : q2 (q11.run (q35.run i))), t (n.val + 1) i_1 = q36 i (n, i_1) (t n.val)) q44 q124 :); have q128 := (fun (q126 : ShelfModel.Sample) => @q0 (q2 (q11.run (q35.run q126))) (q5
        (q11.run (q35.run q126))) (q12 (q35.run q126)) (q15 (q35.run q126)) (q36 q126) :); (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q125 q128) :) :); (Transfer.discharge _ _ q38 _ _ q34 q130 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q131 :) :); (Transfer.discharge _ _ q14 _ _ q10 q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q134 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q136 :)
      exact Transfer.doneClose _ _ q138); clear I trace_stamps N T k s; intro I T s N k)
  refine ⟨Nat.rec s (fun n t => if h : n < N+1 then fun i => k (⟨n,h⟩,i) t else t),rfl,?_⟩
  intro n _ i
  have succ (t : I → T) : (if h : n.val < N+1 then fun j => k (⟨n,h⟩,j) t else t) i =
      k (n,i) t := by rw [dif_pos n.isLt]
  exact succ (@Nat.rec (fun _ => I → T) s _ n.val)

private theorem hull_eq (W : V.Sub) : V.hull W.zone = W := by
  apply HX.Obj.Sub.zone_injective
  exact Eq.trans (congrArg (· ⊔ V.den) (inf_eq_left.mpr W.hi)) (sup_eq_left.mpr W.lo)

private def cap (N : ℕˢ) (c k : ℝˢ) (t : ℕˢ) : ℝˢ :=
  c + (min t N : ℕˢ) * k

end Runs
open Runs

set_option maxHeartbeats 4000000 in
/-- Iterate by internal recursion on stamps. Internal induction checks
validity following depth schedule (not checking semantic values internally). -/
theorem idc (V : (C z).Obj) (N : ℕˢ) (lt : (N:ℝˢ) ≼ z.A) : V.IDC N := by
  intro I tp x hx f hf
  have : z.G.Small (HFin (N+1)) :=
    ⟨by (suffices q0 : ∀ (x11 : ℕ), @Finite (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x11 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
            set_option backward.isDefEq.respectTransparency false in
            have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :);
              have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ q5 :);
              have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :);
              have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (N + 1)) _ (fun i => Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ =>
              Finite ρ.2) _ _ q9 :); have q11 := (Transfer.tr_fact (IsHFinite (HFin (N + 1))) _ q10 :); have q13 := (Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => q0 (q2 q12)) :); (Transfer.doneBase q1 _ q13 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
            exact Transfer.doneClose _ _ q16); clear N lt; intro N); infer_instance,
     by rw [show (hcard (HFin (N+1)) : ℝˢ) = (N:ℝˢ)+1 from by (suffices q0 : ∀ (x11 : ℕ), @Eq ℝ (@Nat.cast ℝ _ (@Nat.card (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x11 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))) (Nat.cast x11 + 1) from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  let q4 := N + 1
                                                                  let q5 := hcard (HFin q4)
                                                                  have q15 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast N) 1
                                                                  have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                    (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6
                                                                    (@Transfer.tr_std q1 ℕ 1) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    ℕ) (fixed ℕ) _ q4 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :);
                                                                    have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin q4) _ (fun i => Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q10 :);
                                                                    have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (HFin q4)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.card
                                                                    (Fin (q2 i + 1))) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q5) _ q13 :);
                                                                    have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast N) _ q6 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                                    (hnatCast N) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q17
                                                                    (@Transfer.tr_std q1 ℝ 1) :); have q19 := (Transfer.tr_eq _ _ (hnatCast q5) _ _ _ q14 (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q18) :); have q21 := (Transfer.finish _ _ q19
                                                                    (fun (q20 : ShelfModel.Sample) => q0 (q2 q20)) :); (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                                                  exact Transfer.doneClose _ _ q24); clear N lt; intro N); simp]; (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                   let q2 : (Hy ℝ) := hnatCast N + 1
                                                                                                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                                                   let q6 := Tropic.Step.one q5
                                                                                                                                   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _
                                                                                                                                     (Tropic.Step.of_zero _ _ true q3)
                                                                                                                                   let q10 := Tropic.Step.two q5
                                                                                                                                   let q11 := Tropic.Op.sub q5 (Input.J z) (Input.l z)
                                                                                                                                   let q12 := Tropic.Op.sub q5 (Input.l z) (Input.L z)
                                                                                                                                   let q13 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast N) fun h => z.A)) (Tropic.fork q5 5
                                                                                                                                     (Tropic.fork q5 4 (fun h => Input.J z) fun h => Input.L z) (Tropic.fork q5 6 (fun h => q11)
                                                                                                                                     (Tropic.fork q5 7 (fun h => Input.l z) fun h => q12))) }
                                                                                                                                   have q14 := Tropic.spot_intro q5 q13 2 (hnatCast N) 13 rfl rfl
                                                                                                                                   have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q5 q13 1 q2 13 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q2)
                                                                                                                                   have q16 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                                                                                                   have q26 := Tropic.spot_intro q5 q13 4 (Input.J z) 13 rfl rfl
                                                                                                                                   have q29 := Tropic.spot_intro q5 q13 5 (Input.L z) 13 rfl rfl
                                                                                                                                   have q30 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                                                                                                   have q32 := Tropic.spot_intro q5 q13 7 (Input.l z) 13 rfl rfl
                                                                                                                                   have q33 := Tropic.Lin.radd q5 q13 q11 (Tropic.Pack.spot (Nat.pow 13 6))
                                                                                                                                     (Tropic.spot_intro q5 q13 6 q11 13 rfl rfl) (Input.l z) (Tropic.Pack.spot (Nat.pow 13 7)) q32 (Input.J z)
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 13 4)) q26 (Tropic.Op.subRow q5 (Input.J z) (Input.l z))
                                                                                                                                   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 8 q12 13 rfl rfl) _ _ q29 _ _ q32
                                                                                                                                     (Tropic.Op.subRow q5 (Input.l z) (Input.L z))
                                                                                                                                   have q35 := Tropic.Lin.rzPlus q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6))
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q33
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) q34
                                                                                                                                   have q36 := And.left (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                                                                                                   have q37 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 (Input.J z) (Input.l z)) q36
                                                                                                                                   have q38 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ (Tropic.spot_intro q5 q13 6 q11 13 rfl rfl) q37
                                                                                                                                   have q39 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Input.J z) _ q35) (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 13 6))) q38
                                                                                                                                   have q41 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 (Input.l z) (Input.L z))
                                                                                                                                     (And.left q30)
                                                                                                                                   have q42 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ (Tropic.spot_intro q5 q13 8 q12 13 rfl rfl) q41
                                                                                                                                   have q46 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                                   have q47 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Input.J z) q6) (Iff.refl (¬Grow 2 (Input.J z) 1)) (@And.left _ _
                                                                                                                                     (@Input.j_size z))
                                                                                                                                   have q48 := fun (q44 : Tropic.Good q5 true true (Input.J z)) => have q45 := (Tropic.Step.sign_zero q5
                                                                                                                                     (Input.J z) (@And.left _ _ (@And.right _ _ (@Input.j_size z))) q44 :);
                                                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q47 q45 :)
                                                                                                                                   have q50 := fun (q31 : ¬Tropic.Promo q5 true (Input.J z) (Input.L z)) =>
                                                                                                                                     have q40 := (Tropic.Lin.ofNotPromo q5 q13 (Input.J z) true (Input.L z) (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 13 5)) q29 q31 :); have q43 := (Tropic.Lin.plus q5 q13 true (Input.J z) (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 13 5))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) q42 :);
                                                                                                                                     (Tropic.Lin.finish q5 q13 true (Input.J z) true (Tropic.Pack.spot (Nat.pow 13 4)) q26 (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                        (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                        (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q43) 0
                                                                                                                                        (@Tropic.checked q5 q13 _ 13 rfl rfl) q48 :)
                                                                                                                                   have q51 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50)
                                                                                                                                   have q52 := Tropic.Step.cmp_link _ q10 _ _ q51 (Tropic.Step.cmp_z _ _ _ _ q47)
                                                                                                                                   have q53 := Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl)
                                                                                                                                     (And.right q30) q52 (Tropic.Mag.rootMark q5 (Scale.v z.G))
                                                                                                                                   have q56 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 13 1)))))))) 13 rfl rfl
                                                                                                                                   have q58 := fun (q1 : ¬Scale.Mod z.G q2) => have q19 := (fun (q17 : Tropic.Cmp q5 q10 q2 q6) =>
                                                                                                                                     Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q13 _ _ q6 _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl) q2 _
                                                                                                                                     (Tropic.spot_intro q5 q13 1 q2 13 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 q13 _ q10 q2 _
                                                                                                                                     (Tropic.spot_intro q5 q13 1 q2 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl) q17
                                                                                                                                     (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q13 _ 13 rfl rfl)) :);
                                                                                                                                     have q20 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl) q19 :);
                                                                                                                                     have q23 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast N)) => have q21 := (Tropic.Lin.plus q5 q13 false q2
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 13 0)) q20 (Tropic.Pack.spot (Nat.pow 13 2))
                                                                                                                                     (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q9) :); (Tropic.Lin.finish _ _ _ _ false _
                                                                                                                                     (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q21) 0
                                                                                                                                     (@Tropic.checked q5 q13 _ 13 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) :) :);
                                                                                                                                     have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z q5
                                                                                                                                     (Scale.v z.G) q2 q6 q1) :); have q25 := (Tropic.Mag.weak _ _ _ q10 _ _ q14 _ _
                                                                                                                                     (Tropic.spot_intro q5 q13 3 z.A 13 rfl rfl) lt q24 (Tropic.Mag.twoMark q5 (Scale.v z.G)) :);
                                                                                                                                     have q27 := (Tropic.Step.cmp_link q5 q10 (hnatCast N) z.A lt q24 :); have q28 := (Tropic.Mag.strong _ _
                                                                                                                                     (Scale.v z.G) _ _ _ (Tropic.spot_intro q5 q13 3 z.A 13 rfl rfl) _ _ q26 (@Iff.mp _ _ (@Iff.refl _)
                                                                                                                                     (@And.right _ _ (@Input.age_size z))) q27 :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _
                                                                                                                                     (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q10 _ _ q26 _ _ q29 q51
                                                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q5 (Scale.v z.G))) _
                                                                                                                                     (@Tropic.Mag.weak q5 q13 _ q10 q2 _ (Tropic.spot_intro q5 q13 1 q2 13 rfl rfl) _ _ q14
                                                                                                                                     (Classical.byContradiction q23) (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) (Tropic.Mag.twoMark q5
                                                                                                                                     (Scale.v z.G)))) :); have q55 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q25 _ q28) _ q54 :);
                                                                                                                                     have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q5 q13 1 q2 13 rfl rfl) q1 q8 _ q55 q56 :); (Tropic.Mag.finish _ _ q57 :)
                                                                                                                                   exact Classical.byContradiction q58)⟩
  have a : HX.Obj.Schematic (fun p : HFin (N+1) ×ᵢ I => f (hval (ifst p)) (isnd p)) := by
    simpa using hf.reindex (a:= fun p => ipair (hval (ifst p)) (isnd p)) (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2)
                                                                               (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) I) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (N + 1)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (HFin (N + 1))) I) J) ‹Plot x›))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (HFin (N + 1))) I) J) ‹Plot x›))))
  obtain ⟨m,k,r,hm,hk,run⟩ := compile a
  obtain ⟨M,s,hs,y⟩ := Stamp.present (U := fun i => (x i).zone) (by exact fun I_1 => plot_fun fun J r x a => legal_auto V.wire J)
    (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Obj.Sub.legal_zone J) (legal_auto V J)) (Plot.app (hx J) ‹Plot x_1›))
  obtain ⟨t,z0,step⟩ := trace_stamps N r (opack s)
  let c := max m (z.A * M)
  let d := cap N c k
  have bounds (n) : m ≤ d n ∧ d n ≼ z.A := by
    unfold d cap c
    have : 0 ≤ (min n N : ℕˢ) ∧ ((min n N : ℕˢ) : ℝˢ) ≤ (N:ℝˢ) := by (suffices q0 : ∀ (x29 : ℕ), ∀ (x30 : ℕ), @And (@LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (min x29 x30)) (@LE.le ℝ _ (Nat.cast (min x29 x30))
                                                                        (Nat.cast x30)) from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         have q26 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                                           (@Transfer.tr_std q1 ℕ 0) :); have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                           (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q22 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 N q4) =>
                                                                           have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                           (@instMinHy._proof_1 ℕ instMinNat n N) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min n N) _ (fun i => min (q2 i) (q4 i)) q6 q9 :);
                                                                           have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min n N) _ (fun i =>
                                                                           min (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (min n N)) _ q12 :);
                                                                           have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min n N)) _ (fun i => Nat.cast (min (q2 i) (q4 i)))
                                                                           (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                                           have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast N) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                                           (hnatCast N) _ (fun i => Nat.cast (q4 i)) q14 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q20 := (fun
                                                                           (q19 : ShelfModel.Sample) => q0 (q2 q19) (q4 q19) :); have q21 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q11 q18) q20 :); (Transfer.doneBase q1 _ q21 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
                                                                         exact Transfer.doneClose _ _ q26); clear N lt this a r run step d n; intro n N); simp
    have : 0 ≤ ((min n N : ℕˢ) : ℝˢ) := by (suffices q0 : ∀ (x30 : ℕ), ∀ (x31 : ℕ), @LE.le ℝ _ 0 (Nat.cast (min x30 x31)) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q21 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                                 have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                 have q17 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 N q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q4 q7 q5 :);
                                                 have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat n N) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min n N) _ (fun i => min (q2 i)
                                                 (q4 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (min n N)) _ q10 :);
                                                 have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min n N)) _ (fun i => Nat.cast (min (q2 i) (q4 i))) q6 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                 ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => q0 (q2 q14) (q4 q14) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q13 q15) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                 (@Transfer.tr_std q1 Type ℕ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                               exact Transfer.doneClose _ _ q21); rename_i qc0; clear N lt qc0 a r run step d n this; intro n N); positivity
    exact ⟨(le_max_left _ _).trans (le_add_of_nonneg_right (mul_nonneg this hk.1)),
      by (set_option backward.isDefEq.respectTransparency false in
          rename_i qi1
          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          let q3 := z.A * Nat.cast M
          let q4 := max m q3
          let q5 : (Hy ℝ) := hnatCast (min n N)
          let q6 := q5 * k
          let q7 := q4 + q6
          have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
          let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
          let q11 := Tropic.Step.one q10
          let q12 := Tropic.Op.sub q10 q11 z.A
          let q13 := Tropic.Op.sub q10 q4 q3
          let q14 := Tropic.Op.sub q10 q5 (hnatCast N)
          let q15 : (Tropic.Basis q10) := { base := 15, env := Tropic.fork q10 6 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => z.A) (Tropic.fork q10 1 (fun h => q7) fun h => q11)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q5)
                                              fun h => k) (Tropic.fork q10 5 (fun h => q6) fun h => hnatCast N))) (Tropic.fork q10 10 (Tropic.fork q10 8 (Tropic.fork q10 7 (fun h => q12) fun h => q13) (Tropic.fork q10 9 (fun h => q3)
            fun h => q4)) (Tropic.fork q10 12 (Tropic.fork q10 11 (fun h => Nat.cast M) fun h => Tropic.Op.sub q10 q4 m) (Tropic.fork q10 13 (fun h => m) fun h => q14))) }
          have q16 := @Iff.mp (1 ≤ z.A) (Tropic.Good q10 true true q12) (Tropic.Op.leSub q10 q11 z.A) (And.left (Input.age_size z))
          have q17 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q10 q15 7 q12 15 rfl rfl) q16
          have q22 := fun (q8 : ¬Tropic.Promo q10 true q11 z.A) => have q18 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q15 0 z.A 15 rfl rfl) q8 :); have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 15 0))) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q17 :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 _ _ q11 _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 7 _ 15 rfl rfl) _ _
            (@Tropic.spot_intro q10 _ 0 _ 15 rfl rfl) q11 _ (@Tropic.spot_intro q10 _ 2 q11 15 rfl rfl) (@Tropic.Op.subRow q10 q11 _))) _ q19 :);
            (Tropic.Lin.finish q10 q15 true q11 true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q10 _ 2 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot
               (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) q20 0
               (@Tropic.checked q10 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q10) :)
          have q23 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22)
          have q26 := fun (q24 : Tropic.Good q10 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q24)
          let q27 := Tropic.Step.two q10
          have q28 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q15 2 q11 15 rfl rfl)
          have q29 := Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q28)
          have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q15 _ (@Tropic.Lin.radd q10 q15 q13 _ (@Tropic.spot_intro q10 q15 8 q13 15 rfl rfl) q3 _ (@Tropic.spot_intro q10 q15 9 q3 15 rfl rfl) q4 _
            (@Tropic.spot_intro q10 q15 10 q4 15 rfl rfl) (@Tropic.Op.subRow q10 q4 q3))) _ (@Tropic.Lin.rzNeg q10 q15 _ (@Tropic.Lin.radd q10 q15 q4 _ (@Tropic.spot_intro q10 q15 10 q4 15 rfl rfl) q6 _
            (Tropic.spot_intro q10 q15 5 q6 15 rfl rfl) q7 _ (Tropic.spot_intro q10 q15 1 q7 15 rfl rfl) rfl))
          have q33 := Tropic.spot_intro q10 q15 11 (Nat.cast M) 15 rfl rfl
          have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 12 _ 15 rfl rfl) m _ (Tropic.spot_intro q10 q15 13 m 15 rfl rfl) q4 _ (@Tropic.spot_intro q10 q15 10 q4 15 rfl rfl)
            (@Tropic.Op.subRow q10 q4 m)) _ (@Tropic.Lin.rzNeg q10 q15 _ (@Tropic.Lin.radd q10 q15 q13 _ (Tropic.spot_intro q10 q15 8 q13 15 rfl rfl) q3 _ (Tropic.spot_intro q10 q15 9 q3 15 rfl rfl) q4 _
            (@Tropic.spot_intro q10 q15 10 q4 15 rfl rfl) (@Tropic.Op.subRow q10 q4 q3)))
          have q55 := fun (q53 : ¬Tropic.Good q10 true false z.A) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.sign_cover _ _ q53)
          have q56 := Tropic.Step.prod_sign q10 z.A (Nat.cast M) q3 rfl false false (Classical.byContradiction q55) (And.left (std_nat M))
          have q57 := Tropic.Lin.ofGood _ _ _ q13 false _ _ (Tropic.spot_intro q10 q15 9 q3 15 rfl rfl) q56
          have q83 := Tropic.spot_intro q10 q15 6 (hnatCast N) 15 rfl rfl
          have q85 := @Iff.mp _ (Tropic.Good q10 true true q14) (Tropic.Op.leSub q10 q5 (hnatCast N)) (And.right qi1)
          have q86 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q10 q15 14 q14 15 rfl rfl) q85
          have q107 := Tropic.checked q10 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))
            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 15 3)))))))) 15 rfl rfl
          have q109 := fun (q1 : ¬Grow 2 q7 z.A) => have q45 := (fun (q32 : Tropic.Cmp q10 q27 q7 q3) => have q34 := (Tropic.Step.cmp_link _ _ _ _ q32 (Tropic.Step.cmp_z q10 q27 q7 z.A q1) :); have q35 := (Tropic.Mag.ofMul _ _ _ _
            (Tropic.spot_intro q10 q15 0 z.A 15 rfl rfl) _ _ q33 _ _ (Tropic.spot_intro q10 q15 9 q3 15 rfl rfl) rfl q34 :); have q36 := (Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.ofUnit _ _ q27 _ q35) :); have q40 := (fun
            (q37 : Tropic.Good q10 false false (Nat.cast M)) => have q38 := (Tropic.Step.prod_right q10 z.A (Nat.cast M) q3 rfl q37 :); (Tropic.Step.cmp_link _ _ _ _ q32 (Tropic.Step.cmp_z q10 q27 q7 z.A q1) q38 :) :);
            have q41 := (Tropic.Mag.weak _ _ _ q27 _ _ q33 _ _ (Tropic.spot_intro q10 q15 2 q11 15 rfl rfl) (And.right (std_nat M)) q40 (Tropic.Mag.rootMark q10 q27) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _
            (Tropic.spot_intro q10 q15 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q10 q15 9 q3 15 rfl rfl) q32 (Tropic.Step.cmp_z q10 q27 q7 z.A q1) (Tropic.Mag.rootMark q10 q27) :); have q43 := (Tropic.Mag.plus _ _ _ _ q36 _
            (Tropic.Mag.plus _ _ _ _ q41 _ q42) :); have q44 := (Tropic.Mag.forceOut _ _ _ q27 _ _ (Tropic.spot_intro q10 q15 0 z.A 15 rfl rfl) _ _ (Tropic.spot_intro q10 q15 1 q7 15 rfl rfl) q1
            (Tropic.Step.cmp_link _ q27 _ _ q23 q26) _ q43 (@Tropic.checked q10 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _
            (Tropic.spot_intro q10 q15 9 q3 15 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q31) (Tropic.Pack.spot (Nat.pow 15 9)) q46 :); have q75 := (fun (q48 : Tropic.Cmp q10 q27 q7 q13) =>
            have q60 := (fun (q58 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q4 m)) => Tropic.Step.cmp_link _ _ _ _ q48 (Tropic.Step.cmp_z q10 q27 q7 z.A q1) (Tropic.Op.maxComp q10 m q3 q58) :);
            have q61 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q60) :); have q62 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q10 q15 12 _ 15 rfl rfl) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _
            (Tropic.Pack.spot (Nat.pow 15 9)) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q62 :); have q67 := (fun (q64 : Tropic.Good q10 true true q13) => have q65 := (Tropic.Step.sign_zero _ _
            (Tropic.Op.maxY q10 m q3) q64 :); (Tropic.Step.cmp_link _ _ _ _ q48 (Tropic.Step.cmp_z q10 q27 q7 z.A q1) q65 :) :); have q69 := (fun (q49 : ¬Tropic.Cmp q10 q27 q13 m) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _
            (Tropic.spot_intro q10 q15 13 m 15 rfl rfl) q49 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q51 :);
            (Tropic.Lin.finish q10 q15 true q13 true (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q10 q15 8 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
            (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot
            (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 15 12))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q63) 0 (@Tropic.checked q10 q15 _ 15 rfl rfl) q67 :) :); have q70 := (Tropic.Step.cmp_link _ _ _ _ q48 (Tropic.Step.cmp_z q10 q27 q7 z.A q1) :);
            have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q70 :); have q72 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q10 q15 13 m 15 rfl rfl) _ _ (Tropic.spot_intro q10 q15 0 z.A 15 rfl rfl)
            (And.right hm) q71 (Tropic.Mag.rootMark q10 q27) :); have q73 := (Tropic.Mag.plus _ _ _ _ q72 _ (@Tropic.Mag.plus q10 q15 q27 _ (@Tropic.Mag.weak q10 q15 q27 q27 q7 _ (Tropic.spot_intro q10 q15 1 q7 15 rfl rfl) q13 _
            (Tropic.spot_intro q10 q15 8 q13 15 rfl rfl) q48 (Tropic.Step.cmp_z q10 q27 q7 z.A q1) (Tropic.Mag.rootMark q10 q27)) _ (@Tropic.Mag.weak q10 q15 q27 q27 q13 _ (Tropic.spot_intro q10 q15 8 q13 15 rfl rfl) m _
            (Tropic.spot_intro q10 q15 13 m 15 rfl rfl) (Classical.byContradiction q69) q70 (Tropic.Mag.rootMark q10 q27))) :); have q74 := (Tropic.Mag.forceOut _ _ _ q27 _ _ (Tropic.spot_intro q10 q15 0 z.A 15 rfl rfl) _ _
            (Tropic.spot_intro q10 q15 1 q7 15 rfl rfl) q1 (Tropic.Step.cmp_link _ q27 _ _ q23 q26) _ q73 (@Tropic.checked q10 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :) :); have q76 := (Tropic.Lin.ofSmall _ _ false _ false _ _
            (Tropic.spot_intro q10 q15 8 q13 15 rfl rfl) q75 :); have q80 := (fun (q30 : ¬Tropic.Cmp q10 q27 q7 q6) => have q77 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q15 5 q6 15 rfl rfl) q30 :);
            have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 8)) q76 (Tropic.Pack.spot (Nat.pow 15 5)) q77 :); (Tropic.Lin.finish q10 q15 false q7 false (Tropic.Pack.spot (Nat.pow 15 1))
            (Tropic.spot_intro q10 q15 1 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 9)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q78) 0 (@Tropic.checked q10 q15 _ 15 rfl rfl)
            (Tropic.Step.cmp_z q10 q27 q7 z.A q1) :) :); have q81 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) (Tropic.Step.cmp_z q10 q27 q7 z.A q1) :); have q82 := (Tropic.Mag.ofMul _ _ _ _
            (Tropic.spot_intro q10 q15 3 q5 15 rfl rfl) _ _ (Tropic.spot_intro q10 q15 4 k 15 rfl rfl) _ _ (Tropic.spot_intro q10 q15 5 q6 15 rfl rfl) rfl q81 :); have q92 := (fun (q89 : Tropic.Good q10 true true q5) =>
            have q90 := (Tropic.Step.sign_zero q10 q5 (trop_hnatCast (min n N)) q89 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) (Tropic.Step.cmp_z q10 q27 q7 z.A q1) (Tropic.Step.prod_left q10 q5 k q6 rfl q90) :) :);
            have q94 := (fun (q84 : ¬Tropic.Cmp q10 q27 q5 (hnatCast N)) => have q87 := (Tropic.Lin.plus q10 q15 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q83 q84) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 15 14))) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q15 _ q5 _ (@Tropic.Lin.radd q10 q15 q14 _ (@Tropic.spot_intro q10 q15 14 q14 15 rfl rfl) _ _ q83 q5 _
            (Tropic.spot_intro q10 q15 3 q5 15 rfl rfl) (@Tropic.Op.subRow q10 q5 _))) _ q87 :); (Tropic.Lin.finish q10 q15 true q5 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q10 q15 3 q5 15 rfl rfl) (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) q88 0 (@Tropic.checked q10 q15 _ 15 rfl rfl) q92 :) :); have q97 := (fun (q95 : Tropic.Good q10 false false q5) => Tropic.Step.cmp_link _ _ _ _
            (Classical.byContradiction q80) (Tropic.Step.cmp_z q10 q27 q7 z.A q1) (Tropic.Step.prod_left q10 q5 k q6 rfl q95) :); have q98 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94) q97 :);
            have q99 := (Tropic.Mag.weak _ _ _ q27 _ _ q83 _ _ (Tropic.spot_intro q10 q15 0 z.A 15 rfl rfl) lt q98 (Tropic.Mag.rootMark q10 q27) :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q82) _ q99 :);
            have q103 := (fun (q101 : Tropic.Good q10 false false k) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) (Tropic.Step.cmp_z q10 q27 q7 z.A q1) (Tropic.Step.prod_right q10 q5 k q6 rfl q101) :);
            have q104 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q10 q15 4 k 15 rfl rfl) _ _ (Tropic.spot_intro q10 q15 2 q11 15 rfl rfl) (And.right hk) q103 (Tropic.Mag.rootMark q10 q27) :);
            have q105 := (Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.plus q10 q15 q27 _ (@Tropic.Mag.weak q10 q15 q27 q27 q7 _ (Tropic.spot_intro q10 q15 1 q7 15 rfl rfl) q6 _ (Tropic.spot_intro q10 q15 5 q6 15 rfl rfl)
            (Classical.byContradiction q80) (Tropic.Step.cmp_z q10 q27 q7 z.A q1) (Tropic.Mag.rootMark q10 q27)) _ (@Tropic.Mag.weak q10 q15 q27 q27 q5 _ (Tropic.spot_intro q10 q15 3 q5 15 rfl rfl) _ _ q83
            (Classical.byContradiction q94) q97 (Tropic.Mag.rootMark q10 q27))) :); have q106 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q100) _ q105 :); have q108 := (Tropic.Mag.forceOut _ _ _ q27 _ _
            (Tropic.spot_intro q10 q15 0 z.A 15 rfl rfl) _ _ (Tropic.spot_intro q10 q15 1 q7 15 rfl rfl) q1 (Tropic.Step.cmp_link _ q27 _ _ q23 q26) _ q106 q107 :); (Tropic.Mag.finish _ _ q108 :)
          exact Classical.byContradiction q109)⟩
  have init (i) : Stamp.Calls (t 0 i) (d 0) (x i).zone := by
    rw [z0, opack_apply hs,show d 0 = c from by unfold d; generalize c = v; (suffices q0 : ∀ (x31 : ℝ), ∀ (x32 : ℕ), ∀ (x33 : ℝ), @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ _ x31 (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@min ℕ _ (@OfNat.ofNat ℕ
                                                                               (nat_lit 0) Zero.toOfNat0) x32)) x33)) x31 from (by
                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                let q8 : (Hy ℝ) := hnatCast (min 0 N)
                                                                                have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 v q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  ℝ) (fixed ℝ) _ v _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q23 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 N q4) =>
                                                                                  have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat 0 N) _ (@Transfer.Prog.models_push q1 _ _ _ _ N _ q4
                                                                                  (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :);
                                                                                  have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min 0 N) _ (fun i => min 0 (q4 i)) (@Transfer.Prog.models_empty q1) q10 :);
                                                                                  have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (min 0 N)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  ℝ) (fixed ℝ) _ q8 _ (fun i => Nat.cast (min 0 (q4 i))) (@Transfer.Prog.models_empty q1) q12 :); have q21 := (fun (q6 : ShelfModel.Sample → ℝ)
                                                                                  (q7 : Rep q1 k q6) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ k _ q6 q13 q7 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                  (@instMulHy._proof_1 ℝ Real.instMul q8 k) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q8 * k) _ (fun i => Nat.cast (min 0
                                                                                  (q4 i)) * q6 i) q9 q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd v (q8 * k)) _ q16 :); have q19 := (fun
                                                                                  (q18 : ShelfModel.Sample) => q0 (q2 q18) (q4 q18) (q6 q18) :); have q20 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (cap N v k 0) _ _ _ q17 q3) q19 :);
                                                                                  (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                  (@Transfer.tr_std q1 Type ℕ) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q25 :)
                                                                                exact Transfer.doneClose _ _ q27); clear N lt this a k r hk run step d bounds v; intro v N k); simp]
    exact (y i).mono (le_max_right ..)
  have fallback (n i) := (Stamp.valid_ensure (hm.1.trans (bounds n).1) (t n i)).ready (bounds n).2
  let U := fun n i => (Stamp.ensure (d n) (t n i)).batch.zone (fallback n i)
  let w := fun n i => V.hull (U n i)
  have calls {n i} (h : Stamp.Valid (d n) (t n i)) : Stamp.Calls (t n i) (d n) (U n i) :=
    ⟨h.ready (bounds n).2,h.2, by simp [U,Stamp.ensure,h]⟩
  have agrees {n i} {W : V.Sub} (h : Stamp.Calls (t n i) (d n) W.zone) :
      w n i = W :=
    (congrArg V.hull ((calls h.valid).eq.symm.trans h.eq)).trans (hull_eq W)
  have nxt (n) (hn : n < N) (h : ∀ i, Stamp.Valid (d n) (t n i)) (i) :
      Stamp.Calls (t (n+1) i) (d (n+1)) (f n i (w n)).zone := by
    have : d (n+1) = d n + k := by
      unfold d; generalize c = v; (suffices q0 : ∀ (x40 : ℕ), ∀ (x41 : ℕ), (x40 < x41) → ∀ (x43 : ℝ), ∀ (x44 : ℝ), @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ _ x43 (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@min ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x40 (@OfNat.ofNat ℕ
                                     (nat_lit 1) One.toOfNat1)) x41)) x44)) (x43 + Nat.cast (min x40 x41) * x44 + x44) from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      let q13 := fixed ℝ
                                      let q16 := n + 1
                                      let q17 := min q16 N
                                      let q18 : (Hy ℝ) := hnatCast q17
                                      have q33 := @instAddHy._proof_1 ℝ Real.instAdd (cap N v k n) k
                                      let q34 : (Hy ℝ) := hnatCast (min n N)
                                      have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                        (@Transfer.Prog.models_empty q1) q3 :); have q55 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 N q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q4 q6 q5 :);
                                        have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q54 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                                        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q21 := (Transfer.Prog.models_push _
                                        (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q20 (@Transfer.tr_std q9.stage ℕ 1) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q21 :);
                                        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                        ℕ) (fixed ℕ) _ N _ (fun i => q4 (q9.run i)) q23 (Rep.reidx q5 q9) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat q16 N) _ q24 :);
                                        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => min (q2 (q9.run i) + 1) (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q25 :);
                                        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q17) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ q18 _ (fun i => Nat.cast (min (q2
                                        (q9.run i) + 1) (q4 (q9.run i)))) (@Transfer.Prog.models_empty q9.stage) q27 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q4 (q9.run i)) q20
                                        (Rep.reidx q5 q9) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat n N) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min n N) _
                                        (fun i => min (q2 (q9.run i)) (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (min n N)) _ q37 :);
                                        have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ q34 _ (fun i => Nat.cast (min (q2 (q9.run i)) (q4 (q9.run i)))) (@Transfer.Prog.models_empty q9.stage) q38 :); have q52 := (fun
                                        (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q9.stage v q11) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ v _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q50 := (fun
                                        (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q9.stage k q14) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ k _ q14 q28 q15 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                                        (@instMulHy._proof_1 ℝ Real.instMul q18 k) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ (q18 * k) _ (fun i => Nat.cast (min (q2 (q9.run i) + 1) (q4
                                        (q9.run i))) * q14 i) q19 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd v (q18 * k)) _ q31 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                                        ℝ) q13 _ k _ q14 q39 q15 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q34 k) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ (q34 * k) _
                                        (fun i => Nat.cast (min (q2 (q9.run i)) (q4 (q9.run i))) * q14 i) q19 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd v (q34 * k)) _ q42 :);
                                        have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ (cap N v k n) _ (fun i => q11 i + Nat.cast (min (q2 (q9.run i)) (q4 (q9.run i))) * q14 i) (@Transfer.Prog.models_empty q9.stage) q43 :);
                                        have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ k _ q14 q44 q15 :); have q46 := (Transfer.tr_eq _ _ (cap N v k q16) _ _ _ q32 (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q45) :);
                                        have q48 := (fun (q47 : ShelfModel.Sample) => q0 _ _ (q10 q47) (q11 q47) (q14 q47) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q46 q48) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                        (@Transfer.tr_std q9.stage Type ℝ) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℝ) q52 :) :); (Transfer.dischargeProof _ _ _ hn _ q8 q54 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q57 :)
                                      exact Transfer.doneClose _ _ q59); clear N lt this a k r hk run step d bounds init fallback U w calls agrees n hn h v; intro n N hn v k)
      rw [min_eq_left hn, min_eq_left hn.le, Nat.cast_add,Nat.cast_one]; ring
    rw [this]
    obtain ⟨j,rfl⟩ : ∃ j : HFin (N+1), n = hval j := by
      (suffices q0 : ∀ (x40 : ℕ), ∀ (x41 : ℕ), (x40 < x41) → @Exists (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x41 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun j => x40 = j.val) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q14 := N + 1
          have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q32 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 N q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
            have q31 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q4 (q9.run i))
            (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :);
            have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q4 (q9.run i) + 1)
            (@Transfer.Prog.models_empty q9.stage) q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q26 := (fun (q17 : NSA.Obj.El (HFin q14)) (q18 : Reidx q9.stage) (q19 : (i : ShelfModel.Sample) → Fin
            (q4 (q9.run (q18.run i)) + 1)) (q20 : Rep q18.stage q17 q19) => have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ N _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ N _ (Rep.reidx q5 q9) q18)) (@Transfer.tr_std _ ℕ _)) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q4
            (q9.run (q18.run i)) + 1) (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q14) _ q17 _ q19 q22 q20 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hval._proof_1 q14 q17) _ q23 :); (Transfer.tr_eq _ _ _ (hval q17) _ _ (Rep.reidx (Rep.reidx q3 q9) q18) q24 :) :); have q27 := (Transfer.tr_ex (HFin q14) _ (fun j => n = hval j) (fun i j => q2 (q9.run i) = j.val) q16 q26 :);
            have q29 := (fun (q28 : ShelfModel.Sample) => q0 _ _ (q10 q28) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q27 q29) :) :); (Transfer.dischargeProof _ _ _ hn _ q8 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q1 Type ℕ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
          exact Transfer.doneClose _ _ q36); rename_i qc0; clear N lt qc0 a r run step d bounds init fallback U w calls agrees n hn h this; intro n N hn); exact ⟨⟨_,Nat.lt_succ_of_lt hn⟩,rfl⟩
    rw [step j hn]
    simpa only [ifst_ipair,isnd_ipair] using!
      run (ipair j i) (t (hval j)) _ (U (hval j)) (bounds _).1 (fun i => calls (h i))
  have valid : ∀ n ≤ N, ∀ i, Stamp.Valid (d n) (t n i) := by
    have start := fun i => (init i).valid
    have succ := fun n hn h i => (nxt n hn h i).valid
    (suffices q0 : ∀ {I : Type} (capture : Frame) (capture_1 : Shape capture.g) (t : ℕ → I → Coin capture capture_1) (m capture_2 : ℝ) (N : ℕ) (k : ℝ), (∀ (i : I), SlotList.All (Coin.batch (t 0 i)).l
       (Catalog.Tok.Fits capture.s.M) ∧ dmax capture (Coin.batch (t 0 i)).l ≤ max m (capture_2 * Nat.cast M) + Nat.cast (min 0 N) * k) → (∀ n < N, (∀ (i : I), SlotList.All (Coin.batch (t n i)).l (Catalog.Tok.Fits capture.s.M) ∧ dmax capture
       (Coin.batch (t n i)).l ≤ max m (capture_2 * Nat.cast M) + Nat.cast (min n N) * k) → ∀ (i : I), SlotList.All (Coin.batch (t (n + 1) i)).l (Catalog.Tok.Fits capture.s.M) ∧ dmax capture (Coin.batch (t (n + 1) i)).l ≤ max m
       (capture_2 * Nat.cast M) + Nat.cast (min (n + 1) N) * k) → ∀ n ≤ N, ∀ (i : I), SlotList.All (Coin.batch (t n i)).l (Catalog.Tok.Fits capture.s.M) ∧ dmax capture (Coin.batch (t n i)).l ≤ max m (capture_2 * Nat.cast M) + Nat.cast
       (min n N) * k from (by
        set_option backward.isDefEq.respectTransparency false in
        have q37 := @ieval._proof_1 (fixed ℕ) (NSA.Arr I (stamps V.wire)) t 0
        have q54 := @instAddHy._proof_1 ℝ Real.instAdd c (hnatCast (min 0 N) * k)
        have q55 := @instMaxHy._proof_1 ℝ Real.instMax m (z.A * Nat.cast M)
        have q57 := @instMulHy._proof_1 ℝ Real.instMul z.A (Nat.cast M)
        have q61 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (min 0 N)) k
        have q268 := fun (q1 : ShelfModel.Stage) => have q266 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q264 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) => have q262 := (fun (q6 : Reidx q1)
          (q7 : (i : ShelfModel.Sample) → Shape (q4 (q6.run i)).g) (q8 : Rep q6.stage V.wire.val q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
          (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage Type ℕ) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
          (Rep.reidx q3 q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6) :); have q12 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.2.g) (Input.shapes z) _ V.wire.val _ q7 q11 q8 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (stamps V.wire) _ (fun i => Coin (q4 (q6.run i)) (q7 i)) q10 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (NSA.Arr I (stamps V.wire)) _ (fun i => q2 (q6.run i) → Coin (q4 (q6.run i)) (q7 i)) q9 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q260 := (fun
          (q18 : Reidx q6.stage) (q19 : (i : ShelfModel.Sample) → ℕ → q2 (q6.run (q18.run i)) → Coin (q4 (q6.run (q18.run i))) (q7 (q18.run i))) (q20 : Rep q18.stage t q19) => have q258 := (fun (q21 : ShelfModel.Sample → ℝ)
          (q22 : Rep q18.stage m q21) => have q256 := (fun (q23 : ShelfModel.Sample → ℝ) (q24 : Rep q18.stage z.A q23) => have q254 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : Rep q18.stage N q25) => have q252 := (fun
          (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q18.stage k q27) => have q71 := (fun (q29 : NSA.Obj.El I) (q30 : Reidx q18.stage) (q31 : (i : ShelfModel.Sample) → q2 (q6.run (q18.run (q30.run i)))) (q32 : Rep q30.stage q29 q31) =>
          have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q6.run (q18.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q18) q30) :);
          have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ V.wire.val _ (fun i => q7 (q18.run (q30.run i))) q33 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q7 q8 q18) q30) :);
          have q35 := (@Stamp.batch._proof_1 z V.wire (ieval (ieval t 0) q29) :); have q36 := (@ieval._proof_1 I (stamps V.wire) (ieval t 0) q29 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q30.stage) (@Transfer.tr_std q30.stage Type ℕ) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q6.run (q18.run
          (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q18) q30) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (stamps V.wire) _ (fun i => Coin (q4
          (q6.run (q18.run (q30.run i)))) (q7 (q18.run (q30.run i)))) q39 (@Transfer.Prog.rep_readType _ _ _ _ _ q34) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ (NSA.Arr I (stamps V.wire)) _ (fun i => q2 (q6.run (q18.run (q30.run i))) → Coin (q4 (q6.run (q18.run (q30.run i)))) (q7 (q18.run (q30.run i)))) q38 q41 :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr (fixed ℕ) (NSA.Arr I (stamps V.wire))) _ t _ (fun i => q19 (q30.run i)) q42 (@Rep.reidx _ _ _ t q19 q20 q30) :); have q44 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) (fixed ℕ) _ 0 _ (fun i => 0) q43 (@Transfer.tr_std q30.stage ℕ 0) :); have q45 := (@Transfer.Prog.models_push q30.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr I (stamps V.wire))
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (stamps V.wire)) (ieval t 0) (fun i =>
          ⟨⟨PUnit.unit, q2 (q6.run (q18.run (q30.run i)))⟩, Coin (q4 (q6.run (q18.run (q30.run i)))) (q7 (q18.run (q30.run i)))⟩) (fun i => q19 (q30.run i) 0) q40 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q44) :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q29 _ q31 q45 q32 :); have q47 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps V.wire)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) V.wire.val) (ieval (ieval t 0) q29) (fun i =>
          ⟨⟨PUnit.unit, q4 (q6.run (q18.run (q30.run i)))⟩, q7 (q18.run (q30.run i))⟩) (fun i => q19 (q30.run i) 0 (q31 i)) q34 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q46) :); have q48 := (@Transfer.Prog.models_push q30.stage
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches V.wire) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) V.wire.val) (Stamp.batch (ieval (ieval t 0) q29)) (fun i => ⟨⟨PUnit.unit, q4 (q6.run (q18.run (q30.run i)))⟩, q7 (q18.run (q30.run i))⟩)
          (fun i => Coin.batch (q19 (q30.run i) 0 (q31 i))) q34 (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q47) :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => SlotList.All ρ.2.l (Catalog.Tok.Fits ρ.1.1.2.s.M)) _ _ q48 :);
          have q50 := (@Batch.depth._proof_1 z V.wire (Stamp.batch (ieval (ieval t 0) q29)) :); have q51 := (@Transfer.Prog.models_empty q30.stage :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q48 :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Stamp.depth (ieval (ieval t 0) q29)) _ (fun i => dmax (q4 (q6.run (q18.run (q30.run i)))) (Coin.batch (q19 (q30.run i) 0 (q31 i))).l) q51 q52 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ m _ (fun i => q21 (q30.run i)) q51 (Rep.reidx q22 q30) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ q57 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q51 (@Rep.reidx _ _ _ z.A q23 q24 q30)) (@Transfer.tr_std _ ℝ _)) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (z.A * Nat.cast M) _ (fun i => q23
          (q30.run i) * Nat.cast M) q56 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ c _ (fun i => max (q21 (q30.run i)) (q23 (q30.run i) * Nat.cast M)) q51 (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q59) :);
          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat 0 N) _ (@Transfer.Prog.models_push _ _ _ _ _ N _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q51 (@Transfer.tr_std q30.stage ℕ 0))
          (@Rep.reidx _ _ _ N q25 q26 q30)) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min 0 N) _ (fun i => min 0 (q25 (q30.run i))) q51 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast (min 0 N)) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min 0 N)) _ (fun i => Nat.cast (min 0 (q25 (q30.run i)))) q51 q64 :);
          have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ k _ (fun i => q27 (q30.run i)) q65 (Rep.reidx q28 q30) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min 0 N) * k) _ (fun i =>
          Nat.cast (min 0 (q25 (q30.run i))) * q27 (q30.run i)) q60 (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q66) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (d 0) _ (fun i => max (q21 (q30.run i)) (q23
          (q30.run i) * Nat.cast M) + Nat.cast (min 0 (q25 (q30.run i))) * q27 (q30.run i)) q53 (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q67) :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q68 :); (Transfer.tr_and
          (Stamp.Fits (ieval (ieval t 0) q29)) _ _ _ q49 q69 :) :); have q72 := (@Transfer.tr_all q18.stage I (fun i => q2 (q6.run (q18.run i))) (fun i => Stamp.Valid (d 0) (ieval (ieval t 0) i)) (fun i i_1 => SlotList.All (Coin.batch
          (q19 i 0 i_1)).l (Catalog.Tok.Fits (q4 (q6.run (q18.run i))).s.M) ∧ dmax (q4 (q6.run (q18.run i))) (Coin.batch (q19 i 0 i_1)).l ≤ max (q21 i) (q23 i * Nat.cast M) + Nat.cast (min 0 (q25 i)) * q27 i) (Rep.reidx
          (Rep.reidx q3 q6) q18) q71 :); have q251 := (fun (q73 : Reidx q18.stage) (q74 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q6.run (q18.run (q73.run i)))), SlotList.All (Coin.batch (q19 (q73.run i) 0 i_1)).l (Catalog.Tok.Fits (q4 (q6.run
          (q18.run (q73.run i)))).s.M) ∧ dmax (q4 (q6.run (q18.run (q73.run i)))) (Coin.batch (q19 (q73.run i) 0 i_1)).l ≤ max (q21 (q73.run i)) (q23 (q73.run i) * Nat.cast M) + Nat.cast (min 0 (q25 (q73.run i))) * q27 (q73.run i)) =>
          have q184 := (fun (q75 : NSA.Obj.El (fixed ℕ)) (q76 : Reidx q73.stage) (q77 : ShelfModel.Sample → ℕ) (q78 : Rep q76.stage q75 q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q75 _ q77
          (@Transfer.Prog.models_empty q76.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q25 (q73.run (q76.run i))) q79 (Rep.reidx (Rep.reidx q26 q73) q76) :);
          have q81 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q80 :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q18) q73) q76 :); have q92 := (@ieval._proof_1 (fixed ℕ) (NSA.Arr I
          (stamps V.wire)) t q75 :); have q110 := (@instAddHy._proof_1 ℝ Real.instAdd c (hnatCast (min q75 N) * k) :); have q118 := (@instMulHy._proof_1 ℝ Real.instMul (hnatCast (min q75 N)) k :);
          have q119 := (@hnatCast._proof_1 ℝ Real.instNatCast (min q75 N) :); have q132 := (fun (q83 : NSA.Obj.El I) (q84 : Reidx q76.stage) (q85 : (i : ShelfModel.Sample) → q2 (q6.run (q18.run (q73.run (q76.run (q84.run i))))))
          (q86 : Rep q84.stage q83 q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q6.run (q18.run (q73.run (q76.run (q84.run i)))))) (@Transfer.Prog.models_empty q84.stage)
          (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q5 q6) q18) q73) q76) q84) :); have q88 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ q7 q8 q18) q73) q76) q84 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ V.wire.val _ (fun i => q7 (q18.run (q73.run (q76.run (q84.run i))))) q87 q88 :);
          have q90 := (@Stamp.batch._proof_1 z V.wire (ieval (ieval t q75) q83) :); have q91 := (@ieval._proof_1 I (stamps V.wire) (ieval t q75) q83 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q84.stage) (@Transfer.tr_std q84.stage Type ℕ) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q6.run (q18.run
          (q73.run (q76.run (q84.run i)))))) (@Transfer.Prog.models_empty q84.stage) (@Rep.reidx _ _ _ I _ q82 q84) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q89 :); have q96 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ (stamps V.wire) _ (fun i => Coin (q4 (q6.run (q18.run (q73.run (q76.run (q84.run i)))))) (q7 (q18.run (q73.run (q76.run (q84.run i)))))) q94 q95 :);
          have q97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NSA.Arr I (stamps V.wire)) _ (fun i => q2 (q6.run (q18.run (q73.run
          (q76.run (q84.run i))))) → Coin (q4 (q6.run (q18.run (q73.run (q76.run (q84.run i)))))) (q7 (q18.run (q73.run (q76.run (q84.run i)))))) q93 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr (fixed ℕ)
          (NSA.Arr I (stamps V.wire))) _ t _ (fun i => q19 (q73.run (q76.run (q84.run i)))) q98 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q19 q20 q73) q76) q84) :); have q100 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) (fixed ℕ) _ q75 _ (fun i => q77 (q84.run i)) q99 (Rep.reidx q78 q84) :); have q101 := (@Transfer.Prog.models_push q84.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr I (stamps V.wire))
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (stamps V.wire)) (ieval t q75) (fun i =>
          ⟨⟨PUnit.unit, q2 (q6.run (q18.run (q73.run (q76.run (q84.run i)))))⟩, Coin (q4 (q6.run (q18.run (q73.run (q76.run (q84.run i)))))) (q7 (q18.run (q73.run (q76.run (q84.run i)))))⟩) (fun i => q19 (q73.run (q76.run (q84.run i))) (q77
          (q84.run i))) q96 (Transfer.Prog.rep_read _ _ _ _ _ q92 _ q100) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q83 _ q85 q101 q86 :); have q103 := (@Transfer.Prog.models_push q84.stage
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps V.wire) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) V.wire.val) (ieval (ieval t q75) q83) (fun i => ⟨⟨PUnit.unit, q4 (q6.run (q18.run (q73.run (q76.run (q84.run i)))))⟩, q7 (q18.run (q73.run (q76.run (q84.run i))))⟩) (fun i => q19 (q73.run
          (q76.run (q84.run i))) (q77 (q84.run i)) (q85 i)) q89 (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q102) :); have q104 := (@Transfer.Prog.models_push q84.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (batches V.wire) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) V.wire.val)
          (Stamp.batch (ieval (ieval t q75) q83)) (fun i => ⟨⟨PUnit.unit, q4 (q6.run (q18.run (q73.run (q76.run (q84.run i)))))⟩, q7 (q18.run (q73.run (q76.run (q84.run i))))⟩) (fun i => Coin.batch (q19 (q73.run (q76.run (q84.run i))) (q77
          (q84.run i)) (q85 i))) q89 (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q103) :); have q105 := (Transfer.Prog.tr_readProp _ (fun ρ => SlotList.All ρ.2.l (Catalog.Tok.Fits ρ.1.1.2.s.M)) _ _ q104 :);
          have q106 := (@Batch.depth._proof_1 z V.wire (Stamp.batch (ieval (ieval t q75) q83)) :); have q107 := (@Transfer.Prog.models_empty q84.stage :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q104 :);
          have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Stamp.depth (ieval (ieval t q75) q83)) _ (fun i => dmax (q4 (q6.run (q18.run (q73.run (q76.run (q84.run i)))))) (Coin.batch (q19 (q73.run (q76.run (q84.run i)))
          (q77 (q84.run i)) (q85 i))).l) q107 q108 :); have q111 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q73) q76) q84 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ m _ (fun i => q21 (q73.run (q76.run
          (q84.run i)))) q107 q111 :); have q113 := (Rep.reidx (Rep.reidx (Rep.reidx q24 q73) q76) q84 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.A _ (fun i => q23 (q73.run (q76.run (q84.run i)))) q107 q113 :);
          have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Nat.cast M) _ (fun i => Nat.cast M) q114 (@Transfer.tr_std q84.stage ℝ (Nat.cast M)) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (z.A * Nat.cast M) _ (fun i => q23 (q73.run (q76.run (q84.run i))) * Nat.cast M) q112 (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q115) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ c _ (fun i => max (q21
          (q73.run (q76.run (q84.run i)))) (q23 (q73.run (q76.run (q84.run i))) * Nat.cast M)) q107 (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q116) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q75 _ (fun i => q77
          (q84.run i)) q107 (Rep.reidx q78 q84) :); have q121 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q73) q76) q84 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q25 (q73.run (q76.run
          (q84.run i)))) q120 q121 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat q75 N) _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min q75 N) _ (fun i => min (q77
          (q84.run i)) (q25 (q73.run (q76.run (q84.run i))))) q107 q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min q75 N)) _ (fun i => Nat.cast (min (q77 (q84.run i)) (q25 (q73.run (q76.run
          (q84.run i)))))) q107 (Transfer.Prog.rep_read _ _ _ _ _ q119 _ q124) :); have q126 := (Rep.reidx (Rep.reidx (Rep.reidx q28 q73) q76) q84 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ k _ (fun i => q27
          (q73.run (q76.run (q84.run i)))) q125 q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min q75 N) * k) _ (fun i => Nat.cast (min (q77 (q84.run i)) (q25 (q73.run (q76.run (q84.run i))))) * q27
          (q73.run (q76.run (q84.run i)))) q117 (Transfer.Prog.rep_read _ _ _ _ _ q118 _ q127) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (d q75) _ (fun i => max (q21 (q73.run (q76.run (q84.run i)))) (q23
          (q73.run (q76.run (q84.run i))) * Nat.cast M) + Nat.cast (min (q77 (q84.run i)) (q25 (q73.run (q76.run (q84.run i))))) * q27 (q73.run (q76.run (q84.run i)))) q109 (Transfer.Prog.rep_read _ _ _ _ _ q110 _ q128) :);
          have q130 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q129 :); (Transfer.tr_and (Stamp.Fits (ieval (ieval t q75) q83)) _ _ _ q105 q130 :) :); have q133 := (@Transfer.tr_all q76.stage I (fun i => q2 (q6.run (q18.run
          (q73.run (q76.run i))))) (fun i => Stamp.Valid (d q75) (ieval (ieval t q75) i)) (fun i i_1 => SlotList.All (Coin.batch (q19 (q73.run (q76.run i)) (q77 i) i_1)).l (Catalog.Tok.Fits (q4 (q6.run (q18.run (q73.run
          (q76.run i))))).s.M) ∧ dmax (q4 (q6.run (q18.run (q73.run (q76.run i))))) (Coin.batch (q19 (q73.run (q76.run i)) (q77 i) i_1)).l ≤ max (q21 (q73.run (q76.run i))) (q23 (q73.run (q76.run i)) * Nat.cast M) + Nat.cast (min (q77 i)
          (q25 (q73.run (q76.run i)))) * q27 (q73.run (q76.run i))) q82 q132 :); have q143 := (@ieval._proof_1 (fixed ℕ) (NSA.Arr I (stamps V.wire)) t (q75 + 1) :); have q164 := (@instAddHy._proof_1 ℝ Real.instAdd c (hnatCast (min
          (q75 + 1) N) * k) :); have q170 := (@instMulHy._proof_1 ℝ Real.instMul (hnatCast (min (q75 + 1) N)) k :); have q171 := (@hnatCast._proof_1 ℝ Real.instNatCast (min (q75 + 1) N) :); have q181 := (fun (q134 : NSA.Obj.El I)
          (q135 : Reidx q76.stage) (q136 : (i : ShelfModel.Sample) → q2 (q6.run (q18.run (q73.run (q76.run (q135.run i)))))) (q137 : Rep q135.stage q134 q136) => have q138 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q4 (q6.run (q18.run (q73.run (q76.run (q135.run i)))))) (@Transfer.Prog.models_empty q135.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx
          (Rep.reidx q5 q6) q18) q73) q76) q135) :); have q139 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q7 q8 q18) q73) q76) q135 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
          (Input.shapes z) _ V.wire.val _ (fun i => q7 (q18.run (q73.run (q76.run (q135.run i))))) q138 q139 :); have q141 := (@Stamp.batch._proof_1 z V.wire (ieval (ieval t (q75 + 1)) q134) :); have q142 := (@ieval._proof_1 I
          (stamps V.wire) (ieval t (q75 + 1)) q134 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q135.stage)
          (@Transfer.tr_std q135.stage Type ℕ) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q6.run (q18.run (q73.run (q76.run (q135.run i))))))
          (@Transfer.Prog.models_empty q135.stage) (@Rep.reidx _ _ _ I _ q82 q135) :); have q146 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q140 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (stamps V.wire) _ (fun i => Coin (q4 (q6.run (q18.run (q73.run (q76.run (q135.run i)))))) (q7 (q18.run (q73.run (q76.run (q135.run i)))))) q145 q146 :); have q148 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NSA.Arr I (stamps V.wire)) _ (fun i => q2 (q6.run (q18.run (q73.run (q76.run (q135.run i))))) → Coin (q4
          (q6.run (q18.run (q73.run (q76.run (q135.run i)))))) (q7 (q18.run (q73.run (q76.run (q135.run i)))))) q144 q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr (fixed ℕ) (NSA.Arr I
          (stamps V.wire))) _ t _ (fun i => q19 (q73.run (q76.run (q135.run i)))) q149 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q19 q20 q73) q76) q135) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q75 _ (fun i => q77 (q135.run i)) (@Transfer.Prog.models_empty q135.stage) (Rep.reidx q78 q135) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q151
          (@Transfer.tr_std q135.stage ℕ 1) :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q75 1) _ q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ (q75 + 1) _
          (fun i => q77 (q135.run i) + 1) q150 q153 :); have q155 := (@Transfer.Prog.models_push q135.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr I (stamps V.wire)) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (stamps V.wire)) (ieval t (q75 + 1)) (fun i => ⟨⟨PUnit.unit, q2
          (q6.run (q18.run (q73.run (q76.run (q135.run i)))))⟩, Coin (q4 (q6.run (q18.run (q73.run (q76.run (q135.run i)))))) (q7 (q18.run (q73.run (q76.run (q135.run i)))))⟩) (fun i => q19 (q73.run (q76.run (q135.run i))) (q77
          (q135.run i) + 1)) q147 (Transfer.Prog.rep_read _ _ _ _ _ q143 _ q154) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q134 _ q136 q155 q137 :); have q157 := (@Transfer.Prog.models_push q135.stage
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps V.wire) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) V.wire.val) (ieval (ieval t (q75 + 1)) q134) (fun i => ⟨⟨PUnit.unit, q4 (q6.run (q18.run (q73.run (q76.run (q135.run i)))))⟩, q7 (q18.run (q73.run (q76.run (q135.run i))))⟩) (fun i => q19
          (q73.run (q76.run (q135.run i))) (q77 (q135.run i) + 1) (q136 i)) q140 (Transfer.Prog.rep_read _ _ _ _ _ q142 _ q156) :); have q158 := (@Transfer.Prog.models_push q135.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
          Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches V.wire) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) V.wire.val) (Stamp.batch (ieval (ieval t (q75 + 1)) q134)) (fun i => ⟨⟨PUnit.unit, q4 (q6.run (q18.run (q73.run (q76.run (q135.run i)))))⟩, q7 (q18.run (q73.run (q76.run (q135.run i))))⟩)
          (fun i => Coin.batch (q19 (q73.run (q76.run (q135.run i))) (q77 (q135.run i) + 1) (q136 i))) q140 (Transfer.Prog.rep_read _ _ _ _ _ q141 _ q157) :); have q159 := (Transfer.Prog.tr_readProp _ (fun ρ => SlotList.All ρ.2.l
          (Catalog.Tok.Fits ρ.1.1.2.s.M)) _ _ q158 :); have q160 := (@Batch.depth._proof_1 z V.wire (Stamp.batch (ieval (ieval t (q75 + 1)) q134)) :); have q161 := (@Transfer.Prog.models_empty q135.stage :);
          have q162 := (Transfer.Prog.rep_read _ _ _ _ _ q160 _ q158 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Stamp.depth (ieval (ieval t (q75 + 1)) q134)) _ (fun i => dmax (q4 (q6.run (q18.run (q73.run
          (q76.run (q135.run i)))))) (Coin.batch (q19 (q73.run (q76.run (q135.run i))) (q77 (q135.run i) + 1) (q136 i))).l) q161 q162 :); have q165 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q73) q76) q135 :);
          have q166 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ m _ (fun i => q21 (q73.run (q76.run (q135.run i)))) q161 q165 :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _ q57 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q161 (@Rep.reidx _ _ _ z.A _ (Rep.reidx (Rep.reidx q24 q73) q76) q135)) (@Transfer.tr_std _ ℝ _)) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (z.A * Nat.cast M) _ (fun i => q23 (q73.run (q76.run (q135.run i))) * Nat.cast M) q166 q167 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ c _ (fun i => max (q21 (q73.run (q76.run (q135.run i)))) (q23
          (q73.run (q76.run (q135.run i))) * Nat.cast M)) q161 (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q168) :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat (q75 + 1) N) _
          (@Transfer.Prog.models_push _ _ _ _ _ N _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q161 q153) (@Rep.reidx _ _ _ N _ (Rep.reidx (Rep.reidx q26 q73) q76) q135)) :); have q173 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (min (q75 + 1) N) _ (fun i => min (q77 (q135.run i) + 1) (q25 (q73.run (q76.run (q135.run i))))) q161 q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min (q75 + 1) N)) _
          (fun i => Nat.cast (min (q77 (q135.run i) + 1) (q25 (q73.run (q76.run (q135.run i)))))) q161 (Transfer.Prog.rep_read _ _ _ _ _ q171 _ q173) :); have q175 := (Rep.reidx (Rep.reidx (Rep.reidx q28 q73) q76) q135 :);
          have q176 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ k _ (fun i => q27 (q73.run (q76.run (q135.run i)))) q174 q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min
          (q75 + 1) N) * k) _ (fun i => Nat.cast (min (q77 (q135.run i) + 1) (q25 (q73.run (q76.run (q135.run i))))) * q27 (q73.run (q76.run (q135.run i)))) q169 (Transfer.Prog.rep_read _ _ _ _ _ q170 _ q176) :);
          have q178 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (d (q75 + 1)) _ (fun i => max (q21 (q73.run (q76.run (q135.run i)))) (q23 (q73.run (q76.run (q135.run i))) * Nat.cast M) + Nat.cast (min (q77 (q135.run i) + 1)
          (q25 (q73.run (q76.run (q135.run i))))) * q27 (q73.run (q76.run (q135.run i)))) q163 (Transfer.Prog.rep_read _ _ _ _ _ q164 _ q177) :); have q179 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q178 :); (Transfer.tr_and
          (Stamp.Fits (ieval (ieval t (q75 + 1)) q134)) _ _ _ q159 q179 :) :); have q182 := (@Transfer.tr_all q76.stage I (fun i => q2 (q6.run (q18.run (q73.run (q76.run i))))) (fun i => Stamp.Valid (d (q75 + 1)) (ieval (ieval t
          (q75 + 1)) i)) (fun i i_1 => SlotList.All (Coin.batch (q19 (q73.run (q76.run i)) (q77 i + 1) i_1)).l (Catalog.Tok.Fits (q4 (q6.run (q18.run (q73.run (q76.run i))))).s.M) ∧ dmax (q4 (q6.run (q18.run (q73.run (q76.run i)))))
          (Coin.batch (q19 (q73.run (q76.run i)) (q77 i + 1) i_1)).l ≤ max (q21 (q73.run (q76.run i))) (q23 (q73.run (q76.run i)) * Nat.cast M) + Nat.cast (min (q77 i + 1) (q25 (q73.run (q76.run i)))) * q27 (q73.run
          (q76.run i))) q82 q181 :); (Transfer.tr_arrow _ _ _ _ q81 (Transfer.tr_arrow _ _ _ _ q133 q182) :) :); have q185 := (Transfer.tr_all _ _ (fun n => n < N → (∀ (i : NSA.Obj.El I), Stamp.Valid (d n) (ieval
          (ieval t n) i)) → ∀ (i : NSA.Obj.El I), Stamp.Valid (d (n + 1)) (ieval (ieval t (n + 1)) i)) (fun i n => n < q25 (q73.run i) → (∀ (i_1 : q2 (q6.run (q18.run (q73.run i)))), SlotList.All (Coin.batch (q19 (q73.run i) n i_1)).l
          (Catalog.Tok.Fits (q4 (q6.run (q18.run (q73.run i)))).s.M) ∧ dmax (q4 (q6.run (q18.run (q73.run i)))) (Coin.batch (q19 (q73.run i) n i_1)).l ≤ max (q21 (q73.run i)) (q23 (q73.run i) * Nat.cast M) + Nat.cast (min n (q25
          (q73.run i))) * q27 (q73.run i)) → ∀ (i_1 : q2 (q6.run (q18.run (q73.run i)))), SlotList.All (Coin.batch (q19 (q73.run i) (n + 1) i_1)).l (Catalog.Tok.Fits (q4 (q6.run (q18.run (q73.run i)))).s.M) ∧ dmax (q4 (q6.run (q18.run
          (q73.run i)))) (Coin.batch (q19 (q73.run i) (n + 1) i_1)).l ≤ max (q21 (q73.run i)) (q23 (q73.run i) * Nat.cast M) + Nat.cast (min (n + 1) (q25 (q73.run i))) * q27 (q73.run i)) (@Transfer.tr_std q73.stage Type ℕ) q184 :);
          have q250 := (fun (q186 : Reidx q73.stage) (q187 : ∀ (i : ShelfModel.Sample), ∀ n < q25 (q73.run (q186.run i)), (∀ (i_1 : q2 (q6.run (q18.run (q73.run (q186.run i))))), SlotList.All (Coin.batch (q19 (q73.run
          (q186.run i)) n i_1)).l (Catalog.Tok.Fits (q4 (q6.run (q18.run (q73.run (q186.run i))))).s.M) ∧ dmax (q4 (q6.run (q18.run (q73.run (q186.run i))))) (Coin.batch (q19 (q73.run (q186.run i)) n i_1)).l ≤ max (q21 (q73.run
          (q186.run i))) (q23 (q73.run (q186.run i)) * Nat.cast M) + Nat.cast (min n (q25 (q73.run (q186.run i)))) * q27 (q73.run (q186.run i))) → ∀ (i_1 : q2 (q6.run (q18.run (q73.run (q186.run i))))), SlotList.All (Coin.batch (q19
          (q73.run (q186.run i)) (n + 1) i_1)).l (Catalog.Tok.Fits (q4 (q6.run (q18.run (q73.run (q186.run i))))).s.M) ∧ dmax (q4 (q6.run (q18.run (q73.run (q186.run i))))) (Coin.batch (q19 (q73.run (q186.run i)) (n + 1) i_1)).l ≤ max (q21
          (q73.run (q186.run i))) (q23 (q73.run (q186.run i)) * Nat.cast M) + Nat.cast (min (n + 1) (q25 (q73.run (q186.run i)))) * q27 (q73.run (q186.run i))) => have q244 := (fun (q188 : NSA.Obj.El (fixed ℕ)) (q189 : Reidx q186.stage)
          (q190 : ShelfModel.Sample → ℕ) (q191 : Rep q189.stage q188 q190) => have q192 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q188 _ q190 (@Transfer.Prog.models_empty q189.stage) q191 :); have q193 := (Rep.reidx
          (Rep.reidx (Rep.reidx q26 q73) q186) q189 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q25 (q73.run (q186.run (q189.run i)))) q192 q193 :); have q195 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q194 :); have q202 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q7 q8 q18) q73) q186) q189 :); have q208 := (@ieval._proof_1 (fixed ℕ) (NSA.Arr I
          (stamps V.wire)) t q188 :); have q223 := (@instAddHy._proof_1 ℝ Real.instAdd c (hnatCast (min q188 N) * k) :); have q224 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q73) q186) q189 :); have q226 := (Rep.reidx (Rep.reidx
          (Rep.reidx q24 q73) q186) q189 :); have q231 := (@instMulHy._proof_1 ℝ Real.instMul (hnatCast (min q188 N)) k :); have q232 := (@hnatCast._proof_1 ℝ Real.instNatCast (min q188 N) :); have q236 := (Rep.reidx (Rep.reidx
          (Rep.reidx q28 q73) q186) q189 :); have q242 := (fun (q196 : NSA.Obj.El I) (q197 : Reidx q189.stage) (q198 : (i : ShelfModel.Sample) → q2 (q6.run (q18.run (q73.run (q186.run (q189.run (q197.run i)))))))
          (q199 : Rep q197.stage q196 q198) => have q200 := (Rep.reidx (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q5 q6) q18) q73) q186) q189) q197 :);
          have q201 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q6.run (q18.run (q73.run (q186.run (q189.run (q197.run i))))))) (@Transfer.Prog.models_empty q197.stage) q200 :);
          have q203 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ V.wire.val _ (fun i => q7 (q18.run (q73.run (q186.run (q189.run (q197.run i)))))) q201 (Rep.reidx q202 q197) :);
          have q204 := (@Stamp.batch._proof_1 z V.wire (ieval (ieval t q188) q196) :); have q205 := (@ieval._proof_1 I (stamps V.wire) (ieval t q188) q196 :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ I _ (fun i => q2 (q6.run (q18.run (q73.run (q186.run (q189.run (q197.run i))))))) (@Transfer.Prog.models_empty q197.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q6) q18) q73) q186) q189) q197) :); have q207 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (stamps V.wire) _ (fun i => Coin (q4 (q6.run (q18.run (q73.run (q186.run (q189.run
          (q197.run i))))))) (q7 (q18.run (q73.run (q186.run (q189.run (q197.run i))))))) q206 (@Transfer.Prog.rep_readType _ _ _ _ _ q203) :); have q209 := (Rep.reidx (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _
          (@Rep.reidx _ _ _ t q19 q20 q73) q186) q189) q197 :); have q210 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q197.stage)
          (@Transfer.tr_std q197.stage Type ℕ) :); have q211 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NSA.Arr I (stamps V.wire)) _ (fun i => q2 (q6.run (q18.run (q73.run (q186.run (q189.run
          (q197.run i)))))) → Coin (q4 (q6.run (q18.run (q73.run (q186.run (q189.run (q197.run i))))))) (q7 (q18.run (q73.run (q186.run (q189.run (q197.run i))))))) q210 (@Transfer.Prog.rep_readType _ _ _ _ _ q207) :);
          have q212 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr (fixed ℕ) (NSA.Arr I (stamps V.wire))) _ t _ (fun i => q19 (q73.run (q186.run (q189.run (q197.run i))))) q211 q209 :);
          have q213 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q188 _ (fun i => q190 (q197.run i)) q212 (Rep.reidx q191 q197) :); have q214 := (@Transfer.Prog.models_push q197.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr I (stamps V.wire)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty I) (stamps V.wire)) (ieval t q188) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q18.run (q73.run (q186.run (q189.run (q197.run i))))))⟩, Coin (q4 (q6.run (q18.run (q73.run (q186.run (q189.run
          (q197.run i))))))) (q7 (q18.run (q73.run (q186.run (q189.run (q197.run i))))))⟩) (fun i => q19 (q73.run (q186.run (q189.run (q197.run i)))) (q190 (q197.run i))) q207 (Transfer.Prog.rep_read _ _ _ _ _ q208 _ q213) :);
          have q215 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q196 _ q198 q214 q199 :); have q216 := (@Transfer.Prog.models_push q197.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps V.wire)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) V.wire.val) (ieval (ieval t q188) q196) (fun i =>
          ⟨⟨PUnit.unit, q4 (q6.run (q18.run (q73.run (q186.run (q189.run (q197.run i))))))⟩, q7 (q18.run (q73.run (q186.run (q189.run (q197.run i)))))⟩) (fun i => q19 (q73.run (q186.run (q189.run (q197.run i)))) (q190 (q197.run i))
          (q198 i)) q203 (Transfer.Prog.rep_read _ _ _ _ _ q205 _ q215) :); have q217 := (@Transfer.Prog.models_push q197.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches V.wire)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) V.wire.val) (Stamp.batch (ieval (ieval t q188) q196))
          (fun i => ⟨⟨PUnit.unit, q4 (q6.run (q18.run (q73.run (q186.run (q189.run (q197.run i))))))⟩, q7 (q18.run (q73.run (q186.run (q189.run (q197.run i)))))⟩) (fun i => Coin.batch (q19 (q73.run (q186.run (q189.run (q197.run i)))) (q190
          (q197.run i)) (q198 i))) q203 (Transfer.Prog.rep_read _ _ _ _ _ q204 _ q216) :); have q218 := (Transfer.Prog.tr_readProp _ (fun ρ => SlotList.All ρ.2.l (Catalog.Tok.Fits ρ.1.1.2.s.M)) _ _ q217 :);
          have q219 := (@Batch.depth._proof_1 z V.wire (Stamp.batch (ieval (ieval t q188) q196)) :); have q220 := (@Transfer.Prog.models_empty q197.stage :); have q221 := (Transfer.Prog.rep_read _ _ _ _ _ q219 _ q217 :);
          have q222 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Stamp.depth (ieval (ieval t q188) q196)) _ (fun i => dmax (q4 (q6.run (q18.run (q73.run (q186.run (q189.run (q197.run i))))))) (Coin.batch (q19 (q73.run (q186.run
          (q189.run (q197.run i)))) (q190 (q197.run i)) (q198 i))).l) q220 q221 :); have q225 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ m _ (fun i => q21 (q73.run (q186.run (q189.run (q197.run i))))) q220
          (Rep.reidx q224 q197) :); have q227 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.A _ (fun i => q23 (q73.run (q186.run (q189.run (q197.run i))))) q220 (Rep.reidx q226 q197) :);
          have q228 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Nat.cast M) _ (fun i => Nat.cast M) q227 (@Transfer.tr_std q197.stage ℝ (Nat.cast M)) :); have q229 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (z.A * Nat.cast M) _ (fun i => q23 (q73.run (q186.run (q189.run (q197.run i)))) * Nat.cast M) q225 (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q228) :); have q230 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ c _ (fun i =>
          max (q21 (q73.run (q186.run (q189.run (q197.run i))))) (q23 (q73.run (q186.run (q189.run (q197.run i)))) * Nat.cast M)) q220 (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q229) :); have q233 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMinHy._proof_1 ℕ instMinNat q188 N) _ (@Transfer.Prog.models_push _ _ _ _ _ N _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q188 _ _ q220 (Rep.reidx q191 q197)) (@Rep.reidx _ _ _ N _ q193 q197)) :);
          have q234 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min q188 N) _ (fun i => min (q190 (q197.run i)) (q25 (q73.run (q186.run (q189.run (q197.run i)))))) q220 q233 :); have q235 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min q188 N)) _ (fun i => Nat.cast (min (q190 (q197.run i)) (q25 (q73.run (q186.run (q189.run (q197.run i))))))) q220 (Transfer.Prog.rep_read _ _ _ _ _ q232 _ q234) :);
          have q237 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ k _ (fun i => q27 (q73.run (q186.run (q189.run (q197.run i))))) q235 (Rep.reidx q236 q197) :); have q238 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (hnatCast (min q188 N) * k) _ (fun i => Nat.cast (min (q190 (q197.run i)) (q25 (q73.run (q186.run (q189.run (q197.run i)))))) * q27 (q73.run (q186.run (q189.run (q197.run i))))) q230
          (Transfer.Prog.rep_read _ _ _ _ _ q231 _ q237) :); have q239 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (d q188) _ (fun i => max (q21 (q73.run (q186.run (q189.run (q197.run i))))) (q23 (q73.run (q186.run (q189.run
          (q197.run i)))) * Nat.cast M) + Nat.cast (min (q190 (q197.run i)) (q25 (q73.run (q186.run (q189.run (q197.run i)))))) * q27 (q73.run (q186.run (q189.run (q197.run i))))) q222 (Transfer.Prog.rep_read _ _ _ _ _ q223 _ q238) :);
          have q240 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q239 :); (Transfer.tr_and (Stamp.Fits (ieval (ieval t q188) q196)) _ _ _ q218 q240 :) :); have q243 := (@Transfer.tr_all q189.stage I (fun i => q2 (q6.run
          (q18.run (q73.run (q186.run (q189.run i)))))) (fun i => Stamp.Valid (d q188) (ieval (ieval t q188) i)) (fun i i_1 => SlotList.All (Coin.batch (q19 (q73.run (q186.run (q189.run i))) (q190 i) i_1)).l (Catalog.Tok.Fits (q4 (q6.run
          (q18.run (q73.run (q186.run (q189.run i)))))).s.M) ∧ dmax (q4 (q6.run (q18.run (q73.run (q186.run (q189.run i)))))) (Coin.batch (q19 (q73.run (q186.run (q189.run i))) (q190 i) i_1)).l ≤ max (q21 (q73.run (q186.run (q189.run i))))
          (q23 (q73.run (q186.run (q189.run i))) * Nat.cast M) + Nat.cast (min (q190 i) (q25 (q73.run (q186.run (q189.run i))))) * q27 (q73.run (q186.run (q189.run i)))) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q6) q18) q73) q186) q189) q242 :); (Transfer.tr_arrow _ _ _ _ q195 q243 :) :); have q245 := (Transfer.tr_all _ _ (fun n => n ≤ N → ∀ (i : NSA.Obj.El I), Stamp.Valid (d n) (ieval (ieval t n) i)) (fun i n => n ≤ q25
          (q73.run (q186.run i)) → ∀ (i_1 : q2 (q6.run (q18.run (q73.run (q186.run i))))), SlotList.All (Coin.batch (q19 (q73.run (q186.run i)) n i_1)).l (Catalog.Tok.Fits (q4 (q6.run (q18.run (q73.run (q186.run i))))).s.M) ∧ dmax (q4
          (q6.run (q18.run (q73.run (q186.run i))))) (Coin.batch (q19 (q73.run (q186.run i)) n i_1)).l ≤ max (q21 (q73.run (q186.run i))) (q23 (q73.run (q186.run i)) * Nat.cast M) + Nat.cast (min n (q25 (q73.run (q186.run i)))) * q27
          (q73.run (q186.run i))) (@Transfer.tr_std q186.stage Type ℕ) q244 :); have q248 := (fun (q246 : ShelfModel.Sample) => q0 _ _ _ _ _ _ _ (q74 (q186.run q246)) (q187 q246) :); (Transfer.doneBase q186.stage _
          (Transfer.finish _ _ q245 q248) :) :); (Transfer.dischargeProof _ _ _ succ _ q185 q250 :) :); (Transfer.dischargeProof _ _ _ start _ q72 q251 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q18.stage Type ℝ) q252 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℕ) q254 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℝ) q256 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℝ) q258 :) :); (Transfer.discharge _ _ (NSA.Arr (fixed ℕ) (NSA.Arr I (stamps V.wire))) _ _ q17 q260 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q4 (@Transfer.Prog.models_empty q1) q5)) q262 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
          (Type 2) Frame) q264 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q266 :)
        exact Transfer.doneClose _ _ q268); clear N lt I tp x hx f hf this a m k r hm hk run s hs y t z0 step c d bounds init fallback U w calls agrees nxt start succ; intro I capture capture t m capture N k start succ)
    intro n h
    induction n with
    | zero => exact start
    | succ n ih => exact succ n h (ih (Nat.le_of_lt h))
  exact ⟨w,by unfold w U d; exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El (fixed ℕ)) (β := fun i x => NSA.Obj.El I → Obj.Sub V) fun J r x a => plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => Obj.Sub V) fun J_1 r x_1 a =>
                Plot.app (α := fun i => (C z).Zone V.wire) (β := fun i x => Obj.Sub V) (Plot.app (α := fun i => HX.Obj (C z)) (β := fun i x => (C z).Zone x.wire → Obj.Sub x) (Obj.legal_hull J_1) (legal_auto V J_1)) (x := fun i => Batch.zone
                (Stamp.batch (Stamp.ensure (cap N c k (x (ieval r i))) (ieval (ieval t (x (ieval r i))) (x_1 i)))) (fallback (x (ieval r i)) (x_1 i))) (Plot.app (α := fun i => Batch.Ready (Stamp.batch (Stamp.ensure (cap N c k (x
    (ieval r i))) (ieval (ieval t (x (ieval r i))) (x_1 i))))) (β := fun i x => (Lab.model (Slice Oracle.master (cold z))).Zone V.wire) (Plot.app (α := fun i => Batch V.wire) (β := fun i x => Batch.Ready x → (Lab.model (Slice Oracle.master
    (cold z))).Zone V.wire) (Plot.app (α := fun i => (Input.sig z).Wire) (β := fun i x => (x_2 : Batch x) → Batch.Ready x_2 → (Lab.model (Slice Oracle.master (cold z))).Zone x) (Batch.legal_zone J_1) (legal_auto V.wire J_1)) (x := fun i =>
    Stamp.batch (Stamp.ensure (cap N c k (x (ieval r i))) (ieval (ieval t (x (ieval r i))) (x_1 i)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Coin ρ.1.2 ρ.2) (fun ρ => Bundle
    (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (fun ρ => Coin.batch ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) (fun ρ => Coin ρ.1.2 ρ.2)
    (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (Frame.toPalette ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) V.wire.1) J_1) (@plot_ite _
    (fun i => Stamp V.wire) _ _ (fun i => Stamp.Valid (cap N c k (x (ieval r i))) (ieval (ieval t (x (ieval r i))) (x_1 i))) (fun i => Classical.propDecidable (Stamp.Valid (cap N c k (x (ieval r i))) (ieval (ieval t (x (ieval r i)))
    (x_1 i)))) _ _ (Plot.app (α := fun i => Prop) (β := fun i x => Prop) (f := fun i => And (Stamp.Fits (ieval (ieval t (x (ieval r i))) (x_1 i)))) (Plot.app (α := fun i => Prop) (β := fun i x => Prop → Prop) (f := fun x => And)
    (legal_and J_1) (x := fun i => Stamp.Fits (ieval (ieval t (x (ieval r i))) (x_1 i))) (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Bundle (g := (Frame.toPalette ρ.1.2).g)
    (Catalog.tokens (Frame.toPalette ρ.1.2).C) ρ.2) (fun ρ => SlotList.All (W := Catalog.Key (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) (Bundle.l (α := ρ.1.2) ρ.2) (Catalog.Tok.Fits
    (Frame.toPalette ρ.1.1.2).s.M)) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) (fun ρ => Bundle (g := (Frame.toPalette ρ.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.2).C) ρ.2) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
                (fun ρ => Shape (Frame.toPalette ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                  (fixed Frame) Transfer.Prog.empty z.2) V.wire.1) J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Coin ρ.1.2 ρ.2) (fun ρ => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (fun ρ => Coin.batch ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) (fun ρ => Coin ρ.1.2 ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (Frame.toPalette ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) V.wire.1) J_1) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => NSA.Obj.El (stamps V.wire)) (f := fun i => ieval (ieval t (x (ieval r i)))) (Plot.app (α := fun i => NSA.Obj.El (I ⟶ᵢ stamps V.wire)) (β := fun i x => NSA.Obj.El I → NSA.Obj.El (stamps V.wire)) (Plot.app (α := fun i => Obj) (β := fun i x => NSA.Obj.El (I ⟶ᵢ x) → NSA.Obj.El I → NSA.Obj.El x) (Plot.app (α := fun i => Obj) (β := fun i x => (B : Obj.{0}) → NSA.Obj.El (x ⟶ᵢ B) → NSA.Obj.El x → NSA.Obj.El B) (legal_ieval J_1) (legal_auto I J_1)) (legal_auto (stamps V.wire) J_1)) (x := fun i => ieval t (x (ieval r i))) (Plot.app (α := fun i => NSA.Obj.El (fixed ℕ)) (β := fun i x => NSA.Obj.El (I ⟶ᵢ stamps V.wire)) (legal_ieval_const t J_1) (x := fun i => x (ieval r i)) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El (fixed ℕ)) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => NSA.Obj.El (fixed ℕ)) ‹Plot (α := fun i => NSA.Obj.El (fixed ℕ)) (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (x := fun i => x_1 i) ‹Plot (α := fun i => NSA.Obj.El I) (S := internalSpace Dyn) x_1›)))))) (x := fun i => Stamp.depth (ieval (ieval t (x (ieval r i))) (x_1 i)) ≤ cap N c k (x (ieval r i))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => LE.le (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Bundle (g := (Frame.toPalette ρ.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.2).C) ρ.2) (fun ρ => ℝ) (fun ρ => dmax ρ.1.1.2 (Bundle.l (α := ρ.1.2) ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) (fun ρ => Bundle (g := (Frame.toPalette ρ.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.2).C) ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (Frame.toPalette ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) V.wire.1) J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape
                (Frame.toPalette ρ.2).g) × Coin ρ.1.2 ρ.2) (fun ρ => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (fun ρ => Coin.batch ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) (fun ρ => Coin ρ.1.2 ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (Frame.toPalette ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) V.wire.1) J_1) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => NSA.Obj.El (stamps V.wire)) (f := fun i => ieval (ieval t (x (ieval r i)))) (Plot.app (α := fun i => NSA.Obj.El (I ⟶ᵢ stamps V.wire)) (β := fun i x => NSA.Obj.El I → NSA.Obj.El (stamps V.wire)) (Plot.app (α := fun i => Obj) (β := fun i x => NSA.Obj.El (I ⟶ᵢ x) → NSA.Obj.El I → NSA.Obj.El x) (Plot.app (α := fun i => Obj) (β := fun i x => (B : Obj.{0}) → NSA.Obj.El (x ⟶ᵢ B) → NSA.Obj.El x → NSA.Obj.El B) (legal_ieval J_1) (legal_auto I J_1)) (legal_auto (stamps V.wire) J_1)) (x := fun i => ieval t (x (ieval r i))) (Plot.app (α := fun i => NSA.Obj.El (fixed ℕ)) (β := fun i x => NSA.Obj.El (I ⟶ᵢ stamps V.wire)) (legal_ieval_const t J_1) (x := fun i => x (ieval r i)) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El (fixed ℕ)) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => NSA.Obj.El (fixed ℕ)) ‹Plot (α := fun i => NSA.Obj.El (fixed ℕ)) (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (x := fun i => x_1 i) ‹Plot (α := fun i => NSA.Obj.El I) (S := internalSpace Dyn) x_1›)))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => HAdd.hAdd (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty c) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => HMul.hMul (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El (fixed ℕ)) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => NSA.Obj.El (fixed ℕ)) ‹Plot (α := fun i => NSA.Obj.El (fixed ℕ)) (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))
                (legal_auto N J_1)))))) (legal_auto k J_1)))))))) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => NSA.Obj.El (stamps V.wire)) (f := fun i => ieval (ieval t (x (ieval r i)))) (Plot.app (α := fun i => NSA.Obj.El (I ⟶ᵢ stamps V.wire)) (β := fun i x => NSA.Obj.El I → NSA.Obj.El (stamps V.wire)) (Plot.app (α := fun i => Obj) (β := fun i x => NSA.Obj.El (I ⟶ᵢ x) → NSA.Obj.El I → NSA.Obj.El x) (Plot.app (α := fun i => Obj) (β := fun i x => (B : Obj.{0}) → NSA.Obj.El (x ⟶ᵢ B) → NSA.Obj.El x → NSA.Obj.El B) (legal_ieval J_1) (legal_auto I J_1)) (legal_auto (stamps V.wire) J_1)) (x := fun i => ieval t (x (ieval r i))) (Plot.app (α := fun i => NSA.Obj.El (fixed ℕ)) (β := fun i x => NSA.Obj.El (I ⟶ᵢ stamps V.wire)) (legal_ieval_const t J_1) (x := fun i => x (ieval r i)) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El (fixed ℕ)) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => NSA.Obj.El (fixed ℕ)) ‹Plot (α := fun i => NSA.Obj.El (fixed ℕ)) (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (x := fun i => x_1 i) ‹Plot (α := fun i => NSA.Obj.El I) (S := internalSpace Dyn) x_1›) (legal_auto (Stamp.pad V.wire) J_1))))) (x := fun i => fallback (x (ieval r i)) (x_1 i)) (plot_proof (p := fun i => Batch.Ready (Stamp.batch (Stamp.ensure (cap N c k (x (ieval r i))) (ieval (ieval t (x (ieval r i))) (x_1 i))))) fun i => fallback (x (ieval r i)) (x_1 i))),funext (fun i => agrees (init i)),
    fun n h i => agrees (nxt n h (valid _ h.le) i)⟩
