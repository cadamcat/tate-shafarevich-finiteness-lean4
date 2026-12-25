-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Parcel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

def Batch.stage (x : Batch a) : Stage z := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens
  (delta% (delta% (delta% ρ.1).1).2).C))) (fun ρ => Bundle.ctx (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) (contexts z) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                                  (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                  (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                                  (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q18 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i)))
                                                  (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage)
                                                  (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13
                                                  (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q11 q14 q12 :);
                                                  have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q13 :); have q17 := (@Transfer.Prog.fits q10.stage
                                                  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Bundle.ctx ρ.2)
                                                  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                                                  Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) (contexts z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
                                                  (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩) q15 q16 :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q18 :) :); (Transfer.discharge _ _
                                                  (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q19 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q21 :)
                                                exact Transfer.doneClose _ _ q23))

/-- Small arity, active tokens. -/
abbrev Batch.Ready (x : Batch a) := x.stage.Sound

namespace Plan
open FiniteEnum

theorem legal_foot : Legal (@Plan.foot z) := by unfold foot; exact fun I => plot_fun (α := fun i => (Input.sig z).Wire) (β := fun i x => Plan x → Obj.El (HFinset (keys (abc z)))) fun J r x a => plot_fun (α := fun i => Plan (x i))
                                                  (β := fun i x => Obj.El (HFinset (keys (abc z)))) fun J_1 r x_1 a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2)
                                                  (fun ρ => Union.union (self := @Finset.instUnion _ fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ =>
  Finset ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys (abc z))) J_1)
  (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Claim (letters ρ.2))) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => roots ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset
  (Alphabet.Claim (letters ρ.2))) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) (Plot.app (α := fun i => Card (stock z) (socket (x (ieval r i)))) (β := fun i x => Guard (abc z))
  (Plot.app (α := fun i => Target (abc z)) (β := fun i x => Card (stock z) x → Guard (abc z)) (Card.legal_g J_1) (x := fun i => socket (x (ieval r i))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g)
  (fun ρ => (letters ρ.1.2).Target) (fun ρ => port ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (Frame.toPalette ρ.2).g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty z.2) J_1) (plot_val (α := fun i => Obj.El (Input.shapes z)) (p := fun i a => Input.Active z a) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => (Input.sig z).Wire) (T := internalSpace Dyn)
  (f := fun x_2 => x) (Plot.asLegal (α := fun i => (Input.sig z).Wire) ‹Plot (α := fun i => (Input.sig z).Wire) (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_1)
  (plot_id J_1))))))) (x := fun i => x_1 i) ‹Plot (α := fun i => Plan (x (ieval r i))) (S := Card.space) x_1›)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ =>
  Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => @DFinsupp.support _ (fun k => Alphabet.Coef ρ.1.1.2 k.tag ρ.1.2) (fun a b => Classical.propDecidable (a = b)) _ (fun i x => instDecidableNot (dp := Classical.propDecidable (x = 0))) ρ.2)
  (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Target ρ.2) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) J_1)
  (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) (fun ρ => (letters ρ.1.2).Target) (fun ρ => port ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape
    (Frame.toPalette ρ.2).g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) (plot_val (α := fun i => Obj.El (Input.shapes z)) (p := fun i a => Input.Active z a) (Plot.app
    (α := fun i => Obj.El ↑J) (β := fun i x => (Input.sig z).Wire) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => (Input.sig z).Wire) ‹Plot (α := fun i => (Input.sig z).Wire) (S := internalSpace Dyn) x› J_1)
    (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_1)
    (plot_id J_1))))))) (Plot.app (α := fun i => Card (stock z) (socket (x (ieval r i)))) (β := fun i x_2 => Expr (socket (x (ieval r i)))) (Plot.app (α := fun i => Target (abc z)) (β := fun i x => Card (stock z) x → Expr x) (Card.legal_x J_1) (x := fun i => socket (x (ieval r i))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) (fun ρ => (letters ρ.1.2).Target) (fun ρ => port ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (Frame.toPalette ρ.2).g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) (plot_val (α := fun i => Obj.El (Input.shapes z)) (p := fun i a => Input.Active z a) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => (Input.sig z).Wire) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => (Input.sig z).Wire) ‹Plot (α := fun i => (Input.sig z).Wire) (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))))) (x := fun i => x_1 i) ‹Plot (α := fun i => Plan (x (ieval r i))) (S := Card.space) x_1›))))

section

def srcRaw (s : Foot z) : z.shapes := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters (delta% ρ.2)))) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (fun ρ => Parcel.src (delta% ρ.2)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters (delta% ρ.2)))) (Foot z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) s) (Input.shapes z) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                             (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                             (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q6 :);
                                             have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _ (fun i => Alphabet.Key (letters (q2 i))) (@Transfer.Prog.models_empty q1) q7 :);
                                             have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q8 :); have q17 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q2 (q10.run i)))))
                                             (q12 : Rep q10.stage s q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
                                             (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) _ s _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                             Shape ρ.2.g) _ _ q13 :); have q16 := (@Transfer.Prog.fits q10.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Shape ρ.1.2.g) (fun ρ => Parcel.src ρ.2)
                                             (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) s)
                                             (Input.shapes z) (fun i => ⟨⟨PUnit.unit, q2 (q10.run i)⟩, q11 i⟩) q14 q15 :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _ (Foot z) _ _ q9 q17 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q18 :)
                                           exact Transfer.doneClose _ _ q20))
def testRaw (g : Guard (abc z)) : z.shapes := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Claim (letters (delta% ρ.2)))) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (fun ρ => Parcel.testSrc (delta% ρ.2))
  (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Claim (letters (delta% ρ.2)))) (HFinset (claims (abc z))) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) g)
  (Input.shapes z) (by
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                     (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q6 :);
                                                     have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims (abc z)) _ (fun i => Alphabet.Claim (letters (q2 i)))
                                                     (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q8 :); have q17 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Finset
                                                     (Alphabet.Claim (letters (q2 (q10.run i))))) (q12 : Rep q10.stage g q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q10.run i))
                                                     (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) (HFinset (claims
                                                     (abc z))) _ g _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q13 :); have q16 := (@Transfer.Prog.fits q10.stage
                                                     ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Claim (letters ρ.2))) (fun ρ => Shape ρ.1.2.g) (fun ρ => Parcel.testSrc ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                                                     Finset (Alphabet.Claim (letters ρ.2))) (HFinset (claims (abc z))) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) g) (Input.shapes z) (fun i =>
                                                     ⟨⟨PUnit.unit, q2 (q10.run i)⟩, q11 i⟩) q14 q15 :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _ (HFinset (claims (abc z))) _ _ q9 q17 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q19 :)
                                                   exact Transfer.doneClose _ _ q21))

theorem active_src {s} (h : (stock z).Fits s) : z.Active (srcRaw s) := by
  have := h.1
  let w := opack fun i => rawShape (Key.tag (atIdx s i))
  rw [show srcRaw s = z.pi₀ w from by (suffices q0 : ∀ (capture : Frame), ∀ {x7 : Finset (Alphabet.Key (letters capture))}, @Eq (Shape capture.g) (Parcel.src x7) (@dite (Shape capture.g) (Finite (FiniteEnum.Seq x7)) (Classical.propDecidable
                                         (Finite (FiniteEnum.Seq x7))) (fun x => Shape.pi fun i => ((fun i => DFunLike.coe (emb x7) i) i).tag.a) (fun x => Shape.empty capture.g)) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q8 := keys (abc z)
                                          have q33 := fun (q14 : ShelfModel.Stage) => have q31 := (fun (q15 : ShelfModel.Sample → Frame) (q16 : Rep q14 z.f q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                            (fixed Frame) _ z.f _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q15 i)) (@Transfer.Prog.models_empty q14) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q19 :);
                                            have q21 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Key (letters (q15 i))) (@Transfer.Prog.models_empty q14) q20 :);
                                            have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q21 :); have q30 := (fun (q23 : Reidx q14) (q24 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q15 (q23.run i)))))
                                            (q25 : Rep q23.stage s q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q15 (q23.run i)) (@Transfer.Prog.models_empty q23.stage)
                                            (Rep.reidx q16 q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) _ s _ q24 q26 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                            Shape ρ.2.g) _ _ q26 :); have q29 := (@Transfer.Prog.fits q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Shape ρ.1.2.g) (fun ρ => Parcel.src ρ.2)
                                            (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) s)
                                            (Input.shapes z) (fun i => ⟨⟨PUnit.unit, q15 (q23.run i)⟩, q24 i⟩) q27 q28 :); (Transfer.doneBase q23.stage _ q29 :) :); (Transfer.discharge _ _ (Foot z) _ _ q22 q30 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Frame) q31 :)
                                          let q37 := FiniteEnum.idx s
                                          have q62 := @rawShape._proof_1 z
                                          have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
                                            (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q6 :); have q9 := (Transfer.Prog.models_push _
                                            (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Key (letters (q2 i))) (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                            Finset ρ.2) _ _ q9 :); have q71 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q2 (q11.run i))))) (q13 : Rep q11.stage s q12) =>
                                            have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                                            have q35 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) _ s _ q12 q34 q13 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (Transfer.doneClose _ _ q33) _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Key (letters (q2 (q11.run i))))
                                            (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage)
                                            (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q34))) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q8) _ s _ q12 q38 q13 :);
                                            have q40 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q37 _ (fun i =>
                                            FiniteEnum.Seq (q12 i)) q34 q40 :); have q63 : (∀ (q42 : Obj.El q37) (q43 : Reidx q11.stage) (q44 : (i : ShelfModel.Sample) → FiniteEnum.Seq (A := Alphabet.Key (letters (q2 (q11.run
                                                                                  (q43.run i))))) (q12 (q43.run i))), Rep q43.stage (α := fun (i : ShelfModel.Sample) => FiniteEnum.Seq (A := Alphabet.Key (letters (q2 (q11.run (q43.run i)))))
                                                                                  (q12 (q43.run i))) q42 q44 → Rep q43.stage (α := fun (i : ShelfModel.Sample) => Shape (Frame.toPalette (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) =>
                                                                                  (letters (ρ.snd (β := fun (x : PUnit.{1}) => Frame))).Tag) (Sigma.mk (β := fun (x : PUnit.{1}) => Frame) PUnit.unit (q2 (q11.run (q43.run i))))
                                                                                  (Alphabet.Key.tag (DFunLike.coe (F := FiniteEnum.Seq (A := Alphabet.Key (letters (q2 (q11.run (q43.run i))))) (q12 (q43.run i)) ↪ Alphabet.Key (letters (q2
                                                                                  (q11.run (q43.run i))))) (β := fun (x : FiniteEnum.Seq (A := Alphabet.Key (letters (q2 (q11.run (q43.run i))))) (q12 (q43.run i))) => Alphabet.Key (letters
                                                                                  (q2 (q11.run (q43.run i))))) (emb (q12 (q43.run i))) (q44 i)))).1.2).g) (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × (letters ρ.2).Tag) (fun
                                                                                  (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (letters ρ.2).Tag) => Shape (Frame.toPalette ρ.1.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (letters ρ.2).Tag) =>
                                                                                  SocketKind.a ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => (letters ρ.2).Tag) (tags (abc z))
                                                                                  (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Key.tag (ieval (atIdx s) q42))) (Input.shapes z) (q62
                                                                                  (Key.tag (ieval (atIdx s) q42)))) fun (i : ShelfModel.Sample) => SocketKind.a (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => (letters (ρ.snd (β := fun
                                                                                  (x : PUnit.{1}) => Frame))).Tag) (Sigma.mk (β := fun (x : PUnit.{1}) => Frame) PUnit.unit (q2 (q11.run (q43.run i)))) (Alphabet.Key.tag (DFunLike.coe
                                                                                  (F := FiniteEnum.Seq (A := Alphabet.Key (letters (q2 (q11.run (q43.run i))))) (q12 (q43.run i)) ↪ Alphabet.Key (letters (q2 (q11.run (q43.run i))))) (β := fun
                                                                                  (x : FiniteEnum.Seq (A := Alphabet.Key (letters (q2 (q11.run (q43.run i))))) (q12 (q43.run i))) => Alphabet.Key (letters (q2 (q11.run (q43.run i))))) (emb
                                                                                  (q12 (q43.run i))) (q44 i)))).2) := (fun (q42 : Obj.El q37) (q43 : Reidx q11.stage) (q44 : (i : ShelfModel.Sample) → FiniteEnum.Seq (q12 (q43.run i)))
                                            (q45 : Rep q43.stage q42 q44) => let q46 := (ieval (atIdx s) q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q43.run i)))
                                            (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q3 q11) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2
                                            (q11.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q47) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                            (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Key (letters (q2 (q11.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q48) :);
                                            have q50 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q8) _ s _ (fun i => q12 (q43.run i)) q49 (Rep.reidx q13 q43) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                            FiniteEnum.Seq ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q37 _ (fun i => FiniteEnum.Seq (q12 (q43.run i)))
                                            (@Transfer.Prog.models_empty q43.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Key (letters (q2 (q11.run
                                            (q43.run i))))) q52 (@Transfer.Prog.rep_readType _ _ _ _ _ q48) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@atIdx._proof_1 q8 s) _ q50 :); have q55 := (@Transfer.Prog.models_push q43.stage
                                            ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr q37 q8) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 1) (GermKit.U.standard (Type 1))
                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q37) q8) (atIdx s) (fun i => ⟨⟨PUnit.unit, FiniteEnum.Seq (q12 (q43.run i))⟩, Alphabet.Key (letters (q2
                                            (q11.run (q43.run i))))⟩) (fun i i_1 => DFunLike.coe (emb (q12 (q43.run i))) i_1) q53 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q37 _ q42 _ q44 q55 q45 :);
                                            have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q37 q8 (atIdx s) q42) _ q56 :); have q58 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                            Alphabet.Key ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q46 (fun i => ⟨PUnit.unit, letters (q2 (q11.run (q43.run i)))⟩) (fun i =>
                                            DFunLike.coe (emb (q12 (q43.run i))) (q44 i)) q48 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.tag._proof_1 (abc z) q46) _ q58 :); have q60 := (@Transfer.Prog.models_push q43.stage
                                            ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Tag) (tags (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Key.tag q46) (fun i => ⟨PUnit.unit, q2
                                            (q11.run (q43.run i))⟩) (fun i => (DFunLike.coe (emb (q12 (q43.run i))) (q44 i)).tag) q47 q59 :); (Transfer.Prog.rep_read _ _ _ _ _ (@rawShape._proof_1 z (Key.tag q46)) _ q60 :) :);
                                            have q64 := (opack_rep q37 (Input.shapes z) (fun i => rawShape (Key.tag (ieval (atIdx s) i))) _ _ (fun i i_1 => (DFunLike.coe (emb (q12 i)) i_1).tag.a) q40
                                            (@Transfer.Prog.rep_readType _ _ _ _ _ q34) q63 :); have q65 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => ρ.2 → Shape ρ.1.2.g) (NSA.Arr q37
                                            (Input.shapes z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                            (fixed Frame) Transfer.Prog.empty z.f) q37) w (fun i => ⟨⟨PUnit.unit, q2 (q11.run i)⟩, FiniteEnum.Seq (q12 i)⟩) (fun i i_1 => (DFunLike.coe (emb (q12 i)) i_1).tag.a) q41 q64 :);
                                            have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.pi₀._proof_1 z q37 w) _ q65 :); have q67 := (Transfer.tr_eq _ _ (srcRaw s) (Input.pi₀ z w) _ _ q36 q66 :); have q69 := (fun
                                            (q68 : ShelfModel.Sample) => @q0 (q2 (q11.run q68)) (q12 q68) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q67 q69) :) :); (Transfer.discharge _ _ (HFinset q8) _ _ q10 q71 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q72 :)
                                          exact Transfer.doneClose _ _ q74); clear s h this w; intro capture s); rw [dif_pos (by infer_instance)]]
  apply z.pi_active
  intro i; unfold w; rw [opack_apply (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × (letters ρ.2).Tag) (fun ρ => Shape ρ.1.2.g) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Tag) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key ρ.2)
    (fun ρ => ρ.1.2.Tag) (fun ρ => ρ.2.tag) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) J)
    (Plot.app (legal_ieval_const (atIdx s) J) ‹Plot x›)))))]
  exact (h.2 _ (mem ..)).1.1

theorem active_test {g} (h : (stock z).Ok g) : z.Active (testRaw g) := by
  have := h.1
  let w := opack fun i => targetShape (Claim.target (atIdx g i))
  rw [show testRaw g = z.pi₀ w from by (suffices q0 : ∀ (capture : Frame), ∀ {x7 : Finset (Alphabet.Claim (letters capture))}, @Eq (Shape capture.g) (Parcel.testSrc x7) (@dite (Shape capture.g) (Finite (FiniteEnum.Seq x7))
                                          (Classical.propDecidable (Finite (FiniteEnum.Seq x7))) (fun x => Shape.pi fun i => ((fun i => DFunLike.coe (emb x7) i) i).target.a) (fun x => Shape.empty capture.g)) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           let q8 := claims (abc z)
                                           let q14 := HFinset q8
                                           have q34 := fun (q15 : ShelfModel.Stage) => have q32 := (fun (q16 : ShelfModel.Sample → Frame) (q17 : Rep q15 z.f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                             (fixed Frame) _ z.f _ q16 (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q16 i)) (@Transfer.Prog.models_empty q15) q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q20 :);
                                             have q22 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Claim (letters (q16 i))) (@Transfer.Prog.models_empty q15) q21 :);
                                             have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q22 :); have q31 := (fun (q24 : Reidx q15) (q25 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q16
                                             (q24.run i))))) (q26 : Rep q24.stage g q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q16 (q24.run i)) (@Transfer.Prog.models_empty q24.stage)
                                             (Rep.reidx q17 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q14 _ g _ q25 q27 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                             Shape ρ.2.g) _ _ q27 :); have q30 := (@Transfer.Prog.fits q24.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Claim (letters ρ.2))) (fun ρ => Shape ρ.1.2.g) (fun ρ => Parcel.testSrc ρ.2)
                                             (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) g)
                                             (Input.shapes z) (fun i => ⟨⟨PUnit.unit, q16 (q24.run i)⟩, q25 i⟩) q28 q29 :); (Transfer.doneBase q24.stage _ q30 :) :); (Transfer.discharge _ _ q14 _ _ q23 q31 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 2) Frame) q32 :)
                                           let q38 := FiniteEnum.idx g
                                           have q63 := @targetShape._proof_1 z
                                           have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                             (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                             (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q6 :);
                                             have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Claim (letters (q2 i))) (@Transfer.Prog.models_empty q1) q7 :);
                                             have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q9 :); have q72 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q11.run i)))))
                                             (q13 : Rep q11.stage g q12) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
                                             (Rep.reidx q3 q11) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q14 _ g _ q12 q35 q13 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (Transfer.doneClose _ _ q34) _ q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Claim (letters (q2 (q11.run i))))
                                             (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage)
                                             (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q35))) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ g _ q12 q39 q13 :);
                                             have q41 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q38 _ (fun i =>
                                             FiniteEnum.Seq (q12 i)) q35 q41 :); have q64 : (∀ (q43 : Obj.El q38) (q44 : Reidx q11.stage) (q45 : (i : ShelfModel.Sample) → FiniteEnum.Seq (A := Alphabet.Claim (letters (q2 (q11.run
                                                                                   (q44.run i))))) (q12 (q44.run i))), Rep q44.stage (α := fun (i : ShelfModel.Sample) => FiniteEnum.Seq (A := Alphabet.Claim (letters (q2 (q11.run
                                                                                   (q44.run i))))) (q12 (q44.run i))) q43 q45 → Rep q44.stage (α := fun (i : ShelfModel.Sample) => Shape (Frame.toPalette (Sigma.mk (β := fun
                                                                                   (ρ : (_ : PUnit.{1}) × Frame) => (letters (ρ.snd (β := fun (x : PUnit.{1}) => Frame))).Target) (Sigma.mk (β := fun (x : PUnit.{1}) => Frame) PUnit.unit (q2
                                                                                   (q11.run (q44.run i)))) (Alphabet.Claim.target (DFunLike.coe (F := FiniteEnum.Seq (A := Alphabet.Claim (letters (q2 (q11.run (q44.run i))))) (q12
                                                                                   (q44.run i)) ↪ Alphabet.Claim (letters (q2 (q11.run (q44.run i))))) (β := fun (x : FiniteEnum.Seq (A := Alphabet.Claim (letters (q2 (q11.run (q44.run i)))))
                                                                                   (q12 (q44.run i))) => Alphabet.Claim (letters (q2 (q11.run (q44.run i))))) (emb (q12 (q44.run i))) (q45 i)))).1.2).g) (Transfer.Prog.read
                                                                                   ((ρ : (_ : PUnit.{1}) × Frame) × (letters ρ.2).Target) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (letters ρ.2).Target) => Shape (Frame.toPalette ρ.1.2).g)
                                                                                   (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (letters ρ.2).Target) => SocketType.a ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun
                                                                                   (ρ : (_ : PUnit.{1}) × Frame) => (letters ρ.2).Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame)
                                                                                   (fixed Frame) Transfer.Prog.empty z.f) (Claim.target (ieval (atIdx g) q43))) (Input.shapes z) (q63 (Claim.target (ieval (atIdx g) q43)))) fun
                                                                                   (i : ShelfModel.Sample) => SocketType.a (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => (letters (ρ.snd (β := fun (x : PUnit.{1}) => Frame))).Target)
                                                                                   (Sigma.mk (β := fun (x : PUnit.{1}) => Frame) PUnit.unit (q2 (q11.run (q44.run i)))) (Alphabet.Claim.target (DFunLike.coe (F := FiniteEnum.Seq
                                                                                   (A := Alphabet.Claim (letters (q2 (q11.run (q44.run i))))) (q12 (q44.run i)) ↪ Alphabet.Claim (letters (q2 (q11.run (q44.run i))))) (β := fun
                                                                                   (x : FiniteEnum.Seq (A := Alphabet.Claim (letters (q2 (q11.run (q44.run i))))) (q12 (q44.run i))) => Alphabet.Claim (letters (q2 (q11.run (q44.run i)))))
                                                                                   (emb (q12 (q44.run i))) (q45 i)))).2) := (fun (q43 : Obj.El q38) (q44 : Reidx q11.stage) (q45 : (i : ShelfModel.Sample) → FiniteEnum.Seq (q12 (q44.run i)))
                                             (q46 : Rep q44.stage q43 q45) => let q47 := (ieval (atIdx g) q43 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q44.run i)))
                                             (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q3 q11) q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2
                                             (q11.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q48) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                             (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Claim (letters (q2 (q11.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q49) :);
                                             have q51 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ g _ (fun i => q12 (q44.run i)) q50 (Rep.reidx q13 q44) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                             FiniteEnum.Seq ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q38 _ (fun i => FiniteEnum.Seq (q12 (q44.run i)))
                                             (@Transfer.Prog.models_empty q44.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Claim (letters (q2 (q11.run
                                             (q44.run i))))) q53 (@Transfer.Prog.rep_readType _ _ _ _ _ q49) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@atIdx._proof_1 q8 g) _ q51 :);
                                             have q56 := (@Transfer.Prog.models_push q44.stage ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr q38 q8) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 1)
                                             (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q38) q8) (atIdx g) (fun i => ⟨⟨PUnit.unit, FiniteEnum.Seq (q12
                                             (q44.run i))⟩, Alphabet.Claim (letters (q2 (q11.run (q44.run i))))⟩) (fun i i_1 => DFunLike.coe (emb (q12 (q44.run i))) i_1) q54 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ρ.1.1.2) q38 _ q43 _ q45 q56 q46 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q38 q8 (atIdx g) q43) _ q57 :); have q59 := (@Transfer.Prog.models_push q44.stage
                                             ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Claim ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q47 (fun i => ⟨PUnit.unit, letters
                                             (q2 (q11.run (q44.run i)))⟩) (fun i => DFunLike.coe (emb (q12 (q44.run i))) (q45 i)) q49 q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.target._proof_1 (abc z) q47) _ q59 :);
                                             have q61 := (@Transfer.Prog.models_push q44.stage ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                             (fixed Frame) Transfer.Prog.empty z.f) (Claim.target q47) (fun i => ⟨PUnit.unit, q2 (q11.run (q44.run i))⟩) (fun i => (DFunLike.coe (emb (q12 (q44.run i))) (q45 i)).target) q48 q60 :);
                                             (Transfer.Prog.rep_read _ _ _ _ _ (@targetShape._proof_1 z (Claim.target q47)) _ q61 :) :); have q65 := (opack_rep q38 (Input.shapes z) (fun i => targetShape (Claim.target (ieval
                                             (atIdx g) i))) _ _ (fun i i_1 => (DFunLike.coe (emb (q12 i)) i_1).target.a) q41 (@Transfer.Prog.rep_readType _ _ _ _ _ q35) q64 :); have q66 := (@Transfer.Prog.models_push q11.stage
                                             ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => ρ.2 → Shape ρ.1.2.g) (NSA.Arr q38 (Input.shapes z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type)
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q38) w (fun i => ⟨⟨PUnit.unit, q2 (q11.run i)⟩, FiniteEnum.Seq (q12 i)⟩) (fun i i_1 => (DFunLike.coe (emb
                                             (q12 i)) i_1).target.a) q42 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.pi₀._proof_1 z q38 w) _ q66 :); have q68 := (Transfer.tr_eq _ _ (testRaw g)
                                             (Input.pi₀ z w) _ _ q37 q67 :); have q70 := (fun (q69 : ShelfModel.Sample) => @q0 (q2 (q11.run q69)) (q12 q69) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q68 q70) :) :);
                                             (Transfer.discharge _ _ q14 _ _ q10 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q73 :)
                                           exact Transfer.doneClose _ _ q75); clear g h this w; intro capture g); rw [dif_pos (by infer_instance)]]
  apply z.pi_active
  intro i; unfold w; rw [opack_apply (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × (letters ρ.2).Target) (fun ρ => Shape ρ.1.2.g) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ => ρ.1.2.Target) (fun ρ => ρ.2.target) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Claim ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) J) (Plot.app (legal_ieval_const (atIdx g) J) ‹Plot x›)))))]
  exact (h.2 _ (mem ..)).1.1

end

variable (E : Plan a)

abbrev input : z.sig.Wire := ⟨_,active_src E.fits_foot⟩
abbrev query : z.sig.Wire := ⟨_,active_test E.ok⟩

def load : Batch E.input := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters (delta% ρ.2)))) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (Parcel.src (delta% ρ.2))) (fun ρ => Parcel.load
  (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters (delta% ρ.2)))) (HFinset (keys (abc z))) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))
  (foot E)) (batches (input E)) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q33 := fun (q14 : ShelfModel.Stage) => have q31 := (fun (q15 : ShelfModel.Sample → Frame) (q16 : Rep q14 z.f q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q15
                                   (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _
                                   (fun i => letters (q15 i)) (@Transfer.Prog.models_empty q14) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                   Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _ (fun i => Alphabet.Key (letters (q15 i))) (@Transfer.Prog.models_empty q14) q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                   Finset ρ.2) _ _ q21 :); have q30 := (fun (q23 : Reidx q14) (q24 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q15 (q23.run i))))) (q25 : Rep q23.stage (foot E) q24) =>
                                   have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q15 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q16 q23) :);
                                   have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) _ (foot E) _ q24 q26 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q26 :);
                                   have q29 := (@Transfer.Prog.fits q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Shape ρ.1.2.g) (fun ρ => Parcel.src ρ.2) (Transfer.Prog.push
                                   ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (foot E)) (Input.shapes z) (fun i =>
                                   ⟨⟨PUnit.unit, q15 (q23.run i)⟩, q24 i⟩) q27 q28 :); (Transfer.doneBase q23.stage _ q29 :) :); (Transfer.discharge _ _ (Foot z) _ _ q22 q30 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Frame) q31 :)
                                 have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _
                                   (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                   (GermKit.U.standard (Type 1)) _ (keys (abc z)) _ (fun i => Alphabet.Key (letters (q2 i))) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q8 :);
                                   have q40 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q2 (q10.run i))))) (q12 : Rep q10.stage (foot E) q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                   Frame) (fixed Frame) _ z.f _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2)))
                                   (Foot z) _ (foot E) _ q11 q13 q12 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q34 :); have q36 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame)
                                   (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) ((input E).val) (fun i => ⟨PUnit.unit, q2 (q10.run i)⟩) (fun i => Parcel.src
                                   (q11 i)) q13 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key
                                   (letters ρ.2))) (HFinset (keys (abc z))) _ (foot E) _ q11 q13 q12 :); have q39 := (@Transfer.Prog.fits q10.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Bundle
                                   (Catalog.tokens ρ.1.2.C) (Parcel.src ρ.2)) (fun ρ => Parcel.load ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (HFinset (keys (abc z)))
                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (foot E)) (batches (input E)) (fun i => ⟨⟨PUnit.unit, q2 (q10.run i)⟩, q11 i⟩) q38 q37 :);
                                   (Transfer.doneBase q10.stage _ q39 :) :); (Transfer.discharge _ _ (HFinset (keys (abc z))) _ _ q9 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q42 :)
                                 exact Transfer.doneClose _ _ q44))
def probe : z.sig.Arr E.input E.query :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters (delta% ρ.2)))) × Finset (Alphabet.Claim (letters (delta% (delta% ρ.1).2)))) (fun ρ => Shape.Hom (Parcel.src (delta% (delta% ρ.1).2)) (Parcel.testSrc
    (delta% ρ.2))) (fun ρ => Parcel.testMap (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters (delta% ρ.2)))) (fun ρ => Finset (Alphabet.Claim (letters
    (delta% (delta% ρ.1).2)))) (HFinset (claims (abc z))) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters (delta% ρ.2)))) (HFinset (keys (abc z))) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
    (fixed Frame) Transfer.Prog.empty (delta% z.2)) (foot E)) (delta% E.1)) (Input.Map z (input E) (query E)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q20 := HFinset (claims (abc z))
       have q43 := fun (q24 : ShelfModel.Stage) => have q41 := (fun (q25 : ShelfModel.Sample → Frame) (q26 : Rep q24 z.f q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q25
         (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q25 i))
         (@Transfer.Prog.models_empty q24) q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _
         (fun i => Alphabet.Key (letters (q25 i))) (@Transfer.Prog.models_empty q24) q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q31 :); have q40 := (fun (q33 : Reidx q24)
         (q34 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q25 (q33.run i))))) (q35 : Rep q33.stage (foot E) q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q25 (q33.run i))
         (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q26 q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) _ (foot E) _ q34 q36 q35 :); have q38 := (Transfer.Prog.rep_readType _
         (fun ρ => Shape ρ.2.g) _ _ q36 :); have q39 := (@Transfer.Prog.fits q33.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Shape ρ.1.2.g) (fun ρ => Parcel.src ρ.2) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (foot E)) (Input.shapes z) (fun i => ⟨⟨PUnit.unit, q25
         (q33.run i)⟩, q34 i⟩) q37 q38 :); (Transfer.doneBase q33.stage _ q39 :) :); (Transfer.discharge _ _ (Foot z) _ _ q32 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 2) Frame) q41 :)
       have q65 := fun (q46 : ShelfModel.Stage) => have q63 := (fun (q47 : ShelfModel.Sample → Frame) (q48 : Rep q46 z.f q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q47
         (@Transfer.Prog.models_empty q46) q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q47 i))
         (@Transfer.Prog.models_empty q46) q50 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims
         (abc z)) _ (fun i => Alphabet.Claim (letters (q47 i))) (@Transfer.Prog.models_empty q46) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q53 :); have q62 := (fun (q55 : Reidx q46)
         (q56 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q47 (q55.run i))))) (q57 : Rep q55.stage E.g q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q47 (q55.run i))
         (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q48 q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q20 _ E.g _ q56 q58 q57 :); have q60 := (Transfer.Prog.rep_readType _
         (fun ρ => Shape ρ.2.g) _ _ q58 :); have q61 := (@Transfer.Prog.fits q55.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Claim (letters ρ.2))) (fun ρ => Shape ρ.1.2.g) (fun ρ => Parcel.testSrc ρ.2) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) E.g) (Input.shapes z) (fun i => ⟨⟨PUnit.unit, q47
         (q55.run i)⟩, q56 i⟩) q59 q60 :); (Transfer.doneBase q55.stage _ q61 :) :); (Transfer.discharge _ _ q20 _ _ q54 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 2) Frame) q63 :)
       have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i))
         (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _
         (fun i => Alphabet.Key (letters (q2 i))) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q8 :); have q72 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Finset
         (Alphabet.Key (letters (q2 (q10.run i))))) (q12 : Rep q10.stage (foot E) q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q10.run i)))
         (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q10))) :);
         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims (abc z)) _ (fun i => Alphabet.Claim (letters (q2
         (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q15 :); have q71 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Finset
         (Alphabet.Claim (letters (q2 (q10.run (q17.run i)))))) (q19 : Rep q17.stage E.g q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q10.run (q17.run i)))
         (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q10) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (HFinset (keys (abc z))) _ (foot E) _ (fun i => q11
         (q17.run i)) q21 (@Rep.reidx _ _ _ _ q11 q12 q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.2))) q20 _ E.g _ q18 q22 q19 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
         (Transfer.doneClose _ _ q43) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q21 (@Rep.reidx _ _ _ _ q11 q12 q17)) :); have q45 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
         (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) ((input E).val) (fun i => ⟨PUnit.unit, q2 (q10.run (q17.run i))⟩) (fun i => Parcel.src (q11 (q17.run i))) q21 q44 :);
         have q66 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q20 _ E.g _ q18 q21 q19 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ q66 :);
         have q68 := (@Transfer.Prog.models_push q17.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (input E).val) ((query E).val) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q17.run i))⟩, Parcel.src (q11 (q17.run i))⟩) (fun i => Parcel.testSrc
         (q18 i)) q45 q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q68 :); have q70 := (@Transfer.Prog.fits q17.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key
         (letters ρ.2))) × Finset (Alphabet.Claim (letters ρ.1.2))) (fun ρ => Shape.Hom (Parcel.src ρ.1.2) (Parcel.testSrc ρ.2)) (fun ρ => Parcel.testMap ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key
         (letters ρ.2))) (fun ρ => Finset (Alphabet.Claim (letters ρ.1.2))) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (HFinset (keys (abc z))) (Transfer.Prog.push PUnit.{1} (fun ρ =>
         Frame) (fixed Frame) Transfer.Prog.empty z.f) (foot E)) E.g) (Input.Map z (input E) (query E)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q17.run i))⟩, q11 (q17.run i)⟩, q18 i⟩) q23 q69 :); (Transfer.doneBase q17.stage _ q70 :) :);
         (Transfer.discharge _ _ q20 _ _ q16 q71 :) :); (Transfer.discharge _ _ (HFinset (keys (abc z))) _ _ q9 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q74 :)
       exact Transfer.doneClose _ _ q76))
set_option maxHeartbeats 4000000 in
def read : z.sig.Arr E.input a :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Finset (Alphabet.Key (letters (delta% (delta% ρ.1).2)))) × Alphabet.Expr (letters (delta% (delta% (delta% ρ.1).1).2)) (port
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (fun ρ => Shape.Hom (Parcel.src (delta% (delta% ρ.1).2)) (port (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)).a) (fun ρ => DFunLike.coe
    (Parcel.dataMap (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Finset (Alphabet.Key (letters (delta% (delta% ρ.1).2)))) (fun ρ => Alphabet.Expr (letters
    (delta% (delta% (delta% ρ.1).1).2)) (port (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (exprs (socket a)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Finset (Alphabet.Key (letters
    (delta% (delta% ρ.1).2)))) (HFinset (keys (abc z))) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
    (delta% z.2)) (delta% a.1)) (foot E)) (delta% E.2)) (Input.Map z (input E) a) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q49 := fun (q30 : ShelfModel.Stage) => have q47 := (fun (q31 : ShelfModel.Sample → Frame) (q32 : Rep q30 z.f q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q31
         (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q31 i))
         (@Transfer.Prog.models_empty q30) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _
         (fun i => Alphabet.Key (letters (q31 i))) (@Transfer.Prog.models_empty q30) q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q37 :); have q46 := (fun (q39 : Reidx q30)
         (q40 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q31 (q39.run i))))) (q41 : Rep q39.stage (foot E) q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q31 (q39.run i))
         (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q32 q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) _ (foot E) _ q40 q42 q41 :); have q44 := (Transfer.Prog.rep_readType _
         (fun ρ => Shape ρ.2.g) _ _ q42 :); have q45 := (@Transfer.Prog.fits q39.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Shape ρ.1.2.g) (fun ρ => Parcel.src ρ.2) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (foot E)) (Input.shapes z) (fun i => ⟨⟨PUnit.unit, q31
         (q39.run i)⟩, q40 i⟩) q43 q44 :); (Transfer.doneBase q39.stage _ q45 :) :); (Transfer.discharge _ _ (Foot z) _ _ q38 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 2) Frame) q47 :)
       have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i))
         (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _
         (fun i => Alphabet.Key (letters (q2 i))) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q8 :); have q59 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Finset
         (Alphabet.Key (letters (q2 (q10.run i))))) (q12 : Rep q10.stage (foot E) q11) => have q57 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → Shape (q2 (q10.run (q13.run i))).g) (q15 : Rep q13.stage a.val q14) =>
         have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q10.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q10) q13) :);
         have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q10.run (q13.run i))))
         (@Transfer.Prog.models_empty q13.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q14 q16 q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
         (@socket._proof_1 z a) _ q19 :); have q21 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
         (fixed Alphabet) Transfer.Prog.empty (abc z)) (socket a) (fun i => ⟨PUnit.unit, letters (q2 (q10.run (q13.run i)))⟩) (fun i => port (q2 (q10.run (q13.run i))) (q14 i)) q18 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Alphabet.Expr ρ.1.2 ρ.2) _ _ q21 :); have q55 := (fun (q23 : Reidx q13.stage) (q24 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q2 (q10.run (q13.run (q23.run i))))) (port (q2 (q10.run (q13.run (q23.run i)))) (q14
         (q23.run i)))) (q25 : Rep q23.stage E.x q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q10.run (q13.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
         (Rep.reidx (Rep.reidx q3 q10) q13) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q14 (q23.run i)) q26 (@Rep.reidx _ _ _ a.val q14 q15 q23) :);
         have q28 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (HFinset (keys (abc z))) _ (foot E) _ (fun i => q11 (q13.run (q23.run i))) q27 (Rep.reidx (@Rep.reidx _ _ _ _ q11 q12 q13) q23) :);
         have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr (letters ρ.1.1.2) (port ρ.1.1.2 ρ.1.2)) (exprs (socket a)) _ E.x _ q24 q28 q25 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _
         (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q26 (Rep.reidx (@Rep.reidx _ _ _ _ q11 q12 q13) q23)) :); have q51 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) ((input E).val) (fun i => ⟨PUnit.unit, q2 (q10.run (q13.run (q23.run i)))⟩) (fun i => Parcel.src (q11 (q13.run (q23.run i)))) q26 q50 :);
         have q52 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ a.val _ (fun i => q14 (q23.run i)) q51 (@Rep.reidx _ _ _ a.val q14 q15 q23) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Shape.Hom ρ.1.2 ρ.2) _ _ q52 :); have q54 := (@Transfer.Prog.fits q23.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Finset (Alphabet.Key (letters ρ.1.2))) × Alphabet.Expr (letters ρ.1.1.2) (port ρ.1.1.2 ρ.1.2))
         (fun ρ => Shape.Hom (Parcel.src ρ.1.2) (port ρ.1.1.1.2 ρ.1.1.2).a) (fun ρ => DFunLike.coe (Parcel.dataMap ρ.1.2) ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Finset (Alphabet.Key (letters ρ.1.2)))
         (fun ρ => Alphabet.Expr (letters ρ.1.1.2) (port ρ.1.1.2 ρ.1.2)) (exprs (socket a)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (HFinset (keys (abc z)))
         (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (foot E)) E.x) (Input.Map z (input E) a) (fun i =>
         ⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q23.run i)))⟩, q14 (q23.run i)⟩, q11 (q13.run (q23.run i))⟩, q24 i⟩) q29 q53 :); (Transfer.doneBase q23.stage _ q54 :) :); (Transfer.discharge _ _ (exprs (socket a)) _ _ q22 q55 :) :);
         (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q10))) q57 :) :);
         (Transfer.discharge _ _ (HFinset (keys (abc z))) _ _ q9 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q61 :)
       exact Transfer.doneClose _ _ q63))

theorem legal_input : Legal (@input z) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_subtype_mk (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ =>
  Shape ρ.1.2.g) (fun ρ => Parcel.src ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty z.2) J_1) (Plot.app (Plot.app (legal_foot J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)))
theorem legal_query : Legal (@query z) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_subtype_mk (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Claim (letters ρ.2))) (fun ρ =>
  Shape ρ.1.2.g) (fun ρ => Parcel.testSrc ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty z.2) J_1) (Plot.app (Plot.app (Card.legal_g J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => (letters ρ.1.2).Target) (fun ρ => port ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) (plot_val (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
  (plot_id J_1))))))) ‹Plot x_1›)))
theorem legal_load : Legal (@load z) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Bundle
                                             (Catalog.tokens ρ.1.2.C) (Parcel.src ρ.2)) (fun ρ => Parcel.load ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) (Plot.app (Plot.app (legal_foot J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))
theorem legal_probe : Legal (@probe z) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) × Finset (Alphabet.Claim
                                               (letters ρ.1.2))) (fun ρ => Shape.Hom (Parcel.src ρ.1.2) (Parcel.testSrc ρ.2)) (fun ρ => Parcel.testMap ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key
  (letters ρ.2))) (fun ρ => Finset (Alphabet.Claim (letters ρ.1.2))) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty z.2) J_1) (Plot.app (Plot.app (legal_foot J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Card.legal_g J_1)
  (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => (letters ρ.1.2).Target) (fun ρ => port ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) (plot_val (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) ‹Plot x_1›))
theorem legal_read : Legal (@read z) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Finset (Alphabet.Key
                                             (letters ρ.1.2))) × Alphabet.Expr (letters ρ.1.1.2) (port ρ.1.1.2 ρ.1.2)) (fun ρ => Shape.Hom (Parcel.src ρ.1.2) (port ρ.1.1.1.2 ρ.1.1.2).a) (fun ρ => (Parcel.dataMap ρ.1.2) ρ.2)
                                             (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => Alphabet.Expr (letters ρ.1.1.2) (port ρ.1.1.2 ρ.1.2))
  (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) (plot_val (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (legal_foot J_1)
  (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Card.legal_x J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
  (letters ρ.1.2).Target) (fun ρ => port ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) (plot_val
  (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) ‹Plot x_1›))

theorem ready_load : E.load.Ready :=
  (free_rack Oracle.master (cold z) E.foot E.fits_foot).ok.1.sound.project (by
    (suffices q0 : ∀ (capture : Frame), ∀ (x5 : Finset (Alphabet.Key (letters capture))), ∀ (x6 : Finite (FiniteEnum.Seq x5)), @Exists ((@Ctx.Ω (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.c
       (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.pi (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (FiniteEnum.Seq x5) (@Fintype.ofFinite
       (FiniteEnum.Seq x5) (Bed.pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, FiniteEnum.Seq x5⟩, x6⟩, tray none x5⟩)) (tray none x5)))) → (Bundle.ctx (Parcel.load x5)).Ω) (fun (f : (@Ctx.Ω (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym
       (Catalog.tokens capture.C)) (@Slab.c (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.pi (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (FiniteEnum.Seq x5)
       (@Fintype.ofFinite (FiniteEnum.Seq x5) (Bed.pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, FiniteEnum.Seq x5⟩, x6⟩, tray none x5⟩)) (tray none x5)))) → (Bundle.ctx (Parcel.load x5)).Ω) => @Ctx.Project (Catalog.Slot (Catalog.tokens capture.C))
       (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.c (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.pi (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))
       (FiniteEnum.Seq x5) (@Fintype.ofFinite (FiniteEnum.Seq x5) (Bed.pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, FiniteEnum.Seq x5⟩, x6⟩, tray none x5⟩)) (tray none x5))) (Bundle.ctx (Parcel.load x5)) f) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := keys (abc z)
        let q14 := HFinset q8
        let q20 := FiniteEnum.idx (foot E)
        let q26 := room (cold z) (foot E)
        have q27 := @Bed.pi._proof_2 z _ (@room._proof_1 z (foot E)) (shelf (cold z) (foot E))
        have q37 := @room._proof_1 z (foot E)
        let q54 := batches (input E)
        have q65 := fun (q42 : ShelfModel.Stage) => have q63 := (fun (q43 : ShelfModel.Sample → Frame) (q44 : Rep q42 z.f q43) => have q61 := (fun (q45 : Reidx q42) (q46 : (i : ShelfModel.Sample) → Shape (q43 (q45.run i)).g)
          (q47 : Rep q45.stage (input E).val q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q43 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q44 q45) :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ ((input E).val) _ q46 q48 q47 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q49 :);
          have q60 := (fun (q51 : Reidx q45.stage) (q52 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q43 (q45.run (q51.run i))).C) (q46 (q51.run i))) (q53 : Rep q51.stage (load E) q52) => have q55 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q43 (q45.run (q51.run i))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx q44 q45) q51) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
          (Input.shapes z) _ ((input E).val) _ (fun i => q46 (q51.run i)) q55 (@Rep.reidx _ _ _ _ q46 q47 q51) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q54 _ (load E) _ q52 q56 q53 :);
          have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q55 :); have q59 := (@Transfer.Prog.fits q51.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Bundle.ctx ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q54
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (input E).val) (load E)) (contexts z) (fun i =>
          ⟨⟨⟨PUnit.unit, q43 (q45.run (q51.run i))⟩, q46 (q51.run i)⟩, q52 i⟩) q57 q58 :); (Transfer.doneBase q51.stage _ q59 :) :); (Transfer.discharge _ _ q54 _ _ q50 q60 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
          (@Transfer.Prog.rep_readType q42 _ _ _ _ (@Transfer.Prog.models_push q42 (PUnit.{1}) _ _ _ z.f _ q43 (@Transfer.Prog.models_empty q42) q44)) q61 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 2) Frame) q63 :)
        have q85 := fun (q66 : ShelfModel.Stage) => have q83 := (fun (q67 : ShelfModel.Sample → Frame) (q68 : Rep q66 z.f q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q67
          (@Transfer.Prog.models_empty q66) q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters
          (q67 i)) (@Transfer.Prog.models_empty q66) q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _
          (fun i => Alphabet.Key (letters (q67 i))) (@Transfer.Prog.models_empty q66) q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q73 :); have q82 := (fun (q75 : Reidx q66)
          (q76 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q67 (q75.run i))))) (q77 : Rep q75.stage (foot E) q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q67 (q75.run i))
          (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q68 q75) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) _ (foot E) _ q76 q78 q77 :);
          have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q78 :); have q81 := (@Transfer.Prog.fits q75.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Shape ρ.1.2.g) (fun ρ =>
          Parcel.src ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (foot E)) (Input.shapes z)
          (fun i => ⟨⟨PUnit.unit, q67 (q75.run i)⟩, q76 i⟩) q79 q80 :); (Transfer.doneBase q75.stage _ q81 :) :); (Transfer.discharge _ _ (Foot z) _ _ q74 q82 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 (Type 2) Frame) q83 :)
        have q110 := fun (q88 : ShelfModel.Stage) => have q108 := (fun (q89 : ShelfModel.Sample → Frame) (q90 : Rep q88 z.f q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q89
          (@Transfer.Prog.models_empty q88) q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters
          (q89 i)) (@Transfer.Prog.models_empty q88) q92 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _
          (fun i => Alphabet.Key (letters (q89 i))) (@Transfer.Prog.models_empty q88) q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q95 :); have q107 := (fun (q97 : Reidx q88)
          (q98 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q89 (q97.run i))))) (q99 : Rep q97.stage (foot E) q98) => have q100 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q89 (q97.run i))
          (@Transfer.Prog.models_empty q97.stage) (Rep.reidx q90 q97) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) _ (foot E) _ q98 q100 q99 :);
          have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q85) _ q101 :); have q103 := (@Transfer.Prog.models_push q97.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) ((input E).val) (fun i => ⟨PUnit.unit, q89 (q97.run i)⟩) (fun i => Parcel.src (q98 i)) q100 q102 :); have q104 := (Transfer.Prog.rep_readType _
          (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) q14 _ (foot E) _ q98 q100 q99 :); have q106 := (@Transfer.Prog.fits q97.stage
          ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) (Parcel.src ρ.2)) (fun ρ => Parcel.load ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset
          (Alphabet.Key (letters ρ.2))) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (foot E)) q54 (fun i => ⟨⟨PUnit.unit, q89 (q97.run i)⟩, q98 i⟩) q105 q104 :);
          (Transfer.doneBase q97.stage _ q106 :) :); (Transfer.discharge _ _ q14 _ _ q96 q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q88 (Type 2) Frame) q108 :)
        have q124 := fun (q1 : ShelfModel.Stage) => have q122 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i))
          (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i =>
          Alphabet.Key (letters (q2 i))) (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q9 :); have q121 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Finset
          (Alphabet.Key (letters (q2 (q11.run i))))) (q13 : Rep q11.stage (foot E) q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q11.run i)))
          (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q11.stage)
          (@Rep.reidx q1 _ _ z.f q2 q3 q11))) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i =>
          Alphabet.Key (letters (q2 (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ (foot E) _ q12 q17 q13 :); have q19 := (Transfer.Prog.rep_readType _
          (fun ρ => FiniteEnum.Seq ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => FiniteEnum.Seq (q12 i)) (@Transfer.Prog.models_empty q11.stage) q19 :);
          have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q21 :); have q119 := (fun (q23 : Reidx q11.stage) (q24 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (q12 (q23.run i)))) =>
          have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q11) q23) :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Key (letters (q2 (q11.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q25))) :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ (foot E) _ (fun i => q12 (q23.run i)) q28 (@Rep.reidx _ q14 _ _ q12 q13 q23) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
          FiniteEnum.Seq ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => FiniteEnum.Seq (q12 (q23.run i))) q25 q30 :);
          have q32 := (@Transfer.Prog.models_assumeProof q23.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q20) (@room._proof_1 z (foot E)) (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q23.run i))⟩, FiniteEnum.Seq (q12 (q23.run i))⟩) q24 q31 :);
          have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q25 :); have q34 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z) (fun i => ⟨PUnit.unit, q2 (q11.run (q23.run i))⟩) (fun i => none) q25 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q14 _
          (foot E) _ (fun i => q12 (q23.run i)) q34 (@Rep.reidx _ q14 _ _ q12 q13 q23) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@shelf._proof_1 z (cold z) (foot E)) _ q35 :); have q38 := (@Transfer.Prog.models_push q23.stage
          ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (NSA.Arr q20 (beds z)) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ =>
          Finite ρ.2) (HFinite q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q20) q37) (shelf (cold z)
          (foot E)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q23.run i))⟩, FiniteEnum.Seq (q12 (q23.run i))⟩, q24 i⟩) (fun i => tray none (q12 (q23.run i))) q32 q36 :); have q39 := (@Transfer.Prog.models_push q23.stage
          ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q26 (fun i => ⟨PUnit.unit, q2 (q11.run (q23.run i))⟩)
          (fun (i : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q11.run (q23.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q11.run (q23.run i))).C)) (FiniteEnum.Seq (q12 (q23.run i))) (Fintype.ofFinite (FiniteEnum.Seq
          (q12 (q23.run i)))) (tray none (q12 (q23.run i)))) q25 (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q38) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z q26) _ q39 :);
          have q41 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
          (Bed.stage q26) (fun i => ⟨PUnit.unit, q2 (q11.run (q23.run i))⟩) (fun (i : ShelfModel.Sample) => @Slab.c (Catalog.Slot (Catalog.tokens (q2 (q11.run (q23.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q11.run (q23.run i))).C))
          (@Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q11.run (q23.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q11.run (q23.run i))).C)) (FiniteEnum.Seq (q12 (q23.run i))) (Fintype.ofFinite (FiniteEnum.Seq (q12 (q23.run i)))) (tray none
          (q12 (q23.run i))))) q25 q40 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q85) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q25 (@Rep.reidx _ q14 _ _ q12 q13 q23)) :);
          have q87 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) ((input E).val) (fun i =>
          ⟨PUnit.unit, q2 (q11.run (q23.run i))⟩) (fun i => Parcel.src (q12 (q23.run i))) q25 q86 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q110) _ (@Transfer.Prog.models_push _ _ _ q14 _ _ _ _ q25
          (@Rep.reidx _ q14 _ _ q12 q13 q23)) :); have q112 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q54 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (input E).val) (load E) (fun i => ⟨⟨PUnit.unit, q2 (q11.run
          (q23.run i))⟩, Parcel.src (q12 (q23.run i))⟩) (fun i => Parcel.load (q12 (q23.run i))) q87 q111 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ q112 :);
          have q114 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage q26)) (Batch.stage (load E)) (fun
          (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (⟨PUnit.unit, q2 (q11.run (q23.run i))⟩) (@Slab.c (Catalog.Slot (Catalog.tokens (q2 (q11.run (q23.run i))).C))
          (Catalog.Sym (Catalog.tokens (q2 (q11.run (q23.run i))).C)) (@Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q11.run (q23.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q11.run (q23.run i))).C)) (FiniteEnum.Seq (q12 (q23.run i)))
          (Fintype.ofFinite (FiniteEnum.Seq (q12 (q23.run i)))) (tray none (q12 (q23.run i)))))) (fun i => Bundle.ctx (Parcel.load (q12 (q23.run i)))) q41 q113 :); have q115 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ∃ f, Ctx.Project ρ.1.2 ρ.2 f) _ _ q114 :); have q117 := (fun (q116 : ShelfModel.Sample) => q0 _ _ (q24 q116) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q115 q117) :) :); (Transfer.dischargeProof _ _ _ (_root_.id
          (@room._proof_1 z (foot E))) _ (Transfer.tr_fact (IsHFinite q20) _ q22) q119 :) :); (Transfer.discharge _ _ q14 _ _ q10 q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q122 :)
        exact Transfer.doneClose _ _ q124); intro capture capture capture); exact ⟨_,.of_reindex (Parcel.view _)⟩)

set_option maxHeartbeats 4000000 in
/-- Cold depiction of arbitrary plan: batch on product wire,
test wiring `probe`, output wiring `read`. -/
theorem depicts (ω : Oracle.Eye) :
    Depicts ω (((E.load.scene (cold z)).ker E.probe).map E.read) E := by
  refine ⟨_,_,free_rack ω _ _ E.fits_foot,?_⟩
  unfold shoot
  (suffices q0 : ∀ (capture : Frame), ∀ (x6 : Shape capture.g), ∀ (x7 : Finset (Alphabet.Key (letters capture))), ∀ (x8 : Finite (FiniteEnum.Seq x7)), ∀ (x9 : Finset (Alphabet.Claim (letters capture))), ∀ (x10 : Alphabet.Expr
     (letters capture) (port capture x6)), @Mold.Same capture none x6 (@Assign.mold capture x6 (@Slab.pi (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (FiniteEnum.Seq x7) (@Fintype.ofFinite
     (FiniteEnum.Seq x7) (Bed.pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, FiniteEnum.Seq x7⟩, x8⟩, tray none x7⟩)) (tray none x7)) (racked none x7) none x9 x10) (Mold.map (Mold.ker (Kiln.glass (Parcel.load x7) none 0) (Parcel.testMap x7 x9))
     (DFunLike.coe (Parcel.dataMap x7) x10)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q8 := Input.shapes z
      let q11 := fixed Alphabet
      let q14 := GermKit.U.standard (Type 1)
      let q15 := keys (abc z)
      let q21 := HFinset q15
      let q27 := FiniteEnum.idx (foot E)
      let q36 := claims (abc z)
      let q42 := HFinset q36
      let q54 := exprs (socket a)
      let q56 := cold z
      let q60 := room q56 (foot E)
      let q61 := rack q56 (foot E)
      have q62 := @Bed.pi._proof_2 z _ (@room._proof_1 z (foot E)) (shelf q56 (foot E))
      have q72 := @room._proof_1 z (foot E)
      let q82 := rawShoot q61 q56 E.g E.x
      let q84 : (Input.Reg z) := input E
      let q85 := Batch.scene (load E) q56
      let q86 := Scene.ker q85 (probe E)
      have q106 := fun (q87 : ShelfModel.Stage) => have q104 := (fun (q88 : ShelfModel.Sample → Frame) (q89 : Rep q87 z.f q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q88
        (@Transfer.Prog.models_empty q87) q89 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q11 _ (abc z) _ (fun i => letters (q88 i))
        (@Transfer.Prog.models_empty q87) q91 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q14 _ q15 _ (fun i => Alphabet.Key (letters
        (q88 i))) (@Transfer.Prog.models_empty q87) q93 :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q94 :); have q103 := (fun (q96 : Reidx q87) (q97 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q88
        (q96.run i))))) (q98 : Rep q96.stage (foot E) q97) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q88 (q96.run i)) (@Transfer.Prog.models_empty q96.stage) (Rep.reidx q89 q96) :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) _ (foot E) _ q97 q99 q98 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q99 :);
        have q102 := (@Transfer.Prog.fits q96.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Shape ρ.1.2.g) (fun ρ => Parcel.src ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset
        (Alphabet.Key (letters ρ.2))) (Foot z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (foot E)) q8 (fun i => ⟨⟨PUnit.unit, q88 (q96.run i)⟩, q97 i⟩) q100 q101 :);
        (Transfer.doneBase q96.stage _ q102 :) :); (Transfer.discharge _ _ (Foot z) _ _ q95 q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 2) Frame) q104 :)
      have q111 := @Scene.ker._proof_1 z q84 (query E) q56 q85 (probe E)
      have q131 := fun (q112 : ShelfModel.Stage) => have q129 := (fun (q113 : ShelfModel.Sample → Frame) (q114 : Rep q112 z.f q113) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q113
        (@Transfer.Prog.models_empty q112) q114 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q11 _ (abc z) _ (fun i => letters (q113 i))
        (@Transfer.Prog.models_empty q112) q116 :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q14 _ q36 _ (fun i => Alphabet.Claim
        (letters (q113 i))) (@Transfer.Prog.models_empty q112) q118 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q119 :); have q128 := (fun (q121 : Reidx q112) (q122 : (i : ShelfModel.Sample) → Finset
        (Alphabet.Claim (letters (q113 (q121.run i))))) (q123 : Rep q121.stage E.g q122) => have q124 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q113 (q121.run i)) (@Transfer.Prog.models_empty q121.stage)
        (Rep.reidx q114 q121) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q42 _ E.g _ q122 q124 q123 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q124 :);
        have q127 := (@Transfer.Prog.fits q121.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Claim (letters ρ.2))) (fun ρ => Shape ρ.1.2.g) (fun ρ => Parcel.testSrc ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Finset (Alphabet.Claim (letters ρ.2))) q42 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) E.g) q8 (fun i => ⟨⟨PUnit.unit, q113 (q121.run i)⟩, q122 i⟩) q125 q126 :);
        (Transfer.doneBase q121.stage _ q127 :) :); (Transfer.discharge _ _ q42 _ _ q120 q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q112 (Type 2) Frame) q129 :)
      have q156 := fun (q134 : ShelfModel.Stage) => have q154 := (fun (q135 : ShelfModel.Sample → Frame) (q136 : Rep q134 z.f q135) => have q137 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q135
        (@Transfer.Prog.models_empty q134) q136 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q11 _ (abc z) _ (fun i => letters (q135 i))
        (@Transfer.Prog.models_empty q134) q138 :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q14 _ q15 _ (fun i => Alphabet.Key (letters
        (q135 i))) (@Transfer.Prog.models_empty q134) q140 :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q141 :); have q153 := (fun (q143 : Reidx q134) (q144 : (i : ShelfModel.Sample) → Finset (Alphabet.Key
        (letters (q135 (q143.run i))))) (q145 : Rep q143.stage (foot E) q144) => have q146 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q135 (q143.run i)) (@Transfer.Prog.models_empty q143.stage)
        (Rep.reidx q136 q143) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) _ (foot E) _ q144 q146 q145 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q106) _ q147 :); have q149 := (@Transfer.Prog.models_push q143.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q84.val
        (fun i => ⟨PUnit.unit, q135 (q143.run i)⟩) (fun i => Parcel.src (q144 i)) q146 q148 :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q149 :); have q151 := (Transfer.Prog.models_push _
        (fun ρ => Finset (Alphabet.Key (letters ρ.2))) q21 _ (foot E) _ q144 q146 q145 :); have q152 := (@Transfer.Prog.fits q143.stage ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key (letters ρ.2))) (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) (Parcel.src ρ.2)) (fun ρ => Parcel.load ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) q21 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) (foot E)) (batches q84) (fun i => ⟨⟨PUnit.unit, q135 (q143.run i)⟩, q144 i⟩) q151 q150 :); (Transfer.doneBase q143.stage _ q152 :) :); (Transfer.discharge _ _ q21 _ _ q142 q153 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q134 (Type 2) Frame) q154 :)
      have q197 := fun (q164 : ShelfModel.Stage) => have q195 := (fun (q165 : ShelfModel.Sample → Frame) (q166 : Rep q164 z.f q165) => have q167 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q165
        (@Transfer.Prog.models_empty q164) q166 :); have q168 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q167 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q11 _ (abc z) _ (fun i => letters (q165 i))
        (@Transfer.Prog.models_empty q164) q168 :); have q170 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q14 _ q15 _ (fun i => Alphabet.Key (letters
        (q165 i))) (@Transfer.Prog.models_empty q164) q170 :); have q172 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q171 :); have q194 := (fun (q173 : Reidx q164) (q174 : (i : ShelfModel.Sample) → Finset (Alphabet.Key
        (letters (q165 (q173.run i))))) (q175 : Rep q173.stage (foot E) q174) => have q176 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q11 _ (abc z) _ (fun i => letters (q165 (q173.run i))) (@Transfer.Prog.models_empty q173.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q11 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q173.stage) (@Rep.reidx q164 q4 _ z.f q165 q166 q173))) :);
        have q177 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q176 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q14 _ q36 _ (fun i => Alphabet.Claim (letters (q165 (q173.run i))))
        (@Transfer.Prog.models_empty q173.stage) q177 :); have q179 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q178 :); have q193 := (fun (q180 : Reidx q173.stage) (q181 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim
        (letters (q165 (q173.run (q180.run i)))))) (q182 : Rep q180.stage E.g q181) => have q183 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q165 (q173.run (q180.run i))) (@Transfer.Prog.models_empty q180.stage)
        (Rep.reidx (Rep.reidx q166 q173) q180) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) q21 _ (foot E) _ (fun i => q174 (q180.run i)) q183 (@Rep.reidx _ q21 _ _ q174 q175 q180) :);
        have q185 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.2))) q42 _ E.g _ q181 q184 q182 :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q183 (@Rep.reidx _ q21 _ _ q174 q175 q180)) :); have q187 := (@Transfer.Prog.models_push q180.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q84.val (fun i => ⟨PUnit.unit, q165 (q173.run (q180.run i))⟩) (fun i => Parcel.src (q174 (q180.run i))) q183 q186 :);
        have q188 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q42 _ E.g _ q181 q183 q182 :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q131) _ q188 :);
        have q190 := (@Transfer.Prog.models_push q180.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q84.val) ((query E).val) (fun i => ⟨⟨PUnit.unit, q165 (q173.run (q180.run i))⟩, Parcel.src (q174 (q180.run i))⟩) (fun i => Parcel.testSrc
        (q181 i)) q187 q189 :); have q191 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q190 :); have q192 := (@Transfer.Prog.fits q180.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key
        (letters ρ.2))) × Finset (Alphabet.Claim (letters ρ.1.2))) (fun ρ => Shape.Hom (Parcel.src ρ.1.2) (Parcel.testSrc ρ.2)) (fun ρ => Parcel.testMap ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Finset (Alphabet.Key
        (letters ρ.2))) (fun ρ => Finset (Alphabet.Claim (letters ρ.1.2))) q42 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (Alphabet.Key (letters ρ.2))) q21 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) (foot E)) E.g) (Input.Map z q84 (query E)) (fun i => ⟨⟨⟨PUnit.unit, q165 (q173.run (q180.run i))⟩, q174 (q180.run i)⟩, q181 i⟩) q185 q191 :); (Transfer.doneBase q180.stage _ q192 :) :);
        (Transfer.discharge _ _ q42 _ _ q179 q193 :) :); (Transfer.discharge _ _ q21 _ _ q172 q194 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q164 (Type 2) Frame) q195 :)
      have q243 := fun (q201 : ShelfModel.Stage) => have q241 := (fun (q202 : ShelfModel.Sample → Frame) (q203 : Rep q201 z.f q202) => have q204 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q202
        (@Transfer.Prog.models_empty q201) q203 :); have q205 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q204 :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q11 _ (abc z) _ (fun i => letters (q202 i))
        (@Transfer.Prog.models_empty q201) q205 :); have q207 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q206 :); have q208 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q14 _ q15 _ (fun i => Alphabet.Key (letters
        (q202 i))) (@Transfer.Prog.models_empty q201) q207 :); have q209 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q208 :); have q240 := (fun (q210 : Reidx q201) (q211 : (i : ShelfModel.Sample) → Finset (Alphabet.Key
        (letters (q202 (q210.run i))))) (q212 : Rep q210.stage (foot E) q211) => have q238 := (fun (q213 : Reidx q210.stage) (q214 : (i : ShelfModel.Sample) → Shape (q202 (q210.run (q213.run i))).g) (q215 : Rep q213.stage a.val q214) =>
        have q216 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q202 (q210.run (q213.run i))) (@Transfer.Prog.models_empty q213.stage) (Rep.reidx (Rep.reidx q203 q210) q213) :);
        have q217 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q216 :); have q218 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q11 _ (abc z) _ (fun i => letters (q202 (q210.run (q213.run i))))
        (@Transfer.Prog.models_empty q213.stage) q217 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q214 q216 q215 :); have q220 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q219 :);
        have q221 := (@Transfer.Prog.models_push q213.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q11 Transfer.Prog.empty (abc z)) (socket a) (fun i =>
        ⟨PUnit.unit, letters (q202 (q210.run (q213.run i)))⟩) (fun i => port (q202 (q210.run (q213.run i))) (q214 i)) q218 q220 :); have q222 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q221 :); have q237 := (fun
        (q223 : Reidx q213.stage) (q224 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q202 (q210.run (q213.run (q223.run i))))) (port (q202 (q210.run (q213.run (q223.run i)))) (q214 (q223.run i)))) (q225 : Rep q223.stage E.x q224) =>
        have q226 := (Rep.reidx (Rep.reidx (Rep.reidx q203 q210) q213) q223 :); have q227 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q202 (q210.run (q213.run (q223.run i))))
        (@Transfer.Prog.models_empty q223.stage) q226 :); have q228 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q214 (q223.run i)) q227 (@Rep.reidx _ q8 _ a.val q214 q215 q223) :); have q229 := (Rep.reidx
        (@Rep.reidx _ q21 _ _ q211 q212 q213) q223 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q21 _ (foot E) _ (fun i => q211 (q213.run (q223.run i))) q228 q229 :);
        have q231 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr (letters ρ.1.1.2) (port ρ.1.1.2 ρ.1.2)) q54 _ E.x _ q224 q230 q225 :); have q232 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q227 q229) :); have q233 := (@Transfer.Prog.models_push q223.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) q84.val (fun i => ⟨PUnit.unit, q202 (q210.run (q213.run (q223.run i)))⟩) (fun i => Parcel.src (q211 (q213.run (q223.run i)))) q227 q232 :); have q234 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q8 _ a.val _ (fun i => q214 (q223.run i)) q233 (Rep.reidx q215 q223) :); have q235 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q234 :); have q236 := (@Transfer.Prog.fits q223.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Finset (Alphabet.Key (letters ρ.1.2))) × Alphabet.Expr (letters ρ.1.1.2) (port ρ.1.1.2 ρ.1.2)) (fun ρ => Shape.Hom (Parcel.src ρ.1.2) (port ρ.1.1.1.2 ρ.1.1.2).a) (fun ρ =>
        DFunLike.coe (Parcel.dataMap ρ.1.2) ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Finset (Alphabet.Key (letters ρ.1.2))) (fun ρ => Alphabet.Expr (letters ρ.1.1.2) (port ρ.1.1.2 ρ.1.2)) q54
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) a.val) (foot E)) E.x) (Input.Map z q84 a) (fun i => ⟨⟨⟨⟨PUnit.unit, q202 (q210.run (q213.run (q223.run i)))⟩, q214 (q223.run i)⟩, q211 (q213.run (q223.run i))⟩, q224 i⟩) q231 q235 :);
        (Transfer.doneBase q223.stage _ q236 :) :); (Transfer.discharge _ _ q54 _ _ q222 q237 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q201 q4 _ z.f q202 q203 q210))) q238 :) :); (Transfer.discharge _ _ q21 _ _ q209 q240 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q201 (Type 2) Frame) q241 :)
      let q249 := Scene.map q86 (read E)
      have q265 := fun (q1 : ShelfModel.Stage) => have q263 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q261 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
        (q7 : Rep q5.stage a.val q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
        (abc._proof_1 z) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q11 _ (abc z) _ (fun i => letters (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q10 :); have q13 := (Transfer.Prog.rep_readType _
        (fun ρ => Alphabet.Key ρ.2) _ _ q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q14 _ q15 _ (fun i => Alphabet.Key (letters (q2 (q5.run i)))) (@Transfer.Prog.models_empty q5.stage) q13 :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q16 :); have q260 := (fun (q18 : Reidx q5.stage) (q19 : (i : ShelfModel.Sample) → Finset (Alphabet.Key (letters (q2 (q5.run (q18.run i)))))) (q20 : Rep q18.stage
        (foot E) q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q11 _ (abc z) _ (fun i => letters (q2 (q5.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q11
        (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q3 q5) q18))) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Key ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q14 _ q15 _ (fun i => Alphabet.Key (letters (q2 (q5.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q23 :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q21 _ (foot E) _ q19 q24 q20 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q27 _ (fun i => FiniteEnum.Seq (q19 i)) (@Transfer.Prog.models_empty q18.stage) q26 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q28 :); have q258 := (fun
        (q30 : Reidx q18.stage) (q31 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (q19 (q30.run i)))) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q18.run (q30.run i))))
        (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q30) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q11 _ (abc z) _ (fun i => letters (q2 (q5.run (q18.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q34 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q14 _ q36 _ (fun i => Alphabet.Claim (letters (q2 (q5.run (q18.run (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage) q35 :); have q38 := (Transfer.Prog.rep_readType _
        (fun ρ => Finset ρ.2) _ _ q37 :); have q257 := (fun (q39 : Reidx q30.stage) (q40 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q5.run (q18.run (q30.run (q39.run i)))))))) (q41 : Rep q39.stage E.g q40) =>
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q11 _ (abc z) _ (fun i => letters (q2 (q5.run (q18.run (q30.run (q39.run i)))))) (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q11
        (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q30) q39))) :); have q44 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q30) q39 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q18.run (q30.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage) q44 :);
        have q46 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q18) q30) q39 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q18.run (q30.run
        (q39.run i)))) q45 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q47 :); have q49 := (@Transfer.Prog.models_push q39.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q11 Transfer.Prog.empty (abc z)) (socket a) (fun i => ⟨PUnit.unit, letters (q2 (q5.run (q18.run (q30.run (q39.run i)))))⟩) (fun i => port (q2 (q5.run (q18.run (q30.run
        (q39.run i))))) (q6 (q18.run (q30.run (q39.run i))))) q43 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q49 :); have q256 := (fun (q51 : Reidx q39.stage)
        (q52 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q2 (q5.run (q18.run (q30.run (q39.run (q51.run i))))))) (port (q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))) (q6 (q18.run (q30.run (q39.run (q51.run i)))))))
        (q53 : Rep q51.stage E.x q52) => have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ q44 q51)) :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))) (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ q4 _ z.f _ q44 q51) :);
        have q58 := (@Transfer.Prog.models_push q51.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q56 (fun i => ⟨PUnit.unit, q2 (q5.run
        (q18.run (q30.run (q39.run (q51.run i)))))⟩) (fun i => none) q57 q55 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ a.val _ (fun i => q6 (q18.run (q30.run (q39.run (q51.run i))))) q58
        (@Rep.reidx _ q8 _ a.val _ q46 q51) :); have q64 := (fun (q63 : ShelfModel.Sample) => q31 (q39.run (q51.run q63)) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q14 _ q15 _ (fun i => Alphabet.Key (letters (q2 (q5.run
        (q18.run (q30.run (q39.run (q51.run i)))))))) (@Transfer.Prog.models_empty q51.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ _ _ _ (@Transfer.Prog.models_empty q51.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q11 (abc._proof_1 z) _ q57))) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q21 _ (foot E) _ (fun i => q19 (q30.run (q39.run (q51.run i)))) q65 (@Rep.reidx _ q21 _ _ _
        (@Rep.reidx _ q21 _ _ _ (@Rep.reidx _ q21 _ _ q19 q20 q30) q39) q51) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q27 _ (fun i => FiniteEnum.Seq (q19 (q30.run (q39.run (q51.run i))))) q57 q67 :); have q69 := (@Transfer.Prog.models_assumeProof q51.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q27) (@room._proof_1 z (foot E)) (fun i => ⟨⟨PUnit.unit, q2 (q5.run
        (q18.run (q30.run (q39.run (q51.run i)))))⟩, FiniteEnum.Seq (q19 (q30.run (q39.run (q51.run i))))⟩) q64 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q21 _ (foot E) _ (fun i => q19
        (q30.run (q39.run (q51.run i)))) q58 (@Rep.reidx _ q21 _ _ _ (@Rep.reidx _ q21 _ _ _ (@Rep.reidx _ q21 _ _ q19 q20 q30) q39) q51) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@shelf._proof_1 z q56 (foot E)) _ q70 :);
        have q73 := (@Transfer.Prog.models_push q51.stage ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (NSA.Arr q27 (beds z)) (Transfer.Prog.assumeProof
        ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) (HFinite q27) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) q27) q72) (shelf q56 (foot E)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))⟩, FiniteEnum.Seq (q19 (q30.run (q39.run (q51.run i))))⟩, q31 (q39.run (q51.run i))⟩)
        (fun i => tray none (q19 (q30.run (q39.run (q51.run i))))) q69 q71 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q18.run (q30.run (q39.run (q51.run i))))) q57
        (@Rep.reidx _ q8 _ a.val _ q46 q51) :); have q75 := (@Transfer.Prog.models_push q51.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) q60 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))⟩, q6 (q18.run
        (q30.run (q39.run (q51.run i))))⟩) (fun (i : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q5.run (q18.run (q30.run
        (q39.run (q51.run i)))))).C)) (FiniteEnum.Seq (q19 (q30.run (q39.run (q51.run i))))) (Fintype.ofFinite (FiniteEnum.Seq (q19 (q30.run (q39.run (q51.run i)))))) (tray none (q19 (q30.run (q39.run (q51.run i)))))) q74
        (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q73) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@rack._proof_1 z q56 (foot E)) _ q70 :); have q77 := (@Transfer.Prog.models_push q51.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.2) (firings q60) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Slab (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) q60) q61 (fun (i : ShelfModel.Sample) =>
        @Sigma.mk ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (⟨⟨PUnit.unit, q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))⟩, q6 (q18.run (q30.run (q39.run (q51.run i))))⟩)
        (@Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))).C)) (FiniteEnum.Seq (q19 (q30.run (q39.run
        (q51.run i))))) (Fintype.ofFinite (FiniteEnum.Seq (q19 (q30.run (q39.run (q51.run i)))))) (tray none (q19 (q30.run (q39.run (q51.run i))))))) (fun i => racked none (q19 (q30.run (q39.run (q51.run i))))) q75 q76 :);
        have q78 := (@Transfer.Prog.models_push q51.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Assign ρ.2) (fun ρ => Option ρ.1.1.1.2.K.V) (modes z) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.2) (firings q60) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Slab (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) q60) q61) q56 (fun
        (i : ShelfModel.Sample) => @Sigma.mk ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.2) (@Sigma.mk ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Slab
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (⟨⟨PUnit.unit, q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))⟩, q6 (q18.run (q30.run (q39.run (q51.run i))))⟩) (@Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q5.run (q18.run (q30.run
        (q39.run (q51.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))).C)) (FiniteEnum.Seq (q19 (q30.run (q39.run (q51.run i))))) (Fintype.ofFinite (FiniteEnum.Seq (q19 (q30.run (q39.run
        (q51.run i)))))) (tray none (q19 (q30.run (q39.run (q51.run i))))))) (racked none (q19 (q30.run (q39.run (q51.run i)))))) (fun i => none) q77 q55 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim
        (letters ρ.1.1.1.1.2))) q42 _ E.g _ (fun i => q40 (q51.run i)) q78 (@Rep.reidx _ q42 _ E.g q40 q41 q51) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr (letters ρ.1.1.1.1.1.2)
        (port ρ.1.1.1.1.1.2 ρ.1.1.1.1.2)) q54 _ E.x _ q52 q79 q53 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawShoot._proof_1 z a q60 q61 q56 E.g E.x) _ q80 :); have q83 := (@Transfer.Prog.models_push q51.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) (scenes q56 a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q8
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q56) a.val) q82 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q18.run (q30.run
        (q39.run (q51.run i)))))⟩, none⟩, q6 (q18.run (q30.run (q39.run (q51.run i))))⟩) (fun i => Assign.mold (racked none (q19 (q30.run (q39.run (q51.run i))))) none (q40 (q51.run i)) (q52 i)) q59 q81 :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) (Foot z) _ (foot E) _ (fun i => q19 (q30.run (q39.run (q51.run i)))) q57 (@Rep.reidx _ q21 _ _ _ (@Rep.reidx _ q21 _ _ _
        (@Rep.reidx _ q21 _ _ q19 q20 q30) q39) q51) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _ q107 :); have q109 := (@Transfer.Prog.models_push q51.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) q56) q84.val (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))⟩, none⟩) (fun i => Parcel.src (q19 (q30.run (q39.run (q51.run i))))) q58 q108 :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q8 _ a.val _ (fun i => q6 (q18.run (q30.run (q39.run (q51.run i))))) q109 (@Rep.reidx _ q8 _ a.val _ q46 q51) :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q131) _ (@Transfer.Prog.models_push _ _ _ q42 _ _ _ _ q57 (@Rep.reidx _ q42 _ E.g q40 q41 q51)) :); have q133 := (@Transfer.Prog.models_push q51.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q56) q84.val) ((query E).val) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q18.run (q30.run (q39.run
        (q51.run i)))))⟩, none⟩, Parcel.src (q19 (q30.run (q39.run (q51.run i))))⟩) (fun i => Parcel.testSrc (q40 (q51.run i))) q109 q132 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.2))) q21 _
        (foot E) _ (fun i => q19 (q30.run (q39.run (q51.run i)))) q57 (@Rep.reidx _ q21 _ _ _ (@Rep.reidx _ q21 _ _ _ (@Rep.reidx _ q21 _ _ q19 q20 q30) q39) q51) :); have q158 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q156) _ q157 :); have q159 := (@Transfer.Prog.models_push q51.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q84.val
        (fun i => ⟨PUnit.unit, q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))⟩) (fun i => Parcel.src (q19 (q30.run (q39.run (q51.run i))))) q57 q108 :); have q160 := (@Transfer.Prog.models_push q51.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q84) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) q84.val) (load E) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))⟩, Parcel.src (q19 (q30.run (q39.run (q51.run i))))⟩) (fun i => Parcel.load (q19 (q30.run (q39.run
        (q51.run i))))) q159 q158 :); have q161 := (@Transfer.Prog.models_push q51.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Option ρ.1.1.2.K.V) (modes z) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q84) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) q84.val) (load E)) q56 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))⟩, Parcel.src (q19 (q30.run (q39.run (q51.run i))))⟩, Parcel.load (q19 (q30.run (q39.run
        (q51.run i))))⟩) (fun i => none) q160 q55 :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (@Batch.scene._proof_1 z q84 (load E) q56) _ q161 :); have q163 := (@Transfer.Prog.models_push q51.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes q56 q84) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q56) q84.val) (query E).val) q85 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q18.run (q30.run
        (q39.run (q51.run i)))))⟩, none⟩, Parcel.src (q19 (q30.run (q39.run (q51.run i))))⟩, Parcel.testSrc (q40 (q51.run i))⟩) (fun i => Kiln.glass (Parcel.load (q19 (q30.run (q39.run (q51.run i))))) none 0) q133 q162 :);
        have q198 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q197) _ (@Transfer.Prog.models_push _ _ _ q42 _ E.g _ _ q157 (@Rep.reidx _ q42 _ E.g q40 q41 q51)) :); have q199 := (@Transfer.Prog.models_push q51.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map z q84 (query E)) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes q56 q84) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q56) q84.val) (query E).val) q85) (probe E) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q18.run
        (q30.run (q39.run (q51.run i)))))⟩, none⟩, Parcel.src (q19 (q30.run (q39.run (q51.run i))))⟩, Parcel.testSrc (q40 (q51.run i))⟩, Kiln.glass (Parcel.load (q19 (q30.run (q39.run (q51.run i))))) none 0⟩) (fun i => Parcel.testMap (q19
        (q30.run (q39.run (q51.run i)))) (q40 (q51.run i))) q163 q198 :); have q200 := (@Transfer.Prog.models_push q51.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ =>
        Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes q56 q84) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) q56) q84.val) a.val) q86 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))⟩, none⟩, Parcel.src (q19 (q30.run (q39.run (q51.run i))))⟩, q6 (q18.run (q30.run (q39.run
        (q51.run i))))⟩) (fun i => Mold.ker (Kiln.glass (Parcel.load (q19 (q30.run (q39.run (q51.run i))))) none 0) (Parcel.testMap (q19 (q30.run (q39.run (q51.run i)))) (q40 (q51.run i)))) q110
        (Transfer.Prog.rep_read _ _ _ _ _ q111 _ q199) :); have q244 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q21 _ (foot E) _ (fun i => q19 (q30.run (q39.run (q51.run i)))) q74
        (@Rep.reidx _ q21 _ _ _ (@Rep.reidx _ q21 _ _ _ (@Rep.reidx _ q21 _ _ q19 q20 q30) q39) q51) :); have q245 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr (letters ρ.1.1.2) (port ρ.1.1.2 ρ.1.2)) q54 _ E.x _ q52 q244 q53 :);
        have q246 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q243) _ q245 :); have q247 := (@Transfer.Prog.models_push q51.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map z q84 a) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes q56 q84) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q56) q84.val) a.val) q86) (read E) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q18.run (q30.run
        (q39.run (q51.run i)))))⟩, none⟩, Parcel.src (q19 (q30.run (q39.run (q51.run i))))⟩, q6 (q18.run (q30.run (q39.run (q51.run i))))⟩, Mold.ker (Kiln.glass (Parcel.load (q19 (q30.run (q39.run (q51.run i))))) none 0) (Parcel.testMap
        (q19 (q30.run (q39.run (q51.run i)))) (q40 (q51.run i)))⟩) (fun i => DFunLike.coe (Parcel.dataMap (q19 (q30.run (q39.run (q51.run i))))) (q52 i)) q200 q246 :); have q248 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Scene.map._proof_1 z q84 a q56 q86 (read E)) _ q247 :); have q250 := (@Transfer.Prog.models_push q51.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Mold ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ =>
        Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes q56 a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) (scenes q56 a) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) q56) a.val) q82) q249 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q18.run (q30.run (q39.run (q51.run i)))))⟩, none⟩, q6 (q18.run (q30.run (q39.run (q51.run i))))⟩, Assign.mold (racked none (q19 (q30.run
        (q39.run (q51.run i))))) none (q40 (q51.run i)) (q52 i)⟩) (fun i => Mold.map (Mold.ker (Kiln.glass (Parcel.load (q19 (q30.run (q39.run (q51.run i))))) none 0) (Parcel.testMap (q19 (q30.run (q39.run (q51.run i)))) (q40 (q51.run i))))
        (DFunLike.coe (Parcel.dataMap (q19 (q30.run (q39.run (q51.run i))))) (q52 i))) q83 q248 :); have q251 := (Transfer.Prog.tr_readProp _ (fun ρ => Mold.Same ρ.1.2 ρ.2) _ _ q250 :); have q254 := (fun (q252 : ShelfModel.Sample) => q0 _
        (q6 (q18.run (q30.run (q39.run (q51.run q252))))) _ (q31 (q39.run (q51.run q252))) (q40 (q51.run q252)) (q52 q252) :); have q255 := (Transfer.finish (Scene.Same q82 q249) _ q251 q254 :); (Transfer.doneBase q51.stage _ q255 :) :);
        (Transfer.discharge _ _ q54 _ _ q50 q256 :) :); (Transfer.discharge _ _ q42 _ _ q38 q257 :) :); (Transfer.dischargeProof _ _ _ (_root_.id (@room._proof_1 z (foot E))) _ (Transfer.tr_fact (IsHFinite q27) _ q29) q258 :) :);
        (Transfer.discharge _ _ q21 _ _ q17 q260 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q261 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q263 :)
      exact Transfer.doneClose _ _ q265); intro capture capture capture capture capture capture)
  exact Parcel.represent ..
