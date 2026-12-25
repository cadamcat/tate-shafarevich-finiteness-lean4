-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Mix

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
namespace Hinge

variable {I W : NSA.Obj.{0}}

namespace Std
def move {I W : Type} (c d : W → Equiv.Perm W) (e : Equiv.Perm (I × W))
    (s : (Bool × Bool) × W) : Equiv.Perm (I × W) :=
  if s.1.1 then
    if s.1.2 then e else (Equiv.refl I).prodCongr (d s.2)
  else (Equiv.refl I).prodCongr (c s.2)
end Std

abbrev Ticket (W : NSA.Obj.{0}) := (Bit ×ᵢ Bit) ×ᵢ W

def side (s : Ticket W) := ifst (ifst s)

variable (c d : Net W W) (e : HPerm (I ×ᵢ W))

def move : Net (I ×ᵢ W) (Ticket W) := Transfer.Prog.read
  ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → (delta% ρ.2) ≃ (delta% ρ.2))) × ((delta% (delta% ρ.1).2) → (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2))) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2)))
  (fun ρ => (Bool × Bool) × (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Equiv.Perm ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) × (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Std.move
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → (delta% ρ.2) ≃ (delta% ρ.2))) × ((delta% (delta% ρ.1).2) → (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2))) (fun ρ =>
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2)) (HPerm (ProdObj I W)) (Transfer.Prog.push
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → (delta% ρ.2) ≃ (delta% ρ.2))) (fun ρ => (delta% (delta% ρ.1).2) → (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2)) (Net W W) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% ρ.2) → (delta% ρ.2) ≃ (delta% ρ.2)) (Net W W) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty I) W) c) d) e) (Net (ProdObj I W) (Ticket W)) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           let q4 := GermKit.U.standard Type
                                           let q24 := ProdObj I W
                                           let q31 := HPerm q24
                                           have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 W q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q6 :);
                                             have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm W) _ (fun i => q2 i ≃ q2 i) q5 q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :);
                                             have q55 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → q2 (q10.run i) ≃ q2 (q10.run i)) (q12 : Rep q10.stage c q11) => have q13 := (Transfer.Prog.models_push _
                                             (fun ρ => Type) q4 _ W _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm W) _
                                             (fun i => q2 (q10.run i) ≃ q2 (q10.run i)) q13 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ W _ _ q13 (Rep.reidx q3 q10))) :);
                                             have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q54 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run i)) → q2 (q10.run
                                             (q16.run i)) ≃ q2 (q10.run (q16.run i))) (q18 : Rep q16.stage d q17) => have q52 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q16.stage I q19) => have q21 := (Transfer.Prog.models_push _
                                             (fun ρ => Type) q4 _ I _ q19 (@Transfer.Prog.models_empty q16.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q2 (q10.run (q16.run i))) q21 (Rep.reidx
                                             (Rep.reidx q3 q10) q16) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => q19 i × q2
                                             (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => q19 i × q2 (q10.run (q16.run i))) q25 q23 :);
                                             have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q26 :); have q51 := (fun (q28 : Reidx q16.stage) (q29 : (i : ShelfModel.Sample) → q19 (q28.run i) × q2 (q10.run (q16.run
                                             (q28.run i))) ≃ q19 (q28.run i) × q2 (q10.run (q16.run (q28.run i)))) (q30 : Rep q28.stage e q29) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q19 (q28.run i))
                                             (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q20 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q2 (q10.run (q16.run (q28.run i)))) q32 (Rep.reidx
                                             (Rep.reidx (Rep.reidx q3 q10) q16) q28) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.2 ≃ ρ.2) (Net W W) _ c _ (fun i => q11 (q16.run (q28.run i))) q33 (Rep.reidx
                                             (@Rep.reidx _ _ _ c q11 q12 q16) q28) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.2 ≃ ρ.1.2) (Net W W) _ d _ (fun i => q17 (q28.run i)) q34
                                             (@Rep.reidx _ _ _ d q17 q18 q28) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2) q31 _ e _ q29 q35 q30 :);
                                             have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std q28.stage Type Bool) :);
                                             have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q37 (@Transfer.tr_std q28.stage Type Bool) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                             ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj Bit Bit) _ (fun i => Bool × Bool) (@Transfer.Prog.models_empty q28.stage) q39 :);
                                             have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q2 (q10.run (q16.run (q28.run i)))) q40 (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q28) :);
                                             have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket W) _ (fun i => (Bool × Bool) × q2 (q10.run
                                             (q16.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => q19 (q28.run i) × q2 (q10.run (q16.run
                                             (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q33) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :);
                                             have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => q19 (q28.run i) × q2 (q10.run (q16.run (q28.run i)))) q44 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                             ρ.1.2 ≃ ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q19 (q28.run i) × q2 (q10.run (q16.run (q28.run i))) ≃ q19 (q28.run i) × q2 (q10.run
                                             (q16.run (q28.run i)))) q43 q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q50 := (@Transfer.Prog.fits q28.stage
                                             ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.2 ≃ ρ.2)) × (ρ.1.2 → ρ.1.2 ≃ ρ.1.2)) × (ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ =>
                                             (Bool × Bool) × ρ.1.1.1.2 → Equiv.Perm (ρ.1.1.1.1.2 × ρ.1.1.1.2)) (fun ρ => Std.move ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                             ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.2 ≃ ρ.2)) × (ρ.1.2 → ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2) q31 (Transfer.Prog.push
                                             ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.2 ≃ ρ.2)) (fun ρ => ρ.1.2 → ρ.1.2 ≃ ρ.1.2) (Net W W) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.2 ≃ ρ.2)
                                             (Net W W) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) W) c) d) e) (Net q24 (Ticket W)) (fun i =>
                                             ⟨⟨⟨⟨⟨PUnit.unit, q19 (q28.run i)⟩, q2 (q10.run (q16.run (q28.run i)))⟩, q11 (q16.run (q28.run i))⟩, q17 (q28.run i)⟩, q29 i⟩) q36 q49 :); (Transfer.doneBase q28.stage _ q50 :) :);
                                             (Transfer.discharge _ _ q31 _ _ q27 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage (Type 1) Type) q52 :) :); (Transfer.discharge _ _ (Net W W) _ _ q15 q54 :) :);
                                             (Transfer.discharge _ _ (Net W W) _ _ q9 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :)
                                           exact Transfer.doneClose _ _ q58))

variable [Testable I] [Nonempty I] [Testable W] [Nonempty W]
variable (F : (I ×ᵢ W) → V.Flag) (l : Legal F)
include l

set_option maxHeartbeats 4000000 in
theorem cost :
    4 * edge (move c d e) F =
      2 * ravg (fun i => edge c (fun w => F (ipair i w))) +
      ravg (fun i => edge d (fun w => F (ipair i w))) +
      gap F (fun z => F (e z)) := by
  unfold edge
  rw [ravg_pair (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto (I ×ᵢ W) J)) (plot_proof fun i => testable_prod I W)) (plot_proof fun i =>
                            instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElProdObj)) (plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (Plot.app
    (l J_1) ‹Plot x_1›)) (Plot.app (l J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (I ×ᵢ W)) (I ×ᵢ W)) J_1) (Plot.app (legal_ieval_const (move c d e) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1)
    (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›)))))) _,ravg_pair (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto W J)) (plot_proof fun i =>
                                                                                                   ‹Testable W›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El W)›)) (plot_fun fun J_1 r x_1 a =>
    Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (I ×ᵢ W) J_1)) (plot_proof fun i => testable_prod I W)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElProdObj)) (plot_fun
    fun J_2 r_1 x_2 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2)) (Plot.app (l J_2) ‹Plot x_2›)) (Plot.app (l J_2) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (I ×ᵢ W)) (I ×ᵢ W)) J_2) (Plot.app (legal_ieval_const (move c d e) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
    ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
    (Bit ×ᵢ Bit)) W) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) ‹Plot x_2›))))))) _,ravg_bit (h := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto Bit J)) (plot_proof fun i => Scale.instTestableOfSmallBot Bit)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => instNonemptyHy Bool)) (plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto W J_1)) (plot_proof fun i => ‹Testable W›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El W)›)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto (I ×ᵢ W) J_2)) (plot_proof fun i => testable_prod I W)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElProdObj)) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Scale.legal_pow 2 J_3) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_3) (legal_auto V J_3)) (Plot.app (l J_3) ‹Plot x_3›)) (Plot.app (l J_3) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (I ×ᵢ W)) (I ×ᵢ W)) J_3) (Plot.app (legal_ieval_const (move c d e) J_3) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Bit ×ᵢ Bit)) W) J_3) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bit) J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
    (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
      (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) ‹Plot x_3›)))))))) _,ravg_bit (h := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto W J)) (plot_proof fun i => ‹Testable W›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El W)›)) (plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (I ×ᵢ W) J_1)) (plot_proof fun i => testable_prod I W)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElProdObj)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2)) (Plot.app (l J_2) ‹Plot x_2›)) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (I ×ᵢ W)) (I ×ᵢ W)) J_2) (Plot.app (legal_ieval_const (move c d e) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Bit ×ᵢ Bit)) W) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bit) (std false)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) ‹Plot x_2›))))))) _,ravg_bit
    (h := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto W J)) (plot_proof fun i => ‹Testable W›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i =>
               ‹Nonempty (NSA.Obj.El W)›)) (plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (I ×ᵢ W) J_1)) (plot_proof fun i => testable_prod I W)) (plot_proof fun i =>
      instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElProdObj)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2)) (Plot.app (l J_2) ‹Plot x_2›))
      (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
      Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (I ×ᵢ W)) (I ×ᵢ W)) J_2) (Plot.app (legal_ieval_const (move c d e) J_2) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (Bit ×ᵢ Bit)) W) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
      (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bit) (std true)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
      (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) ‹Plot x_2›))))))) _]
  rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto W J_1)) (plot_proof fun i => ‹Testable W›)) (plot_proof fun i =>
                            instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El W)›)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2))
    (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
    (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)))) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
    (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W) J_2) (Plot.app (legal_ieval_const c J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
    (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)))))))) (I:=I) _,ravg_swap (hf := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1)
                                                                                                    (legal_auto W J_1)) (plot_proof fun i => ‹Testable W›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty
                                                                                                    (NSA.Obj.El W)›)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2)
    (legal_auto V J_2)) (Plot.app (l J_2) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) W) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
      (plot_id J_2))))) ‹Plot x_2›)))) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W) J_2) (Plot.app (legal_ieval_const d J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)))))))) (I:=I) _]
  (suffices q0 : ∀ (i : NSA.Obj.El W), 4 * ((((ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval (move c d e) (ipair (ipair (std false) (std false)) i)) i_1)) ^ 2) + ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval (move c d e)
     (ipair (ipair (std false) (std true)) i)) i_1)) ^ 2) / 2 + ((ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval (move c d e) (ipair (ipair (std true) (std false)) i)) i_1)) ^ 2) + ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval
     (ieval (move c d e) (ipair (ipair (std true) (std true)) i)) i_1)) ^ 2) / 2) / 2) = ((2 * ravg fun i_1 => ravg fun i_2 => Flag.d ((fun w => F (ipair i_1 w)) i_2) ((fun w => F (ipair i_1 w)) (HEquiv.eval (ieval c i) i_2)) ^ 2) + ravg
     fun i_1 => ravg fun i_2 => Flag.d ((fun w => F (ipair i_1 w)) i_2) ((fun w => F (ipair i_1 w)) (HEquiv.eval (ieval d i) i_2)) ^ 2) + gap F fun z => F (HEquiv.eval e z) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 : (Space.{1}) := internalSpace Dyn
      let q5 := GermKit.U.standard Type
      let q6 := ProdObj I W
      have q11 := @instHFiniteOfTestable _ (@testable_prod _ _ qi1 qi3)
      let q24 := HPerm q6
      let q25 := move c d e
      let q26 := ProdObj Bit Bit
      let q27 := ipair (std false) (std false)
      have q30 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q31 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q6) q6
      have q34 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
      let q35 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q26) W
      let q45 := Space.witness q4
      have q47 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El W) (q3 : Plot q2) => have q7 := (Plot.app (@legal_ravg.{0} G q1) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) q6 q1) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) =>
        @testable_prod _ _ qi1 qi3 :); have q12 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => q11) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) =>
        q11) q12 :); have q15 := (fun (q14 : NSA.Obj.El q1.obj) => @instNonemptyElProdObj _ _ qi2 qi4 :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 q15 (plot_proof q15) :); have q44 := (fun (q17 : Probe) (q18 : NSA.Obj.El
        (Arr q17.obj q1.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El q6) (q20 : Plot q19) => have q21 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q17 :); have q22 := (Plot.app (Plot.app (@Flag.legal_d G kx C q17) q21) (Plot.app
        (l q17) q20) :); have q29 := (fun (q23 : NSA.Obj.El q17.obj) => @HEquiv.eval._proof_1 q6 q6 (ieval q25 (ipair q27 (q2 (ieval q18 q23)))) (q19 q23) :); have q33 := (fun (q32 : NSA.Obj.El q17.obj) => @ipair._proof_1 q26 W q27 (q2
        (ieval q18 q32)) :); have q36 := (@legal_auto _ _ _ q34 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q26 q35 q27) q17 :); have q37 := (Plot.app (@legal_ieval_const q17.obj q1.obj q18 q17)
        (plot_id q17) :); have q38 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q36 (Plot.app (Plot.asLegal q3 q17) q37) :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const (Ticket W) q24 q25 q17) (fun i => ipair q27 (q2
        (ieval q18 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q38) :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q30 q31 q17) q39 :); have q41 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.1.2) q40 q20 :); have q42 := (@Plot.app _ _ _ _ _ _ _ _ (l q17) (fun i => HEquiv.eval (ieval q25 (ipair q27 (q2 (ieval q18 i)))) (q19 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q41) :); (Plot.app (@Scale.legal_pow G 2 q17)
        (Plot.app q22 q42) :) :); have q46 := (@plot_fun q1 (fun i => NSA.Obj.El q6) (fun i x => Scale.R G) q4 q45 (fun i => instLawElInternalSpaceDyn q6) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F i_1) (F
        (HEquiv.eval (ieval q25 (ipair q27 (q2 i))) i_1)) ^ 2 :) q44 :); (Plot.app q16 q46 :)
      have q48 := @instNonemptyElProdObj _ _ qi2 qi4
      have q49 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q45 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval q25
        (ipair q27 i)) i_1)) ^ 2 :) q47
      have q50 := @instHFiniteOfTestable _ qi3
      let q51 := HDist.measure (HDist.unif W)
      have q52 := @HMeasure.slim_of_testable _ q51 qi3
      have q53 := @instModMassMeasure W G (HDist.unif W)
      have q54 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q51) (fun i => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval q25 (ipair q27 i)) i_1)) ^ 2 :) q49
      let q75 := ipair (std false) (std true)
      have q90 := fun (q55 : Probe) (q56 : NSA.Obj.El q55.obj → NSA.Obj.El W) (q57 : Plot q56) => have q58 := (Plot.app (@legal_ravg.{0} G q55) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) q6 q55) :); have q60 := (fun
        (q59 : NSA.Obj.El q55.obj) => @testable_prod _ _ qi1 qi3 :); have q61 := (@Plot.app _ _ _ _ _ _ _ _ q58 q60 (plot_proof q60) :); have q63 := (plot_proof (fun (q62 : NSA.Obj.El q55.obj) => q11) :);
        have q64 := (@Plot.app _ _ _ _ _ _ _ _ q61 (fun (q62 : NSA.Obj.El q55.obj) => q11) q63 :); have q66 := (plot_proof (fun (q65 : NSA.Obj.El q55.obj) => q48) :); have q67 := (@Plot.app _ _ _ _ _ _ _ _ q64 (fun
        (q65 : NSA.Obj.El q55.obj) => q48) q66 :); have q88 := (fun (q68 : Probe) (q69 : NSA.Obj.El (Arr q68.obj q55.obj)) (q70 : NSA.Obj.El q68.obj → NSA.Obj.El q6) (q71 : Plot q70) => have q72 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) V q68 :); have q73 := (Plot.app (Plot.app (@Flag.legal_d G kx C q68) q72) (Plot.app (l q68) q71) :); have q77 := (fun (q74 : NSA.Obj.El q68.obj) => @HEquiv.eval._proof_1 q6 q6 (ieval q25 (ipair q75 (q56
        (ieval q69 q74)))) (q70 q74) :); have q79 := (fun (q78 : NSA.Obj.El q68.obj) => @ipair._proof_1 q26 W q75 (q56 (ieval q69 q78)) :); have q80 := (@legal_auto _ _ _ q34 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2) q26 q35 q75) q68 :); have q81 := (Plot.app (@legal_ieval_const q68.obj q55.obj q69 q68) (plot_id q68) :); have q82 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q80 (Plot.app (Plot.asLegal q57 q68) q81) :);
        have q83 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const (Ticket W) q24 q25 q68) (fun i => ipair q75 (q56 (ieval q69 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q82) :); have q84 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q30 q31 q68) q83 :); have q85 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q84 q71 :); have q86 := (@Plot.app _ _ _ _ _ _ _ _ (l q68) (fun i => HEquiv.eval (ieval q25 (ipair q75 (q56
        (ieval q69 i)))) (q70 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 q85) :); (Plot.app (@Scale.legal_pow G 2 q68) (Plot.app q73 q86) :) :); have q89 := (@plot_fun q55 (fun i => NSA.Obj.El q6) (fun i x => Scale.R G) q4 q45 (fun i =>
        instLawElInternalSpaceDyn q6) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval q25 (ipair q75 (q56 i))) i_1)) ^ 2 :) q88 :); (Plot.app q67 q89 :)
      have q91 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q45 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval q25
        (ipair q75 i)) i_1)) ^ 2 :) q90
      have q92 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q51) (fun i => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval q25 (ipair q75 i)) i_1)) ^ 2 :) q91
      have q93 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q114 := ipair (std true) (std false)
      have q130 := fun (q94 : Probe) (q95 : NSA.Obj.El q94.obj → NSA.Obj.El W) (q96 : Plot q95) => have q97 := (Plot.app (@legal_ravg.{0} G q94) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) q6 q94) :); have q99 := (fun
        (q98 : NSA.Obj.El q94.obj) => @testable_prod _ _ qi1 qi3 :); have q100 := (@Plot.app _ _ _ _ _ _ _ _ q97 q99 (plot_proof q99) :); have q102 := (plot_proof (fun (q101 : NSA.Obj.El q94.obj) => q11) :);
        have q103 := (@Plot.app _ _ _ _ _ _ _ _ q100 (fun (q101 : NSA.Obj.El q94.obj) => q11) q102 :); have q105 := (plot_proof (fun (q104 : NSA.Obj.El q94.obj) => q48) :); have q106 := (@Plot.app _ _ _ _ _ _ _ _ q103 (fun
        (q104 : NSA.Obj.El q94.obj) => q48) q105 :); have q128 := (fun (q107 : Probe) (q108 : NSA.Obj.El (Arr q107.obj q94.obj)) (q109 : NSA.Obj.El q107.obj → NSA.Obj.El q6) (q110 : Plot q109) => have q111 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) V q107 :); have q112 := (Plot.app (Plot.app (@Flag.legal_d G kx C q107) q111) (Plot.app (l q107) q110) :); have q116 := (fun (q113 : NSA.Obj.El q107.obj) => @HEquiv.eval._proof_1 q6 q6 (ieval q25
        (ipair q114 (q95 (ieval q108 q113)))) (q109 q113) :); have q119 := (fun (q117 : NSA.Obj.El q107.obj) => @ipair._proof_1 q26 W q114 (q95 (ieval q108 q117)) :); have q120 := (@legal_auto _ _ _ q34 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q26 q35 q114) q107 :); have q121 := (Plot.app (@legal_ieval_const q107.obj q94.obj q108 q107) (plot_id q107) :); have q122 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q120
        (Plot.app (Plot.asLegal q96 q107) q121) :); have q123 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const (Ticket W) q24 q25 q107) (fun i => ipair q114 (q95 (ieval q108 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q119 q122) :);
        have q124 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q30 q31 q107) q123 :); have q125 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q124 q110 :); have q126 := (@Plot.app _ _ _ _ _ _ _ _ (l q107)
        (fun i => HEquiv.eval (ieval q25 (ipair q114 (q95 (ieval q108 i)))) (q109 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q116 q125) :); (Plot.app (@Scale.legal_pow G 2 q107) (Plot.app q112 q126) :) :); have q129 := (@plot_fun q94
        (fun i => NSA.Obj.El q6) (fun i x => Scale.R G) q4 q45 (fun i => instLawElInternalSpaceDyn q6) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval q25 (ipair q114
        (q95 i))) i_1)) ^ 2 :) q128 :); (Plot.app q106 q129 :)
      have q131 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q45 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval q25
        (ipair q114 i)) i_1)) ^ 2 :) q130
      have q132 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q51) (fun i => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval q25 (ipair q114 i)) i_1)) ^ 2 :) q131
      let q153 := ipair (std true) (std true)
      have q169 := fun (q133 : Probe) (q134 : NSA.Obj.El q133.obj → NSA.Obj.El W) (q135 : Plot q134) => have q136 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) q6 q133 :); have q138 := (fun (q137 : NSA.Obj.El q133.obj) =>
        @testable_prod _ _ qi1 qi3 :); have q139 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q133) q136) q138 (plot_proof q138) :); have q141 := (plot_proof (fun (q140 : NSA.Obj.El q133.obj) => q11) :);
        have q142 := (@Plot.app _ _ _ _ _ _ _ _ q139 (fun (q140 : NSA.Obj.El q133.obj) => q11) q141 :); have q144 := (plot_proof (fun (q143 : NSA.Obj.El q133.obj) => q48) :); have q145 := (@Plot.app _ _ _ _ _ _ _ _ q142 (fun
        (q143 : NSA.Obj.El q133.obj) => q48) q144 :); have q167 := (fun (q146 : Probe) (q147 : NSA.Obj.El (Arr q146.obj q133.obj)) (q148 : NSA.Obj.El q146.obj → NSA.Obj.El q6) (q149 : Plot q148) => have q150 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) V q146 :); have q151 := (Plot.app (Plot.app (@Flag.legal_d G kx C q146) q150) (Plot.app (l q146) q149) :); have q155 := (fun (q152 : NSA.Obj.El q146.obj) => @HEquiv.eval._proof_1 q6 q6 (ieval q25
        (ipair q153 (q134 (ieval q147 q152)))) (q148 q152) :); have q158 := (fun (q156 : NSA.Obj.El q146.obj) => @ipair._proof_1 q26 W q153 (q134 (ieval q147 q156)) :); have q159 := (@legal_auto _ _ _ q34 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q26 q35 q153) q146 :); have q160 := (Plot.app (@legal_ieval_const q146.obj q133.obj q147 q146) (plot_id q146) :); have q161 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q159
        (Plot.app (Plot.asLegal q135 q146) q160) :); have q162 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const (Ticket W) q24 q25 q146) (fun i => ipair q153 (q134 (ieval q147 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q158 q161) :);
        have q163 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q30 q31 q146) q162 :); have q164 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q163 q149 :); have q165 := (@Plot.app _ _ _ _ _ _ _ _ (l q146)
        (fun i => HEquiv.eval (ieval q25 (ipair q153 (q134 (ieval q147 i)))) (q148 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q155 q164) :); (Plot.app (@Scale.legal_pow G 2 q146) (Plot.app q151 q165) :) :); have q168 := (@plot_fun q133
        (fun i => NSA.Obj.El q6) (fun i x => Scale.R G) q4 q45 (fun i => instLawElInternalSpaceDyn q6) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval q25 (ipair q153
        (q134 i))) i_1)) ^ 2 :) q167 :); (Plot.app q145 q168 :)
      have q170 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q45 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval q25
        (ipair q153 i)) i_1)) ^ 2 :) q169
      have q171 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q51) (fun i => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval q25 (ipair q153 i)) i_1)) ^ 2 :) q170
      have q172 := Sums.add _ (Sums.div _ 2 (Sums.add _ q54 q92)) (Sums.div _ 2 (Sums.add _ q132 q171))
      have q173 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      let q209 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) W
      let q221 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty W) W
      have q233 := fun (q174 : Probe) (q175 : NSA.Obj.El q174.obj → NSA.Obj.El W) (q176 : Plot q175) => have q177 := (Plot.app (@legal_ravg.{0} G q174) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q174) :); have q179 := (plot_proof (fun
        (q178 : NSA.Obj.El q174.obj) => qi1) :); have q180 := (@Plot.app _ _ _ _ _ _ _ _ q177 (fun (q178 : NSA.Obj.El q174.obj) => qi1) q179 :); have q182 := (fun (q181 : NSA.Obj.El q174.obj) => @instHFiniteOfTestable _ qi1 :);
        have q183 := (@Plot.app _ _ _ _ _ _ _ _ q180 q182 (plot_proof q182) :); have q185 := (plot_proof (fun (q184 : NSA.Obj.El q174.obj) => qi2) :); have q186 := (@Plot.app _ _ _ _ _ _ _ _ q183 (fun (q184 : NSA.Obj.El q174.obj) =>
        qi2) q185 :); have q231 := (fun (q187 : Probe) (q188 : NSA.Obj.El (Arr q187.obj q174.obj)) (q189 : NSA.Obj.El q187.obj → NSA.Obj.El I) (q190 : Plot q189) => have q191 := (Plot.app (@legal_ravg.{0} G q187) (@legal_auto _ _ _
        (NSA.instAllLegalEl q5) W q187) :); have q193 := (plot_proof (fun (q192 : NSA.Obj.El q187.obj) => qi3) :); have q194 := (@Plot.app _ _ _ _ _ _ _ _ q191 (fun (q192 : NSA.Obj.El q187.obj) => qi3) q193 :); have q196 := (plot_proof (fun
        (q195 : NSA.Obj.El q187.obj) => q50) :); have q197 := (@Plot.app _ _ _ _ _ _ _ _ q194 (fun (q195 : NSA.Obj.El q187.obj) => q50) q196 :); have q199 := (plot_proof (fun (q198 : NSA.Obj.El q187.obj) => qi4) :);
        have q200 := (@Plot.app _ _ _ _ _ _ _ _ q197 (fun (q198 : NSA.Obj.El q187.obj) => qi4) q199 :); have q229 := (fun (q201 : Probe) (q202 : NSA.Obj.El (Arr q201.obj q187.obj)) (q203 : NSA.Obj.El q201.obj → NSA.Obj.El W)
        (q204 : Plot q203) => have q205 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q201 :); have q208 := (fun (q206 : NSA.Obj.El q201.obj) => @ipair._proof_1 I W (q189 (ieval q202 q206)) (q203 q206) :); have q210 := (Plot.app
        (@legal_ieval_const q201.obj q187.obj q202 q201) (plot_id q201) :); have q211 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q30 q209 q201) (Plot.app (Plot.asLegal q190 q201) q210) :);
        have q212 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q211 q204 :); have q213 := (@Plot.app _ _ _ _ _ _ _ _ (l q201) (fun i => ipair (q189 (ieval q202 i)) (q203 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q208 q212) :);
        have q214 := (Plot.app (Plot.app (@Flag.legal_d G kx C q201) q205) q213 :); have q217 := (fun (q215 : NSA.Obj.El q201.obj) => @ipair._proof_1 I W (q189 (ieval q202 q215)) (HEquiv.eval (ieval c (q175 (ieval q188 (ieval q202 q215))))
        (q203 q215)) :); have q220 := (fun (q218 : NSA.Obj.El q201.obj) => @HEquiv.eval._proof_1 W W (ieval c (q175 (ieval q188 (ieval q202 q218)))) (q203 q218) :); have q222 := (Plot.app
        (@legal_ieval_const q187.obj q174.obj q188 q201) q210 :); have q223 := (Plot.app (@legal_ieval_const W (HPerm W) c q201) (Plot.app (Plot.asLegal q176 q201) q222) :); have q224 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
        (@legal_auto _ _ _ q30 q221 q201) q223 :); have q225 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q224 q204 :); have q226 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval c (q175 (ieval q188
        (ieval q202 i)))) (q203 i)) q211 (@Transfer.Prog.plot_read _ _ _ _ _ _ q220 q225) :); have q227 := (@Plot.app _ _ _ _ _ _ _ _ (l q201) (fun i => ipair (q189 (ieval q202 i)) (HEquiv.eval (ieval c (q175 (ieval q188 (ieval q202 i))))
        (q203 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q217 q226) :); (Plot.app (@Scale.legal_pow G 2 q201) (Plot.app q214 q227) :) :); have q230 := (@plot_fun q187 (fun i => NSA.Obj.El W) (fun i x => Scale.R G) q4 q45 (fun i =>
        instLawElInternalSpaceDyn W) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F (ipair (q189 i) i_1)) (F (ipair (q189 i) (HEquiv.eval (ieval c (q175 (ieval q188 i))) i_1))) ^ 2 :) q229 :);
        (Plot.app q200 q230 :) :); have q232 := (@plot_fun q174 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q45 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun i_2 =>
        Flag.d (F (ipair i_1 i_2)) (F (ipair i_1 (HEquiv.eval (ieval c (q175 i)) i_2))) ^ 2 :) q231 :); (Plot.app q186 q232 :)
      have q234 := @instHFiniteOfTestable _ qi1
      have q235 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q45 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun i_2 => Flag.d (F (ipair i_1 i_2)) (F (ipair i_1
        (HEquiv.eval (ieval c i) i_2))) ^ 2 :) q233
      have q236 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q51) (fun i => ravg fun i_1 => ravg fun i_2 => Flag.d (F (ipair i_1 i_2)) (F (ipair i_1 (HEquiv.eval (ieval c i) i_2))) ^ 2 :) q235
      have q294 := fun (q237 : Probe) (q238 : NSA.Obj.El q237.obj → NSA.Obj.El W) (q239 : Plot q238) => have q240 := (Plot.app (@legal_ravg.{0} G q237) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q237) :); have q242 := (plot_proof (fun
        (q241 : NSA.Obj.El q237.obj) => qi1) :); have q243 := (@Plot.app _ _ _ _ _ _ _ _ q240 (fun (q241 : NSA.Obj.El q237.obj) => qi1) q242 :); have q245 := (plot_proof (fun (q244 : NSA.Obj.El q237.obj) => q234) :);
        have q246 := (@Plot.app _ _ _ _ _ _ _ _ q243 (fun (q244 : NSA.Obj.El q237.obj) => q234) q245 :); have q248 := (plot_proof (fun (q247 : NSA.Obj.El q237.obj) => qi2) :); have q249 := (@Plot.app _ _ _ _ _ _ _ _ q246 (fun
        (q247 : NSA.Obj.El q237.obj) => qi2) q248 :); have q292 := (fun (q250 : Probe) (q251 : NSA.Obj.El (Arr q250.obj q237.obj)) (q252 : NSA.Obj.El q250.obj → NSA.Obj.El I) (q253 : Plot q252) => have q254 := (Plot.app
        (@legal_ravg.{0} G q250) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) W q250) :); have q256 := (plot_proof (fun (q255 : NSA.Obj.El q250.obj) => qi3) :); have q257 := (@Plot.app _ _ _ _ _ _ _ _ q254 (fun (q255 : NSA.Obj.El q250.obj) =>
        qi3) q256 :); have q259 := (plot_proof (fun (q258 : NSA.Obj.El q250.obj) => q50) :); have q260 := (@Plot.app _ _ _ _ _ _ _ _ q257 (fun (q258 : NSA.Obj.El q250.obj) => q50) q259 :); have q262 := (plot_proof (fun
        (q261 : NSA.Obj.El q250.obj) => qi4) :); have q263 := (@Plot.app _ _ _ _ _ _ _ _ q260 (fun (q261 : NSA.Obj.El q250.obj) => qi4) q262 :); have q290 := (fun (q264 : Probe) (q265 : NSA.Obj.El (Arr q264.obj q250.obj))
        (q266 : NSA.Obj.El q264.obj → NSA.Obj.El W) (q267 : Plot q266) => have q268 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q264 :); have q271 := (fun (q269 : NSA.Obj.El q264.obj) => @ipair._proof_1 I W (q252 (ieval q265 q269))
        (q266 q269) :); have q272 := (Plot.app (@legal_ieval_const q264.obj q250.obj q265 q264) (plot_id q264) :); have q273 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q30 q209 q264) (Plot.app
        (Plot.asLegal q253 q264) q272) :); have q274 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q273 q267 :); have q275 := (@Plot.app _ _ _ _ _ _ _ _ (l q264) (fun i => ipair (q252 (ieval q265 i)) (q266 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q271 q274) :); have q276 := (Plot.app (Plot.app (@Flag.legal_d G kx C q264) q268) q275 :); have q279 := (fun (q277 : NSA.Obj.El q264.obj) => @ipair._proof_1 I W (q252 (ieval q265 q277))
        (HEquiv.eval (ieval d (q238 (ieval q251 (ieval q265 q277)))) (q266 q277)) :); have q282 := (fun (q280 : NSA.Obj.El q264.obj) => @HEquiv.eval._proof_1 W W (ieval d (q238 (ieval q251 (ieval q265 q280)))) (q266 q280) :);
        have q283 := (Plot.app (@legal_ieval_const q250.obj q237.obj q251 q264) q272 :); have q284 := (Plot.app (@legal_ieval_const W (HPerm W) d q264) (Plot.app (Plot.asLegal q239 q264) q283) :); have q285 := (Transfer.Prog.plot_push _
        (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q30 q221 q264) q284 :); have q286 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q285 q267 :); have q287 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval
        (ieval d (q238 (ieval q251 (ieval q265 i)))) (q266 i)) q273 (@Transfer.Prog.plot_read _ _ _ _ _ _ q282 q286) :); have q288 := (@Plot.app _ _ _ _ _ _ _ _ (l q264) (fun i => ipair (q252 (ieval q265 i)) (HEquiv.eval (ieval d (q238
        (ieval q251 (ieval q265 i)))) (q266 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q279 q287) :); (Plot.app (@Scale.legal_pow G 2 q264) (Plot.app q276 q288) :) :); have q291 := (@plot_fun q250 (fun i => NSA.Obj.El W) (fun i x =>
        Scale.R G) q4 q45 (fun i => instLawElInternalSpaceDyn W) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F (ipair (q252 i) i_1)) (F (ipair (q252 i) (HEquiv.eval (ieval d (q238
        (ieval q251 i))) i_1))) ^ 2 :) q290 :); (Plot.app q263 q291 :) :); have q293 := (@plot_fun q237 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q45 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun i_2 => Flag.d (F (ipair i_1 i_2)) (F (ipair i_1 (HEquiv.eval (ieval d (q238 i)) i_2))) ^ 2 :) q292 :); (Plot.app q249 q293 :)
      have q295 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q45 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun i_2 => Flag.d (F (ipair i_1 i_2)) (F (ipair i_1
        (HEquiv.eval (ieval d i) i_2))) ^ 2 :) q294
      have q296 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q51) (fun i => ravg fun i_1 => ravg fun i_2 => Flag.d (F (ipair i_1 i_2)) (F (ipair i_1 (HEquiv.eval (ieval d i) i_2))) ^ 2 :) q295
      have q297 := @testable_prod _ _ qi1 qi3
      have q298 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q52) (gap F fun z => F (HEquiv.eval e z)) rfl
      have q299 := Sums.add _ (Sums.add _ (Sums.mul_left _ 2 q236) q296) q298
      have q300 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q52 q53 _ (@instSupportSupp W q51)
      have q301 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.mul_left _ 4 (Sums.div _ 2 q172)) q299 True.intro q0)); intro u
  unfold gap
  rw [ravg_pair (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (Plot.app (l J) ‹Plot x›)) (Plot.app (l J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (I ×ᵢ W) (I ×ᵢ W)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Type) (GermKit.U.standard Type) Transfer.Prog.empty (I ×ᵢ W)) (I ×ᵢ W)) (ieval (move c d e) (ipair (ipair (std false) (std false)) u))) J) ‹Plot x›))))) _,ravg_pair
    (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (Plot.app (l J) ‹Plot x›)) (Plot.app (l J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (I ×ᵢ W) (I ×ᵢ W)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Type) (GermKit.U.standard Type) Transfer.Prog.empty (I ×ᵢ W)) (I ×ᵢ W)) (ieval (move c d e) (ipair (ipair (std false) (std true)) u))) J) ‹Plot x›))))) _,ravg_pair
    (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (Plot.app (l J) ‹Plot x›)) (Plot.app (l J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (I ×ᵢ W) (I ×ᵢ W)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Type) (GermKit.U.standard Type) Transfer.Prog.empty (I ×ᵢ W)) (I ×ᵢ W)) (ieval (move c d e) (ipair (ipair (std true) (std false)) u))) J) ‹Plot x›))))) _,ravg_pair
    (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (Plot.app (l J) ‹Plot x›)) (Plot.app (l J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2)
    (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (I ×ᵢ W) (I ×ᵢ W)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (I ×ᵢ W)) (I ×ᵢ W)) (ieval (move c d e) (ipair (ipair (std true)
       (std true)) u))) J) ‹Plot x›))))) _,ravg_pair (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (Plot.app (l J) ‹Plot x›)) (Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (I ×ᵢ W) (I ×ᵢ W)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (I ×ᵢ W)) (I ×ᵢ W)) e) J) ‹Plot x›))))) _]
  (suffices q0 : ∀ (i : NSA.Obj.El I), 4 * ((((ravg fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval (ieval (move c d e) (ipair (ipair (std false) (std false)) u)) (ipair i j))) ^ 2) + ravg fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval
     (ieval (move c d e) (ipair (ipair (std false) (std true)) u)) (ipair i j))) ^ 2) / 2 + ((ravg fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval (ieval (move c d e) (ipair (ipair (std true) (std false)) u)) (ipair i j))) ^ 2) + ravg
     fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval (ieval (move c d e) (ipair (ipair (std true) (std true)) u)) (ipair i j))) ^ 2) / 2) / 2) = ((2 * ravg fun i_1 => Flag.d ((fun w => F (ipair i w)) i_1) ((fun w => F (ipair i w))
     (HEquiv.eval (ieval c u) i_1)) ^ 2) + ravg fun i_1 => Flag.d ((fun w => F (ipair i w)) i_1) ((fun w => F (ipair i w)) (HEquiv.eval (ieval d u) i_1)) ^ 2) + ravg fun j => Flag.d (F (ipair i j)) ((fun z => F (HEquiv.eval e z))
     (ipair i j)) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 : (Space.{1}) := internalSpace Dyn
      have q21 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q22 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W
      let q29 := ProdObj I W
      let q30 := ieval (move c d e) (ipair (ipair (std false) (std false)) u)
      have q33 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
      let q34 := HEquiv q29 q29
      let q35 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q29) q29
      let q41 := Space.witness q4
      have q43 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi3)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi3 :); have q11 := (plot_proof (fun
        (q10 : NSA.Obj.El q1.obj) => qi4) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi4) q11 :); have q40 := (fun (q13 : Probe) (q14 : NSA.Obj.El
        (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El W) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :); have q20 := (fun (q18 : NSA.Obj.El q13.obj) => @ipair._proof_1 I W (q2
        (ieval q14 q18)) (q15 q18) :); have q23 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q24 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q21 q22 q13) (Plot.app
        (Plot.asLegal q3 q13) q23) :); have q25 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q24 q16 :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ (l q13) (fun i => ipair (q2 (ieval q14 i)) (q15 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q25) :); have q27 := (Plot.app (Plot.app (@Flag.legal_d G kx C q13) q17) q26 :); have q32 := (fun (q28 : NSA.Obj.El q13.obj) => @HEquiv.eval._proof_1 q29 q29 q30 (ipair (q2 (ieval q14 q28))
        (q15 q28)) :); have q36 := (@legal_auto _ _ _ q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q34 q35 q30) q13 :); have q37 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => ipair
        (q2 (ieval q14 i)) (q15 i)) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q25) :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ (l q13) (fun i => HEquiv.eval q30 (ipair (q2 (ieval q14 i)) (q15 i)))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q37) :); (Plot.app (@Scale.legal_pow G 2 q13) (Plot.app q27 q38) :) :); have q42 := (@plot_fun q1 (fun i => NSA.Obj.El W) (fun i x => Scale.R G) q4 q41 (fun i => instLawElInternalSpaceDyn W)
        (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (ipair (q2 i) j)) (F (HEquiv.eval q30 (ipair (q2 i) j))) ^ 2 :) q40 :); (Plot.app q12 q42 :)
      have q44 := @instHFiniteOfTestable _ qi3
      have q45 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q41 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval q30
        (ipair i j))) ^ 2 :) q43
      have q46 := @instHFiniteOfTestable _ qi1
      let q47 := HDist.measure (HDist.unif I)
      have q48 := @HMeasure.slim_of_testable _ q47 qi1
      have q49 := @instModMassMeasure I G (HDist.unif I)
      have q50 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q47) (fun i => ravg fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval q30 (ipair i j))) ^ 2 :) q45
      let q78 := ieval (move c d e) (ipair (ipair (std false) (std true)) u)
      have q87 := fun (q51 : Probe) (q52 : NSA.Obj.El q51.obj → NSA.Obj.El I) (q53 : Plot q52) => have q54 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q51 :); have q56 := (plot_proof (fun
        (q55 : NSA.Obj.El q51.obj) => qi3) :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q51) q54) (fun (q55 : NSA.Obj.El q51.obj) => qi3) q56 :); have q59 := (plot_proof (fun (q58 : NSA.Obj.El q51.obj) => q44) :);
        have q60 := (@Plot.app _ _ _ _ _ _ _ _ q57 (fun (q58 : NSA.Obj.El q51.obj) => q44) q59 :); have q62 := (plot_proof (fun (q61 : NSA.Obj.El q51.obj) => qi4) :); have q63 := (@Plot.app _ _ _ _ _ _ _ _ q60 (fun
        (q61 : NSA.Obj.El q51.obj) => qi4) q62 :); have q85 := (fun (q64 : Probe) (q65 : NSA.Obj.El (Arr q64.obj q51.obj)) (q66 : NSA.Obj.El q64.obj → NSA.Obj.El W) (q67 : Plot q66) => have q68 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) V q64 :); have q71 := (fun (q69 : NSA.Obj.El q64.obj) => @ipair._proof_1 I W (q52 (ieval q65 q69)) (q66 q69) :); have q72 := (Plot.app (@legal_ieval_const q64.obj q51.obj q65 q64) (plot_id q64) :);
        have q73 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q21 q22 q64) (Plot.app (Plot.asLegal q53 q64) q72) :); have q74 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q73 q67 :);
        have q75 := (@Plot.app _ _ _ _ _ _ _ _ (l q64) (fun i => ipair (q52 (ieval q65 i)) (q66 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q71 q74) :); have q76 := (Plot.app (Plot.app (@Flag.legal_d G kx C q64) q68) q75 :); have q80 := (fun
        (q77 : NSA.Obj.El q64.obj) => @HEquiv.eval._proof_1 q29 q29 q78 (ipair (q52 (ieval q65 q77)) (q66 q77)) :); have q81 := (@legal_auto _ _ _ q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 ≃ ρ.2) q34 q35 q78) q64 :); have q82 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => ipair (q52 (ieval q65 i)) (q66 i)) q81 (@Transfer.Prog.plot_read _ _ _ _ _ _ q71 q74) :);
        have q83 := (@Plot.app _ _ _ _ _ _ _ _ (l q64) (fun i => HEquiv.eval q78 (ipair (q52 (ieval q65 i)) (q66 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q80 q82) :); (Plot.app (@Scale.legal_pow G 2 q64) (Plot.app q76 q83) :) :);
        have q86 := (@plot_fun q51 (fun i => NSA.Obj.El W) (fun i x => Scale.R G) q4 q41 (fun i => instLawElInternalSpaceDyn W) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (ipair (q52 i) j)) (F
        (HEquiv.eval q78 (ipair (q52 i) j))) ^ 2 :) q85 :); (Plot.app q63 q86 :)
      have q88 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q41 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval q78
        (ipair i j))) ^ 2 :) q87
      have q89 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q47) (fun i => ravg fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval q78 (ipair i j))) ^ 2 :) q88
      have q90 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q118 := ieval (move c d e) (ipair (ipair (std true) (std false)) u)
      have q127 := fun (q91 : Probe) (q92 : NSA.Obj.El q91.obj → NSA.Obj.El I) (q93 : Plot q92) => have q94 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q91 :); have q96 := (plot_proof (fun
        (q95 : NSA.Obj.El q91.obj) => qi3) :); have q97 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q91) q94) (fun (q95 : NSA.Obj.El q91.obj) => qi3) q96 :); have q99 := (plot_proof (fun (q98 : NSA.Obj.El q91.obj) => q44) :);
        have q100 := (@Plot.app _ _ _ _ _ _ _ _ q97 (fun (q98 : NSA.Obj.El q91.obj) => q44) q99 :); have q102 := (plot_proof (fun (q101 : NSA.Obj.El q91.obj) => qi4) :); have q103 := (@Plot.app _ _ _ _ _ _ _ _ q100 (fun
        (q101 : NSA.Obj.El q91.obj) => qi4) q102 :); have q125 := (fun (q104 : Probe) (q105 : NSA.Obj.El (Arr q104.obj q91.obj)) (q106 : NSA.Obj.El q104.obj → NSA.Obj.El W) (q107 : Plot q106) => have q108 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) V q104 :); have q111 := (fun (q109 : NSA.Obj.El q104.obj) => @ipair._proof_1 I W (q92 (ieval q105 q109)) (q106 q109) :); have q112 := (Plot.app (@legal_ieval_const q104.obj q91.obj q105 q104)
        (plot_id q104) :); have q113 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q21 q22 q104) (Plot.app (Plot.asLegal q93 q104) q112) :); have q114 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q113 q107 :);
        have q115 := (@Plot.app _ _ _ _ _ _ _ _ (l q104) (fun i => ipair (q92 (ieval q105 i)) (q106 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q111 q114) :); have q116 := (Plot.app (Plot.app (@Flag.legal_d G kx C q104) q108) q115 :);
        have q120 := (fun (q117 : NSA.Obj.El q104.obj) => @HEquiv.eval._proof_1 q29 q29 q118 (ipair (q92 (ieval q105 q117)) (q106 q117)) :); have q121 := (@legal_auto _ _ _ q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 ≃ ρ.2) q34 q35 q118) q104 :); have q122 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => ipair (q92 (ieval q105 i)) (q106 i)) q121 (@Transfer.Prog.plot_read _ _ _ _ _ _ q111 q114) :);
        have q123 := (@Plot.app _ _ _ _ _ _ _ _ (l q104) (fun i => HEquiv.eval q118 (ipair (q92 (ieval q105 i)) (q106 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q120 q122) :); (Plot.app (@Scale.legal_pow G 2 q104)
        (Plot.app q116 q123) :) :); have q126 := (@plot_fun q91 (fun i => NSA.Obj.El W) (fun i x => Scale.R G) q4 q41 (fun i => instLawElInternalSpaceDyn W) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (ipair
        (q92 i) j)) (F (HEquiv.eval q118 (ipair (q92 i) j))) ^ 2 :) q125 :); (Plot.app q103 q126 :)
      have q128 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q41 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval q118
        (ipair i j))) ^ 2 :) q127
      have q129 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q47) (fun i => ravg fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval q118 (ipair i j))) ^ 2 :) q128
      let q157 := ieval (move c d e) (ipair (ipair (std true) (std true)) u)
      have q166 := fun (q130 : Probe) (q131 : NSA.Obj.El q130.obj → NSA.Obj.El I) (q132 : Plot q131) => have q133 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q130 :); have q135 := (plot_proof (fun
        (q134 : NSA.Obj.El q130.obj) => qi3) :); have q136 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q130) q133) (fun (q134 : NSA.Obj.El q130.obj) => qi3) q135 :); have q138 := (plot_proof (fun
        (q137 : NSA.Obj.El q130.obj) => q44) :); have q139 := (@Plot.app _ _ _ _ _ _ _ _ q136 (fun (q137 : NSA.Obj.El q130.obj) => q44) q138 :); have q141 := (plot_proof (fun (q140 : NSA.Obj.El q130.obj) => qi4) :);
        have q142 := (@Plot.app _ _ _ _ _ _ _ _ q139 (fun (q140 : NSA.Obj.El q130.obj) => qi4) q141 :); have q164 := (fun (q143 : Probe) (q144 : NSA.Obj.El (Arr q143.obj q130.obj)) (q145 : NSA.Obj.El q143.obj → NSA.Obj.El W)
        (q146 : Plot q145) => have q147 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q143 :); have q150 := (fun (q148 : NSA.Obj.El q143.obj) => @ipair._proof_1 I W (q131 (ieval q144 q148)) (q145 q148) :); have q151 := (Plot.app
        (@legal_ieval_const q143.obj q130.obj q144 q143) (plot_id q143) :); have q152 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q21 q22 q143) (Plot.app (Plot.asLegal q132 q143) q151) :);
        have q153 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q152 q146 :); have q154 := (@Plot.app _ _ _ _ _ _ _ _ (l q143) (fun i => ipair (q131 (ieval q144 i)) (q145 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q150 q153) :);
        have q155 := (Plot.app (Plot.app (@Flag.legal_d G kx C q143) q147) q154 :); have q159 := (fun (q156 : NSA.Obj.El q143.obj) => @HEquiv.eval._proof_1 q29 q29 q157 (ipair (q131 (ieval q144 q156)) (q145 q156)) :);
        have q160 := (@legal_auto _ _ _ q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q34 q35 q157) q143 :); have q161 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => ipair (q131
        (ieval q144 i)) (q145 i)) q160 (@Transfer.Prog.plot_read _ _ _ _ _ _ q150 q153) :); have q162 := (@Plot.app _ _ _ _ _ _ _ _ (l q143) (fun i => HEquiv.eval q157 (ipair (q131 (ieval q144 i)) (q145 i)))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q159 q161) :); (Plot.app (@Scale.legal_pow G 2 q143) (Plot.app q155 q162) :) :); have q165 := (@plot_fun q130 (fun i => NSA.Obj.El W) (fun i x => Scale.R G) q4 q41 (fun i =>
        instLawElInternalSpaceDyn W) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (ipair (q131 i) j)) (F (HEquiv.eval q157 (ipair (q131 i) j))) ^ 2 :) q164 :); (Plot.app q142 q165 :)
      have q167 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q41 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval q157
        (ipair i j))) ^ 2 :) q166
      have q168 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q47) (fun i => ravg fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval q157 (ipair i j))) ^ 2 :) q167
      have q169 := Sums.add _ (Sums.div _ 2 (Sums.add _ q50 q89)) (Sums.div _ 2 (Sums.add _ q129 q168))
      have q170 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      let q203 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W
      have q211 := fun (q171 : Probe) (q172 : NSA.Obj.El q171.obj → NSA.Obj.El I) (q173 : Plot q172) => have q174 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q171 :); have q176 := (plot_proof (fun
        (q175 : NSA.Obj.El q171.obj) => qi3) :); have q177 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q171) q174) (fun (q175 : NSA.Obj.El q171.obj) => qi3) q176 :); have q179 := (plot_proof (fun
        (q178 : NSA.Obj.El q171.obj) => q44) :); have q180 := (@Plot.app _ _ _ _ _ _ _ _ q177 (fun (q178 : NSA.Obj.El q171.obj) => q44) q179 :); have q182 := (plot_proof (fun (q181 : NSA.Obj.El q171.obj) => qi4) :);
        have q183 := (@Plot.app _ _ _ _ _ _ _ _ q180 (fun (q181 : NSA.Obj.El q171.obj) => qi4) q182 :); have q209 := (fun (q184 : Probe) (q185 : NSA.Obj.El (Arr q184.obj q171.obj)) (q186 : NSA.Obj.El q184.obj → NSA.Obj.El W)
        (q187 : Plot q186) => have q188 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q184 :); have q191 := (fun (q189 : NSA.Obj.El q184.obj) => @ipair._proof_1 I W (q172 (ieval q185 q189)) (q186 q189) :); have q192 := (Plot.app
        (@legal_ieval_const q184.obj q171.obj q185 q184) (plot_id q184) :); have q193 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q21 q22 q184) (Plot.app (Plot.asLegal q173 q184) q192) :);
        have q194 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q193 q187 :); have q195 := (@Plot.app _ _ _ _ _ _ _ _ (l q184) (fun i => ipair (q172 (ieval q185 i)) (q186 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q191 q194) :);
        have q196 := (Plot.app (Plot.app (@Flag.legal_d G kx C q184) q188) q195 :); have q199 := (fun (q197 : NSA.Obj.El q184.obj) => @ipair._proof_1 I W (q172 (ieval q185 q197)) (HEquiv.eval (ieval c u) (q186 q197)) :); have q202 := (fun
        (q200 : NSA.Obj.El q184.obj) => @HEquiv.eval._proof_1 W W (ieval c u) (q186 q200) :); have q204 := (@legal_auto _ _ _ q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv W W) q203
        (ieval c u)) q184 :); have q205 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q204 q187 :); have q206 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval c u) (q186 i)) q193
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q202 q205) :); have q207 := (@Plot.app _ _ _ _ _ _ _ _ (l q184) (fun i => ipair (q172 (ieval q185 i)) (HEquiv.eval (ieval c u) (q186 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q199 q206) :);
        (Plot.app (@Scale.legal_pow G 2 q184) (Plot.app q196 q207) :) :); have q210 := (@plot_fun q171 (fun i => NSA.Obj.El W) (fun i x => Scale.R G) q4 q41 (fun i => instLawElInternalSpaceDyn W) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F (ipair (q172 i) i_1)) (F (ipair (q172 i) (HEquiv.eval (ieval c u) i_1))) ^ 2 :) q209 :); (Plot.app q183 q210 :)
      have q212 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q41 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (F (ipair i i_1)) (F (ipair i (HEquiv.eval
        (ieval c u) i_1))) ^ 2 :) q211
      have q213 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q47) (fun i => ravg fun i_1 => Flag.d (F (ipair i i_1)) (F (ipair i (HEquiv.eval (ieval c u) i_1))) ^ 2 :) q212
      have q253 := fun (q214 : Probe) (q215 : NSA.Obj.El q214.obj → NSA.Obj.El I) (q216 : Plot q215) => have q217 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q214 :); have q219 := (plot_proof (fun
        (q218 : NSA.Obj.El q214.obj) => qi3) :); have q220 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q214) q217) (fun (q218 : NSA.Obj.El q214.obj) => qi3) q219 :); have q222 := (plot_proof (fun
        (q221 : NSA.Obj.El q214.obj) => q44) :); have q223 := (@Plot.app _ _ _ _ _ _ _ _ q220 (fun (q221 : NSA.Obj.El q214.obj) => q44) q222 :); have q225 := (plot_proof (fun (q224 : NSA.Obj.El q214.obj) => qi4) :);
        have q226 := (@Plot.app _ _ _ _ _ _ _ _ q223 (fun (q224 : NSA.Obj.El q214.obj) => qi4) q225 :); have q251 := (fun (q227 : Probe) (q228 : NSA.Obj.El (Arr q227.obj q214.obj)) (q229 : NSA.Obj.El q227.obj → NSA.Obj.El W)
        (q230 : Plot q229) => have q231 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q227 :); have q234 := (fun (q232 : NSA.Obj.El q227.obj) => @ipair._proof_1 I W (q215 (ieval q228 q232)) (q229 q232) :); have q235 := (Plot.app
        (@legal_ieval_const q227.obj q214.obj q228 q227) (plot_id q227) :); have q236 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q21 q22 q227) (Plot.app (Plot.asLegal q216 q227) q235) :);
        have q237 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q236 q230 :); have q238 := (@Plot.app _ _ _ _ _ _ _ _ (l q227) (fun i => ipair (q215 (ieval q228 i)) (q229 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q234 q237) :);
        have q239 := (Plot.app (Plot.app (@Flag.legal_d G kx C q227) q231) q238 :); have q242 := (fun (q240 : NSA.Obj.El q227.obj) => @ipair._proof_1 I W (q215 (ieval q228 q240)) (HEquiv.eval (ieval d u) (q229 q240)) :); have q245 := (fun
        (q243 : NSA.Obj.El q227.obj) => @HEquiv.eval._proof_1 W W (ieval d u) (q229 q243) :); have q246 := (@legal_auto _ _ _ q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv W W) q203
        (ieval d u)) q227 :); have q247 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q246 q230 :); have q248 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval d u) (q229 i)) q236
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q245 q247) :); have q249 := (@Plot.app _ _ _ _ _ _ _ _ (l q227) (fun i => ipair (q215 (ieval q228 i)) (HEquiv.eval (ieval d u) (q229 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q242 q248) :);
        (Plot.app (@Scale.legal_pow G 2 q227) (Plot.app q239 q249) :) :); have q252 := (@plot_fun q214 (fun i => NSA.Obj.El W) (fun i x => Scale.R G) q4 q41 (fun i => instLawElInternalSpaceDyn W) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F (ipair (q215 i) i_1)) (F (ipair (q215 i) (HEquiv.eval (ieval d u) i_1))) ^ 2 :) q251 :); (Plot.app q226 q252 :)
      have q254 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q41 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (F (ipair i i_1)) (F (ipair i (HEquiv.eval
        (ieval d u) i_1))) ^ 2 :) q253
      have q255 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q47) (fun i => ravg fun i_1 => Flag.d (F (ipair i i_1)) (F (ipair i (HEquiv.eval (ieval d u) i_1))) ^ 2 :) q254
      have q291 := fun (q256 : Probe) (q257 : NSA.Obj.El q256.obj → NSA.Obj.El I) (q258 : Plot q257) => have q259 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q256 :); have q261 := (plot_proof (fun
        (q260 : NSA.Obj.El q256.obj) => qi3) :); have q262 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q256) q259) (fun (q260 : NSA.Obj.El q256.obj) => qi3) q261 :); have q264 := (plot_proof (fun
        (q263 : NSA.Obj.El q256.obj) => q44) :); have q265 := (@Plot.app _ _ _ _ _ _ _ _ q262 (fun (q263 : NSA.Obj.El q256.obj) => q44) q264 :); have q267 := (plot_proof (fun (q266 : NSA.Obj.El q256.obj) => qi4) :);
        have q268 := (@Plot.app _ _ _ _ _ _ _ _ q265 (fun (q266 : NSA.Obj.El q256.obj) => qi4) q267 :); have q289 := (fun (q269 : Probe) (q270 : NSA.Obj.El (Arr q269.obj q256.obj)) (q271 : NSA.Obj.El q269.obj → NSA.Obj.El W)
        (q272 : Plot q271) => have q273 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q269 :); have q276 := (fun (q274 : NSA.Obj.El q269.obj) => @ipair._proof_1 I W (q257 (ieval q270 q274)) (q271 q274) :); have q277 := (Plot.app
        (@legal_ieval_const q269.obj q256.obj q270 q269) (plot_id q269) :); have q278 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q21 q22 q269) (Plot.app (Plot.asLegal q258 q269) q277) :);
        have q279 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q278 q272 :); have q280 := (@Plot.app _ _ _ _ _ _ _ _ (l q269) (fun i => ipair (q257 (ieval q270 i)) (q271 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q276 q279) :);
        have q281 := (Plot.app (Plot.app (@Flag.legal_d G kx C q269) q273) q280 :); have q284 := (fun (q282 : NSA.Obj.El q269.obj) => @HEquiv.eval._proof_1 q29 q29 e (ipair (q257 (ieval q270 q282)) (q271 q282)) :);
        have q285 := (@legal_auto _ _ _ q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q34 q35 e) q269 :); have q286 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => ipair (q257
        (ieval q270 i)) (q271 i)) q285 (@Transfer.Prog.plot_read _ _ _ _ _ _ q276 q279) :); have q287 := (@Plot.app _ _ _ _ _ _ _ _ (l q269) (fun i => HEquiv.eval e (ipair (q257 (ieval q270 i)) (q271 i)))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q284 q286) :); (Plot.app (@Scale.legal_pow G 2 q269) (Plot.app q281 q287) :) :); have q290 := (@plot_fun q256 (fun i => NSA.Obj.El W) (fun i x => Scale.R G) q4 q41 (fun i =>
        instLawElInternalSpaceDyn W) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (ipair (q257 i) j)) (F (HEquiv.eval e (ipair (q257 i) j))) ^ 2 :) q289 :); (Plot.app q268 q290 :)
      have q292 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q41 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval e
        (ipair i j))) ^ 2 :) q291
      have q293 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q47) (fun i => ravg fun j => Flag.d (F (ipair i j)) (F (HEquiv.eval e (ipair i j))) ^ 2 :) q292
      have q294 := Sums.add _ (Sums.add _ (Sums.mul_left _ 2 q213) q255) q293
      have q295 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q48 q49 _ (@instSupportSupp I q47)
      have q296 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.mul_left _ 4 (Sums.div _ 2 q169)) q294 True.intro q0)); intro i; 
                      (suffices q0 : ∀ (i_1 : NSA.Obj.El W), 4 * (((Flag.d (F (ipair i i_1)) (F (HEquiv.eval (ieval (move c d e) (ipair (ipair (std false) (std false)) u)) (ipair i i_1))) ^ 2 + Flag.d (F (ipair i i_1)) (F (HEquiv.eval
                         (ieval (move c d e) (ipair (ipair (std false) (std true)) u)) (ipair i i_1))) ^ 2) / 2 + (Flag.d (F (ipair i i_1)) (F (HEquiv.eval (ieval (move c d e) (ipair (ipair (std true) (std false)) u))
                         (ipair i i_1))) ^ 2 + Flag.d (F (ipair i i_1)) (F (HEquiv.eval (ieval (move c d e) (ipair (ipair (std true) (std true)) u)) (ipair i i_1))) ^ 2) / 2) / 2) = 2 * Flag.d ((fun w => F (ipair i w)) i_1) ((fun w => F
                         (ipair i w)) (HEquiv.eval (ieval c u) i_1)) ^ 2 + Flag.d ((fun w => F (ipair i w)) i_1) ((fun w => F (ipair i w)) (HEquiv.eval (ieval d u) i_1)) ^ 2 + Flag.d (F (ipair i i_1)) ((fun z => F (HEquiv.eval e z))
                         (ipair i i_1)) ^ 2 from (by
                          set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 qi2
                          let q4 : (Space.{1}) := internalSpace Dyn
                          have q8 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
                          let q9 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                            Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W) i
                          let q14 := ProdObj I W
                          let q15 := ieval (move c d e) (ipair (ipair (std false) (std false)) u)
                          have q18 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                          let q19 := HEquiv q14 q14
                          let q20 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q14) q14
                          have q25 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El W) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q7 := (fun (q6 : NSA.Obj.El q1.obj) =>
                            @ipair._proof_1 I W i (q2 q6) :); have q10 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q8 q9 q1) q3 :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ (l q1) (fun i_1 => ipair i (q2 i_1))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q7 q10) :); have q12 := (Plot.app (Plot.app (@Flag.legal_d G kx C q1) q5) q11 :); have q17 := (fun (q13 : NSA.Obj.El q1.obj) => @HEquiv.eval._proof_1 q14 q14 q15 (ipair i
                            (q2 q13)) :); have q21 := (@legal_auto _ _ _ q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q19 q20 q15) q1 :); have q22 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                            ρ.1.1.2) _ _ (fun i_1 => ipair i (q2 i_1)) q21 (@Transfer.Prog.plot_read _ _ _ _ _ _ q7 q10) :); have q23 := (@Plot.app _ _ _ _ _ _ _ _ (l q1) (fun i_1 => HEquiv.eval q15 (ipair i (q2 i_1)))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q22) :); (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q12 q23) :)
                          let q26 := Space.witness q4
                          have q27 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (ipair i i_1)) (F (HEquiv.eval q15
                            (ipair i i_1))) ^ 2 :) q25
                          have q28 := @instHFiniteOfTestable _ qi1
                          let q29 := HDist.measure (HDist.unif W)
                          have q30 := @HMeasure.slim_of_testable _ q29 qi1
                          have q31 := @instModMassMeasure W G (HDist.unif W)
                          have q32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q29) (fun i_1 => Flag.d (F (ipair i i_1)) (F (HEquiv.eval q15 (ipair i i_1))) ^ 2 :) q27
                          let q43 := ieval (move c d e) (ipair (ipair (std false) (std true)) u)
                          have q50 := fun (q33 : Probe) (q34 : NSA.Obj.El q33.obj → NSA.Obj.El W) (q35 : Plot q34) => have q36 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q33 :); have q38 := (fun (q37 : NSA.Obj.El q33.obj) =>
                            @ipair._proof_1 I W i (q34 q37) :); have q39 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q8 q9 q33) q35 :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ (l q33) (fun i_1 => ipair i (q34 i_1))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q39) :); have q41 := (Plot.app (Plot.app (@Flag.legal_d G kx C q33) q36) q40 :); have q45 := (fun (q42 : NSA.Obj.El q33.obj) => @HEquiv.eval._proof_1 q14 q14 q43 (ipair i
                            (q34 q42)) :); have q46 := (@legal_auto _ _ _ q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q19 q20 q43) q33 :); have q47 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                            ρ.1.1.2) _ _ (fun i_1 => ipair i (q34 i_1)) q46 (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q39) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ (l q33) (fun i_1 => HEquiv.eval q43 (ipair i (q34 i_1)))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q45 q47) :); (Plot.app (@Scale.legal_pow G 2 q33) (Plot.app q41 q48) :)
                          have q51 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (ipair i i_1)) (F (HEquiv.eval q43
                            (ipair i i_1))) ^ 2 :) q50
                          have q52 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q29) (fun i_1 => Flag.d (F (ipair i i_1)) (F (HEquiv.eval q43 (ipair i i_1))) ^ 2 :) q51
                          have q53 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q64 := ieval (move c d e) (ipair (ipair (std true) (std false)) u)
                          have q71 := fun (q54 : Probe) (q55 : NSA.Obj.El q54.obj → NSA.Obj.El W) (q56 : Plot q55) => have q57 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q54 :); have q59 := (fun (q58 : NSA.Obj.El q54.obj) =>
                            @ipair._proof_1 I W i (q55 q58) :); have q60 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q8 q9 q54) q56 :); have q61 := (@Plot.app _ _ _ _ _ _ _ _ (l q54) (fun i_1 => ipair i (q55 i_1))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 q60) :); have q62 := (Plot.app (Plot.app (@Flag.legal_d G kx C q54) q57) q61 :); have q66 := (fun (q63 : NSA.Obj.El q54.obj) => @HEquiv.eval._proof_1 q14 q14 q64 (ipair i
                            (q55 q63)) :); have q67 := (@legal_auto _ _ _ q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q19 q20 q64) q54 :); have q68 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                            ρ.1.1.2) _ _ (fun i_1 => ipair i (q55 i_1)) q67 (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 q60) :); have q69 := (@Plot.app _ _ _ _ _ _ _ _ (l q54) (fun i_1 => HEquiv.eval q64 (ipair i (q55 i_1)))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q66 q68) :); (Plot.app (@Scale.legal_pow G 2 q54) (Plot.app q62 q69) :)
                          have q72 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (ipair i i_1)) (F (HEquiv.eval q64
                            (ipair i i_1))) ^ 2 :) q71
                          have q73 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q29) (fun i_1 => Flag.d (F (ipair i i_1)) (F (HEquiv.eval q64 (ipair i i_1))) ^ 2 :) q72
                          let q84 := ieval (move c d e) (ipair (ipair (std true) (std true)) u)
                          have q91 := fun (q74 : Probe) (q75 : NSA.Obj.El q74.obj → NSA.Obj.El W) (q76 : Plot q75) => have q77 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q74 :); have q79 := (fun (q78 : NSA.Obj.El q74.obj) =>
                            @ipair._proof_1 I W i (q75 q78) :); have q80 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q8 q9 q74) q76 :); have q81 := (@Plot.app _ _ _ _ _ _ _ _ (l q74) (fun i_1 => ipair i (q75 i_1))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q80) :); have q82 := (Plot.app (Plot.app (@Flag.legal_d G kx C q74) q77) q81 :); have q86 := (fun (q83 : NSA.Obj.El q74.obj) => @HEquiv.eval._proof_1 q14 q14 q84 (ipair i
                            (q75 q83)) :); have q87 := (@legal_auto _ _ _ q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q19 q20 q84) q74 :); have q88 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                            ρ.1.1.2) _ _ (fun i_1 => ipair i (q75 i_1)) q87 (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q80) :); have q89 := (@Plot.app _ _ _ _ _ _ _ _ (l q74) (fun i_1 => HEquiv.eval q84 (ipair i (q75 i_1)))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q86 q88) :); (Plot.app (@Scale.legal_pow G 2 q74) (Plot.app q82 q89) :)
                          have q92 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (ipair i i_1)) (F (HEquiv.eval q84
                            (ipair i i_1))) ^ 2 :) q91
                          have q93 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q29) (fun i_1 => Flag.d (F (ipair i i_1)) (F (HEquiv.eval q84 (ipair i i_1))) ^ 2 :) q92
                          have q94 := Sums.add _ (Sums.div _ 2 (Sums.add _ q32 q52)) (Sums.div _ 2 (Sums.add _ q73 q93))
                          have q95 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                          let q110 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W
                          have q116 := fun (q96 : Probe) (q97 : NSA.Obj.El q96.obj → NSA.Obj.El W) (q98 : Plot q97) => have q99 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q96 :); have q101 := (fun (q100 : NSA.Obj.El q96.obj) =>
                            @ipair._proof_1 I W i (q97 q100) :); have q102 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q8 q9 q96) q98 :); have q103 := (@Plot.app _ _ _ _ _ _ _ _ (l q96) (fun i_1 => ipair i (q97 i_1))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q101 q102) :); have q104 := (Plot.app (Plot.app (@Flag.legal_d G kx C q96) q99) q103 :); have q107 := (fun (q105 : NSA.Obj.El q96.obj) => @ipair._proof_1 I W i (HEquiv.eval
                            (ieval c u) (q97 q105)) :); have q109 := (fun (q108 : NSA.Obj.El q96.obj) => @HEquiv.eval._proof_1 W W (ieval c u) (q97 q108) :); have q111 := (@legal_auto _ _ _ q18 (Transfer.Prog.push
                            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv W W) q110 (ieval c u)) q96 :); have q112 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q111 q98 :);
                            have q113 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval c u) (q97 i)) (@legal_auto _ _ _ q8 q9 q96) (@Transfer.Prog.plot_read _ _ _ _ _ _ q109 q112) :);
                            have q114 := (@Plot.app _ _ _ _ _ _ _ _ (l q96) (fun i_1 => ipair i (HEquiv.eval (ieval c u) (q97 i_1))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q107 q113) :);
                            (Plot.app (@Scale.legal_pow G 2 q96) (Plot.app q104 q114) :)
                          have q117 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (ipair i i_1)) (F (ipair i (HEquiv.eval
                            (ieval c u) i_1))) ^ 2 :) q116
                          have q118 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q29) (fun i_1 => Flag.d (F (ipair i i_1)) (F (ipair i (HEquiv.eval (ieval c u) i_1))) ^ 2 :) q117
                          have q139 := fun (q119 : Probe) (q120 : NSA.Obj.El q119.obj → NSA.Obj.El W) (q121 : Plot q120) => have q122 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q119 :); have q124 := (fun
                            (q123 : NSA.Obj.El q119.obj) => @ipair._proof_1 I W i (q120 q123) :); have q125 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q8 q9 q119) q121 :); have q126 := (@Plot.app _ _ _ _ _ _ _ _
                            (l q119) (fun i_1 => ipair i (q120 i_1)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q124 q125) :); have q127 := (Plot.app (Plot.app (@Flag.legal_d G kx C q119) q122) q126 :); have q130 := (fun
                            (q128 : NSA.Obj.El q119.obj) => @ipair._proof_1 I W i (HEquiv.eval (ieval d u) (q120 q128)) :); have q133 := (fun (q131 : NSA.Obj.El q119.obj) => @HEquiv.eval._proof_1 W W (ieval d u) (q120 q131) :);
                            have q134 := (@legal_auto _ _ _ q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv W W) q110 (ieval d u)) q119 :); have q135 := (Transfer.Prog.plot_push _ (fun ρ =>
                            ρ.1.1.2) q134 q121 :); have q136 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval d u) (q120 i)) (@legal_auto _ _ _ q8 q9 q119)
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q133 q135) :); have q137 := (@Plot.app _ _ _ _ _ _ _ _ (l q119) (fun i_1 => ipair i (HEquiv.eval (ieval d u) (q120 i_1))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q130 q136) :);
                            (Plot.app (@Scale.legal_pow G 2 q119) (Plot.app q127 q137) :)
                          have q140 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (ipair i i_1)) (F (ipair i (HEquiv.eval
                            (ieval d u) i_1))) ^ 2 :) q139
                          have q141 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q29) (fun i_1 => Flag.d (F (ipair i i_1)) (F (ipair i (HEquiv.eval (ieval d u) i_1))) ^ 2 :) q140
                          have q158 := fun (q142 : Probe) (q143 : NSA.Obj.El q142.obj → NSA.Obj.El W) (q144 : Plot q143) => have q145 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q142 :); have q147 := (fun
                            (q146 : NSA.Obj.El q142.obj) => @ipair._proof_1 I W i (q143 q146) :); have q148 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q8 q9 q142) q144 :); have q149 := (@Plot.app _ _ _ _ _ _ _ _
                            (l q142) (fun i_1 => ipair i (q143 i_1)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q147 q148) :); have q150 := (Plot.app (Plot.app (@Flag.legal_d G kx C q142) q145) q149 :); have q153 := (fun
                            (q151 : NSA.Obj.El q142.obj) => @HEquiv.eval._proof_1 q14 q14 e (ipair i (q143 q151)) :); have q154 := (@legal_auto _ _ _ q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                            ρ.1.2 ≃ ρ.2) q19 q20 e) q142 :); have q155 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i_1 => ipair i (q143 i_1)) q154 (@Transfer.Prog.plot_read _ _ _ _ _ _ q147 q148) :);
                            have q156 := (@Plot.app _ _ _ _ _ _ _ _ (l q142) (fun i_1 => HEquiv.eval e (ipair i (q143 i_1))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q153 q155) :); (Plot.app (@Scale.legal_pow G 2 q142) (Plot.app q150 q156) :)
                          have q159 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (ipair i i_1)) (F (HEquiv.eval e
                            (ipair i i_1))) ^ 2 :) q158
                          have q160 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q29) (fun i_1 => Flag.d (F (ipair i i_1)) (F (HEquiv.eval e (ipair i i_1))) ^ 2 :) q159
                          have q161 := Sums.add _ (Sums.add _ (Sums.mul_left _ 2 q118) q141) q160
                          have q162 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q30 q31 _ (@instSupportSupp W q29)
                          have q163 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.mul_left _ 4 (Sums.div _ 2 q94)) q161 True.intro q0)); intro w
  have h0 (b) : move c d e (ipair (ipair (std false) b) u) (ipair i w) = ipair i
    (c u w) := by (suffices q0 : ∀ {x20 : Type}, ∀ {x21 : Type}, ∀ (x22 : x21 → x21 ≃ x21), ∀ (x23 : x21 → x21 ≃ x21), ∀ (x24 : x20 × x21 ≃ x20 × x21), ∀ (x25 : Bool), ∀ (x26 : x21), ∀ (x27 : x20), ∀ (x28 : x21), @Eq (x20 × x21)
                     (@DFunLike.coe (x20 × x21 ≃ x20 × x21) (x20 × x21) (fun x => x20 × x21) _ (Std.move x22 x23 x24 ((false, x25), x26)) (x27, x28)) (x27, DFunLike.coe (x22 x26) x28) from (by
                                                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                                                   let q4 := GermKit.U.standard Type
                                                                                                   let q15 := Net W W
                                                                                                   let q25 := ProdObj I W
                                                                                                   let q32 := HPerm q25
                                                                                                   let q45 := ProdObj Bit Bit
                                                                                                   let q46 := ipair (ipair (std false) b) u
                                                                                                   let q47 := ieval (move c d e) q46
                                                                                                   have q117 := fun (q62 : ShelfModel.Stage) => have q115 := (fun (q63 : ShelfModel.Sample → Type) (q64 : Rep q62 W q63) =>
                                                                                                     have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ q63 (@Transfer.Prog.models_empty q62) q64 :);
                                                                                                     have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ q63 q65 q64 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                     ρ.1.2 ≃ ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm W) _ (fun i => q63 i ≃ q63 i) q65 q67 :);
                                                                                                     have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :); have q114 := (fun (q70 : Reidx q62)
                                                                                                     (q71 : (i : ShelfModel.Sample) → q63 (q70.run i) → q63 (q70.run i) ≃ q63 (q70.run i)) (q72 : Rep q70.stage c q71) =>
                                                                                                     have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q63 (q70.run i)) (@Transfer.Prog.models_empty q70.stage)
                                                                                                     (Rep.reidx q64 q70) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm W) _ (fun i => q63 (q70.run i) ≃ q63
                                                                                                     (q70.run i)) q73 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ W _ _ q73 (Rep.reidx q64 q70))) :);
                                                                                                     have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q113 := (fun (q76 : Reidx q70.stage)
                                                                                                     (q77 : (i : ShelfModel.Sample) → q63 (q70.run (q76.run i)) → q63 (q70.run (q76.run i)) ≃ q63 (q70.run (q76.run i)))
                                                                                                     (q78 : Rep q76.stage d q77) => have q111 := (fun (q79 : ShelfModel.Sample → Type) (q80 : Rep q76.stage I q79) =>
                                                                                                     have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q79 (@Transfer.Prog.models_empty q76.stage) q80 :);
                                                                                                     have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q63 (q70.run (q76.run i))) q81 (Rep.reidx
                                                                                                     (Rep.reidx q64 q70) q76) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q82 :);
                                                                                                     have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q79 i × q63 (q70.run (q76.run i)))
                                                                                                     (@Transfer.Prog.models_empty q76.stage) q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q79 i × q63
                                                                                                     (q70.run (q76.run i))) q84 q83 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q85 :); have q110 := (fun
                                                                                                     (q87 : Reidx q76.stage) (q88 : (i : ShelfModel.Sample) → q79 (q87.run i) × q63 (q70.run (q76.run (q87.run i))) ≃ q79 (q87.run i) × q63
                                                                                                     (q70.run (q76.run (q87.run i)))) (q89 : Rep q87.stage e q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i =>
                                                                                                     q79 (q87.run i)) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx q80 q87) :); have q91 := (Rep.reidx (Rep.reidx
                                                                                                     (Rep.reidx q64 q70) q76) q87 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q63 (q70.run (q76.run
                                                                                                     (q87.run i)))) q90 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.2 ≃ ρ.2) q15 _ c _ (fun i => q71 (q76.run
                                                                                                     (q87.run i))) q92 (Rep.reidx (@Rep.reidx _ q15 _ c q71 q72 q76) q87) :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                     ρ.1.2 → ρ.1.2 ≃ ρ.1.2) q15 _ d _ (fun i => q77 (q87.run i)) q93 (@Rep.reidx _ q15 _ d q77 q78 q87) :);
                                                                                                     have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2) q32 _ e _ q88 q94 q89 :);
                                                                                                     have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q87.stage)
                                                                                                     (@Transfer.tr_std q87.stage Type Bool) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q96
                                                                                                     (@Transfer.tr_std q87.stage Type Bool) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q97 :);
                                                                                                     have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q45 _ (fun i => Bool × Bool) (@Transfer.Prog.models_empty q87.stage) q98 :);
                                                                                                     have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q63 (q70.run (q76.run (q87.run i)))) q99 q91 :);
                                                                                                     have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                     Type) q4 _ (Ticket W) _ (fun i => (Bool × Bool) × q63 (q70.run (q76.run (q87.run i)))) (@Transfer.Prog.models_empty q87.stage) q101 :);
                                                                                                     have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q79 (q87.run i) × q63 (q70.run (q76.run (q87.run i))))
                                                                                                     (@Transfer.Prog.models_empty q87.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q92) :); have q104 := (Transfer.Prog.rep_readType _
                                                                                                     (fun ρ => ρ.1.2 × ρ.2) _ _ q92 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q79 (q87.run i) × q63
                                                                                                     (q70.run (q76.run (q87.run i)))) q103 q104 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q105 :);
                                                                                                     have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q79 (q87.run i) × q63 (q70.run (q76.run (q87.run i))) ≃ q79
                                                                                                     (q87.run i) × q63 (q70.run (q76.run (q87.run i)))) q102 q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                     ρ.1.2 → ρ.2) _ _ q107 :); have q109 := (@Transfer.Prog.fits q87.stage
                                                                                                     ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.2 ≃ ρ.2)) × (ρ.1.2 → ρ.1.2 ≃ ρ.1.2)) × (ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2))
                                                                                                     (fun ρ => (Bool × Bool) × ρ.1.1.1.2 → Equiv.Perm (ρ.1.1.1.1.2 × ρ.1.1.1.2)) (fun ρ => Std.move ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                                     ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.2 ≃ ρ.2)) × (ρ.1.2 → ρ.1.2 ≃ ρ.1.2)) (fun ρ =>
                                                                                                     ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2) q32 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.2 ≃ ρ.2))
                                                                                                     (fun ρ => ρ.1.2 → ρ.1.2 ≃ ρ.1.2) q15 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.2 ≃ ρ.2) q15
                                                                                                     (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                                     Type) q4 Transfer.Prog.empty I) W) c) d) e) (Net q25 (Ticket W)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q79 (q87.run i)⟩, q63 (q70.run (q76.run
                                                                                                     (q87.run i)))⟩, q71 (q76.run (q87.run i))⟩, q77 (q87.run i)⟩, q88 i⟩) q95 q108 :); (Transfer.doneBase q87.stage _ q109 :) :);
                                                                                                     (Transfer.discharge _ _ q32 _ _ q86 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76.stage (Type 1) Type) q111 :) :);
                                                                                                     (Transfer.discharge _ _ q15 _ _ q75 q113 :) :); (Transfer.discharge _ _ q15 _ _ q69 q114 :) :);
                                                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type 1) Type) q115 :)
                                                                                                   have q140 := @ipair._proof_1 I W i (HEquiv.eval (ieval c u) w)
                                                                                                   have q174 := fun (q1 : ShelfModel.Stage) => have q172 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q170 := (fun
                                                                                                     (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 W q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ q5
                                                                                                     (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ q5 q7 q6 :);
                                                                                                     have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                                                                                     (HPerm W) _ (fun i => q5 i ≃ q5 i) q7 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q169 := (fun
                                                                                                     (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q5 (q12.run i) → q5 (q12.run i) ≃ q5 (q12.run i)) (q14 : Rep q12.stage c q13) =>
                                                                                                     have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q5 (q12.run i)) (@Transfer.Prog.models_empty q12.stage)
                                                                                                     (Rep.reidx q6 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm W) _ (fun i => q5 (q12.run i) ≃ q5
                                                                                                     (q12.run i)) q16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ W _ _ q16 (Rep.reidx q6 q12))) :);
                                                                                                     have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q168 := (fun (q19 : Reidx q12.stage)
                                                                                                     (q20 : (i : ShelfModel.Sample) → q5 (q12.run (q19.run i)) → q5 (q12.run (q19.run i)) ≃ q5 (q12.run (q19.run i)))
                                                                                                     (q21 : Rep q19.stage d q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run (q19.run i)))
                                                                                                     (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q12) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                     Type) q4 _ W _ (fun i => q5 (q12.run (q19.run i))) q22 (Rep.reidx (Rep.reidx q6 q12) q19) :); have q24 := (Transfer.Prog.rep_readType _
                                                                                                     (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2 (q12.run
                                                                                                     (q19.run i)) × q5 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                     Type) q4 _ q25 _ (fun i => q2 (q12.run (q19.run i)) × q5 (q12.run (q19.run i))) q26 q24 :); have q28 := (Transfer.Prog.rep_readType _
                                                                                                     (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q27 :); have q167 := (fun (q29 : Reidx q19.stage) (q30 : (i : ShelfModel.Sample) → q2 (q12.run (q19.run
                                                                                                     (q29.run i))) × q5 (q12.run (q19.run (q29.run i))) ≃ q2 (q12.run (q19.run (q29.run i))) × q5 (q12.run (q19.run (q29.run i))))
                                                                                                     (q31 : Rep q29.stage e q30) => have q165 := (fun (q33 : ShelfModel.Sample → Bool) (q34 : Rep q29.stage b q33) => have q163 := (fun
                                                                                                     (q35 : Reidx q29.stage) (q36 : (i : ShelfModel.Sample) → q5 (q12.run (q19.run (q29.run (q35.run i))))) (q37 : Rep q35.stage u q36) =>
                                                                                                     have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q19) q29) q35 :); have q162 := (fun (q39 : Reidx q35.stage)
                                                                                                     (q40 : (i : ShelfModel.Sample) → q2 (q12.run (q19.run (q29.run (q35.run (q39.run i)))))) (q41 : Rep q39.stage i q40) =>
                                                                                                     have q118 := (Rep.reidx (@Rep.reidx _ q15 _ c _ (@Rep.reidx _ q15 _ c _ (@Rep.reidx _ q15 _ c q13 q14 q19) q29) q35) q39 :);
                                                                                                     have q160 := (fun (q42 : Reidx q39.stage) (q43 : (i : ShelfModel.Sample) → q5 (q12.run (q19.run (q29.run (q35.run (q39.run
                                                                                                     (q42.run i))))))) (q44 : Rep q42.stage w q43) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run
                                                                                                     (q19.run (q29.run (q35.run (q39.run (q42.run i))))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q4 _ I _
                                                                                                     (@Rep.reidx _ q4 _ I _ q38 q39) q42) :); have q49 := (Rep.reidx (@Rep.reidx _ q4 _ W _ (@Rep.reidx _ q4 _ W _ (Rep.reidx (Rep.reidx
                                                                                                     (Rep.reidx q6 q12) q19) q29) q35) q39) q42 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q5 (q12.run
                                                                                                     (q19.run (q29.run (q35.run (q39.run (q42.run i))))))) q48 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                     ρ.1.2 × ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2 (q12.run (q19.run (q29.run
                                                                                                     (q35.run (q39.run (q42.run i)))))) × q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i)))))))
                                                                                                     (@Transfer.Prog.models_empty q42.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2 (q12.run
                                                                                                     (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) × q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i))))))) q52 q51 :);
                                                                                                     have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q42.stage)
                                                                                                     (@Transfer.tr_std q42.stage Type Bool) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q54
                                                                                                     (@Transfer.tr_std q42.stage Type Bool) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q55 :);
                                                                                                     have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q45 _ (fun i => Bool × Bool) (@Transfer.Prog.models_empty q42.stage) q56 :);
                                                                                                     have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q5 (q12.run (q19.run (q29.run (q35.run (q39.run
                                                                                                     (q42.run i))))))) q57 q49 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :);
                                                                                                     have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket W) _ (fun i => (Bool × Bool) × q5 (q12.run (q19.run (q29.run (q35.run
                                                                                                     (q39.run (q42.run i))))))) (@Transfer.Prog.models_empty q42.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                     Type) q4 _ q32 _ (fun i => q2 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) × q5 (q12.run (q19.run (q29.run (q35.run
                                                                                                     (q39.run (q42.run i)))))) ≃ q2 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) × q5 (q12.run (q19.run (q29.run (q35.run
                                                                                                     (q39.run (q42.run i))))))) q60 (@Transfer.Prog.rep_readType _ _ _ _ _ q53) :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                     ρ.2 → ρ.2 ≃ ρ.2) q15 _ c _ (fun i => q13 (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) q50 (Rep.reidx q118 q42) :);
                                                                                                     have q120 := (Rep.reidx (@Rep.reidx _ q15 _ d _ (@Rep.reidx _ q15 _ d _ (@Rep.reidx _ q15 _ d q20 q21 q29) q35) q39) q42 :);
                                                                                                     have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.2 ≃ ρ.1.2) q15 _ d _ (fun i => q20 (q29.run (q35.run (q39.run
                                                                                                     (q42.run i))))) q119 q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2) q32 _ e _
                                                                                                     (fun i => q30 (q35.run (q39.run (q42.run i)))) q121 (@Rep.reidx _ q32 _ e _ (@Rep.reidx _ q32 _ e _
                                                                                                     (@Rep.reidx _ q32 _ e q30 q31 q35) q39) q42) :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q117) _ q122 :);
                                                                                                     have q124 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Ticket W) q32)
                                                                                                     (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty
                                                                                                     (Ticket W)) q32) (move c d e) (fun i => ⟨⟨PUnit.unit, (Bool × Bool) × q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i))))))⟩, q2
                                                                                                     (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) × q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) ≃ q2
                                                                                                     (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) × q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i))))))⟩)
                                                                                                     (fun i => Std.move (q13 (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) (q20 (q29.run (q35.run (q39.run (q42.run i))))) (q30 (q35.run
                                                                                                     (q39.run (q42.run i))))) q61 q123 :); have q125 := (Rep.reidx (Rep.reidx (Rep.reidx q34 q35) q39) q42 :);
                                                                                                     have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Bit _ (std false) _ (fun i => false) q55
                                                                                                     (@Transfer.tr_std q42.stage Bool false) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Bit _ b _ (fun i => q33 (q35.run
                                                                                                     (q39.run (q42.run i)))) q126 q125 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Bit Bit (std false) b) _ q127 :);
                                                                                                     have q129 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q45 (Transfer.Prog.push
                                                                                                     ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q45) W) (ipair
                                                                                                     (std false) b) (fun i => ⟨⟨PUnit.unit, Bool × Bool⟩, q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i))))))⟩) (fun i =>
                                                                                                     (false, q33 (q35.run (q39.run (q42.run i))))) q58 q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) W _ u _ (fun i => q36
                                                                                                     (q39.run (q42.run i))) q129 (@Rep.reidx _ W _ u _ (@Rep.reidx _ W _ u q36 q37 q39) q42) :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                     (@ipair._proof_1 q45 W (ipair (std false) b) u) _ q130 :); have q132 := (@Transfer.Prog.models_push q42.stage
                                                                                                     ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Ticket W) (Transfer.Prog.push
                                                                                                     ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Ticket W) q32) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                                                     Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Ticket W)) q32) (move c d e)) q46 (fun i =>
                                                                                                     ⟨⟨⟨PUnit.unit, (Bool × Bool) × q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i))))))⟩, q2 (q12.run (q19.run (q29.run (q35.run
                                                                                                     (q39.run (q42.run i)))))) × q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) ≃ q2 (q12.run (q19.run (q29.run (q35.run
                                                                                                     (q39.run (q42.run i)))))) × q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i))))))⟩, Std.move (q13 (q19.run (q29.run (q35.run
                                                                                                     (q39.run (q42.run i)))))) (q20 (q29.run (q35.run (q39.run (q42.run i))))) (q30 (q35.run (q39.run (q42.run i))))⟩) (fun i => ((false, q33
                                                                                                     (q35.run (q39.run (q42.run i)))), q36 (q39.run (q42.run i)))) q124 q131 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
                                                                                                     (Ticket W) q32 (move c d e) q46) _ q132 :); have q134 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                                                     (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q25 q25) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q25) q25) q47 (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q19.run (q29.run
                                                                                                     (q35.run (q39.run (q42.run i)))))) × q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i))))))⟩, q2 (q12.run (q19.run (q29.run
                                                                                                     (q35.run (q39.run (q42.run i)))))) × q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i))))))⟩) (fun i => Std.move (q13 (q19.run
                                                                                                     (q29.run (q35.run (q39.run (q42.run i)))))) (q20 (q29.run (q35.run (q39.run (q42.run i))))) (q30 (q35.run (q39.run (q42.run i))))
                                                                                                     ((false, q33 (q35.run (q39.run (q42.run i)))), q36 (q39.run (q42.run i)))) q53 q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                     ρ.1.2) I _ i _ (fun i => q40 (q42.run i)) q50 (@Rep.reidx _ I _ i q40 q41 q42) :); have q136 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                     ρ.1.2) W _ w _ q43 q135 q44 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I W i w) _ q136 :);
                                                                                                     have q138 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q25
                                                                                                     (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q25 q25) (Transfer.Prog.push
                                                                                                     ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q25) q25) q47) (ipair i w)
                                                                                                     (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) × q5 (q12.run (q19.run (q29.run (q35.run (q39.run
                                                                                                     (q42.run i))))))⟩, q2 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) × q5 (q12.run (q19.run (q29.run (q35.run (q39.run
                                                                                                     (q42.run i))))))⟩, Std.move (q13 (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) (q20 (q29.run (q35.run (q39.run (q42.run i))))) (q30
                                                                                                     (q35.run (q39.run (q42.run i)))) ((false, q33 (q35.run (q39.run (q42.run i)))), q36 (q39.run (q42.run i)))⟩) (fun i => (q40
                                                                                                     (q42.run i), q43 i)) q134 q137 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q25 q25 q47
                                                                                                     (ipair i w)) _ q138 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q5 (q12.run (q19.run (q29.run (q35.run
                                                                                                     (q39.run (q42.run i))))))) (@Transfer.Prog.models_empty q42.stage) q49 :); have q142 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                     Type) q4 _ W _ (fun i => q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i))))))) q141 q49 :);
                                                                                                     have q143 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                     Type) q4 _ (HPerm W) _ (fun i => q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) ≃ q5 (q12.run (q19.run (q29.run (q35.run
                                                                                                     (q39.run (q42.run i))))))) q141 q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr W (HPerm W)) _ c _ (fun i =>
                                                                                                     q13 (q19.run (q29.run (q35.run (q39.run (q42.run i)))))) q144 (Rep.reidx q118 q42) :); have q146 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                     ρ.1.1.2) W _ u _ (fun i => q36 (q39.run (q42.run i))) q145 (@Rep.reidx _ W _ u _ (@Rep.reidx _ W _ u q36 q37 q39) q42) :);
                                                                                                     have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 W (HPerm W) c u) _ q146 :);
                                                                                                     have q148 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv W W)
                                                                                                     (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty W) W)
                                                                                                     (ieval c u) (fun i => ⟨⟨PUnit.unit, q5 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i))))))⟩, q5 (q12.run (q19.run (q29.run
                                                                                                     (q35.run (q39.run (q42.run i))))))⟩) (fun i => q13 (q19.run (q29.run (q35.run (q39.run (q42.run i))))) (q36 (q39.run
                                                                                                     (q42.run i)))) q142 q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) W _ w _ q43 q148 q44 :);
                                                                                                     have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 W W (ieval c u) w) _ q149 :);
                                                                                                     have q151 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) W
                                                                                                     (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                                                     Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) W) i) (HEquiv.eval (ieval c u) w) (fun i =>
                                                                                                     ⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run (q29.run (q35.run (q39.run (q42.run i))))))⟩, q5 (q12.run (q19.run (q29.run (q35.run (q39.run
                                                                                                     (q42.run i))))))⟩, q40 (q42.run i)⟩) (fun i => DFunLike.coe (q13 (q19.run (q29.run (q35.run (q39.run (q42.run i))))) (q36 (q39.run
                                                                                                     (q42.run i)))) (q43 i)) q135 q150 :); have q152 := (Transfer.tr_eq _ _ (HEquiv.eval q47 (ipair i w)) (ipair i (HEquiv.eval
                                                                                                     (ieval c u) w)) _ _ q139 (Transfer.Prog.rep_read _ _ _ _ _ q140 _ q151) :);
                                                                                                     have q158 : (∀ (q153 : ShelfModel.Sample), DFunLike.coe (Std.move (q13 (q19.run (q29.run (q35.run (q39.run (q42.run q153)))))) (q20
                                                                                                       (q29.run (q35.run (q39.run (q42.run q153))))) (q30 (q35.run (q39.run (q42.run q153)))) ((false, q33 (q35.run (q39.run
                                                                                                       (q42.run q153)))), q36 (q39.run (q42.run q153)))) (q40 (q42.run q153), q43 q153) = (q40 (q42.run q153), DFunLike.coe (q13 (q19.run
                                                                                                       (q29.run (q35.run (q39.run (q42.run q153))))) (q36 (q39.run (q42.run q153)))) (q43 q153))) := (fun (q153 : ShelfModel.Sample) =>
                                                                                                     let q154 := (q35.run (q39.run (q42.run q153)) :); let q155 := (q19.run (q29.run q154) :); let q156 := (q12.run q155 :); (@q0 (q2 q156)
                                                                                                     (q5 q156) (q13 q155) (q20 (q29.run q154)) (q30 q154) (q33 q154) (q36 (q39.run (q42.run q153))) (q40 (q42.run q153)) (q43 q153) :) :);
                                                                                                     (Transfer.doneBase q42.stage _ (Transfer.finish _ _ q152 q158) :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ W _
                                                                                                     (@Rep.reidx _ q4 _ W _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q19) q29) q35) q39) q160 :) :);
                                                                                                     (Transfer.discharge _ _ _ _ _ q38 q162 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q19) q29) q163 :) :);
                                                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29.stage Type Bool) q165 :) :); (Transfer.discharge _ _ q32 _ _ q28 q167 :) :);
                                                                                                     (Transfer.discharge _ _ q15 _ _ q18 q168 :) :); (Transfer.discharge _ _ q15 _ _ q11 q169 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                                     (@Transfer.tr_std q1 (Type 1) Type) q170 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q172 :)
                                                                                                   exact Transfer.doneClose _ _ q174); rename_i qc3 qc2 qc1 qc0; clear I W c d e qc3 qc2 qc1 qc0 F l cost u i w b; intro I W c d e b u i w); rfl
  have h1 : move c d e (ipair (ipair (std true) (std false)) u) (ipair i w) = ipair i
    (d u w) := by (suffices q0 : ∀ {x20 : Type}, ∀ {x21 : Type}, ∀ (x22 : x21 → x21 ≃ x21), ∀ (x23 : x21 → x21 ≃ x21), ∀ (x24 : x20 × x21 ≃ x20 × x21), ∀ (x25 : x21), ∀ (x26 : x20), ∀ (x27 : x21), @Eq (x20 × x21) (@DFunLike.coe
                     (x20 × x21 ≃ x20 × x21) (x20 × x21) (fun x => x20 × x21) _ (Std.move x22 x23 x24 ((true, false), x25)) (x26, x27)) (x26, DFunLike.coe (x23 x25) x27) from (by
                                                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                                                        let q4 := GermKit.U.standard Type
                                                                                                        let q15 := Net W W
                                                                                                        let q25 := ProdObj I W
                                                                                                        let q32 := HPerm q25
                                                                                                        let q43 := ProdObj Bit Bit
                                                                                                        let q44 := ipair (std true) (std false)
                                                                                                        let q45 := ipair q44 u
                                                                                                        let q46 := ieval (move c d e) q45
                                                                                                        have q116 := fun (q61 : ShelfModel.Stage) => have q114 := (fun (q62 : ShelfModel.Sample → Type) (q63 : Rep q61 W q62) =>
                                                                                                          have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ q62 (@Transfer.Prog.models_empty q61) q63 :);
                                                                                                          have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ q62 q64 q63 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                          ρ.1.2 ≃ ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm W) _ (fun i =>
                                                                                                          q62 i ≃ q62 i) q64 q66 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :); have q113 := (fun
                                                                                                          (q69 : Reidx q61) (q70 : (i : ShelfModel.Sample) → q62 (q69.run i) → q62 (q69.run i) ≃ q62 (q69.run i)) (q71 : Rep q69.stage c q70) =>
                                                                                                          have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q62 (q69.run i)) (@Transfer.Prog.models_empty q69.stage)
                                                                                                          (Rep.reidx q63 q69) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm W) _ (fun i => q62 (q69.run i) ≃ q62
                                                                                                          (q69.run i)) q72 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ W _ _ q72 (Rep.reidx q63 q69))) :);
                                                                                                          have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); have q112 := (fun (q75 : Reidx q69.stage)
                                                                                                          (q76 : (i : ShelfModel.Sample) → q62 (q69.run (q75.run i)) → q62 (q69.run (q75.run i)) ≃ q62 (q69.run (q75.run i)))
                                                                                                          (q77 : Rep q75.stage d q76) => have q110 := (fun (q78 : ShelfModel.Sample → Type) (q79 : Rep q75.stage I q78) =>
                                                                                                          have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q78 (@Transfer.Prog.models_empty q75.stage) q79 :);
                                                                                                          have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q62 (q69.run (q75.run i))) q80 (Rep.reidx
                                                                                                          (Rep.reidx q63 q69) q75) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q81 :);
                                                                                                          have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q78 i × q62 (q69.run (q75.run i)))
                                                                                                          (@Transfer.Prog.models_empty q75.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i =>
                                                                                                          q78 i × q62 (q69.run (q75.run i))) q83 q82 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q84 :);
                                                                                                          have q109 := (fun (q86 : Reidx q75.stage) (q87 : (i : ShelfModel.Sample) → q78 (q86.run i) × q62 (q69.run (q75.run (q86.run i))) ≃ q78
                                                                                                          (q86.run i) × q62 (q69.run (q75.run (q86.run i)))) (q88 : Rep q86.stage e q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                          Type) q4 _ I _ (fun i => q78 (q86.run i)) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx q79 q86) :); have q90 := (Rep.reidx
                                                                                                          (Rep.reidx (Rep.reidx q63 q69) q75) q86 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q62 (q69.run
                                                                                                          (q75.run (q86.run i)))) q89 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.2 ≃ ρ.2) q15 _ c _ (fun i => q70
                                                                                                          (q75.run (q86.run i))) q91 (Rep.reidx (@Rep.reidx _ q15 _ c q70 q71 q75) q86) :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                          ρ.1.2 → ρ.1.2 ≃ ρ.1.2) q15 _ d _ (fun i => q76 (q86.run i)) q92 (@Rep.reidx _ q15 _ d q76 q77 q86) :);
                                                                                                          have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2) q32 _ e _ q87 q93 q88 :);
                                                                                                          have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q86.stage)
                                                                                                          (@Transfer.tr_std q86.stage Type Bool) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q95
                                                                                                          (@Transfer.tr_std q86.stage Type Bool) :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q96 :);
                                                                                                          have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q43 _ (fun i => Bool × Bool)
                                                                                                          (@Transfer.Prog.models_empty q86.stage) q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q62
                                                                                                          (q69.run (q75.run (q86.run i)))) q98 q90 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q99 :);
                                                                                                          have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket W) _ (fun i => (Bool × Bool) × q62 (q69.run (q75.run
                                                                                                          (q86.run i)))) (@Transfer.Prog.models_empty q86.stage) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _
                                                                                                          (fun i => q78 (q86.run i) × q62 (q69.run (q75.run (q86.run i)))) (@Transfer.Prog.models_empty q86.stage)
                                                                                                          (@Transfer.Prog.rep_readType _ _ _ _ _ q91) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q91 :);
                                                                                                          have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q78 (q86.run i) × q62 (q69.run (q75.run
                                                                                                          (q86.run i)))) q102 q103 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q104 :);
                                                                                                          have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q78 (q86.run i) × q62 (q69.run (q75.run
                                                                                                          (q86.run i))) ≃ q78 (q86.run i) × q62 (q69.run (q75.run (q86.run i)))) q101 q105 :); have q107 := (Transfer.Prog.rep_readType _
                                                                                                          (fun ρ => ρ.1.2 → ρ.2) _ _ q106 :); have q108 := (@Transfer.Prog.fits q86.stage
                                                                                                          ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.2 ≃ ρ.2)) × (ρ.1.2 → ρ.1.2 ≃ ρ.1.2)) × (ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2))
                                                                                                          (fun ρ => (Bool × Bool) × ρ.1.1.1.2 → Equiv.Perm (ρ.1.1.1.1.2 × ρ.1.1.1.2)) (fun ρ => Std.move ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                                          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.2 ≃ ρ.2)) × (ρ.1.2 → ρ.1.2 ≃ ρ.1.2)) (fun ρ =>
                                                                                                          ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2) q32 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.2 ≃ ρ.2))
                                                                                                          (fun ρ => ρ.1.2 → ρ.1.2 ≃ ρ.1.2) q15 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.2 ≃ ρ.2) q15
                                                                                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                                          Type) q4 Transfer.Prog.empty I) W) c) d) e) (Net q25 (Ticket W)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q78 (q86.run i)⟩, q62 (q69.run (q75.run
                                                                                                          (q86.run i)))⟩, q70 (q75.run (q86.run i))⟩, q76 (q86.run i)⟩, q87 i⟩) q94 q107 :); (Transfer.doneBase q86.stage _ q108 :) :);
                                                                                                          (Transfer.discharge _ _ q32 _ _ q85 q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75.stage
                                                                                                          (Type 1) Type) q110 :) :); (Transfer.discharge _ _ q15 _ _ q74 q112 :) :); (Transfer.discharge _ _ q15 _ _ q68 q113 :) :);
                                                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type 1) Type) q114 :)
                                                                                                        have q136 := @ipair._proof_1 I W i (HEquiv.eval (ieval d u) w)
                                                                                                        have q168 := fun (q1 : ShelfModel.Stage) => have q166 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q164 := (fun
                                                                                                          (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 W q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ q5
                                                                                                          (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ q5 q7 q6 :);
                                                                                                          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                          Type) q4 _ (HPerm W) _ (fun i => q5 i ≃ q5 i) q7 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :);
                                                                                                          have q163 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q5 (q12.run i) → q5 (q12.run i) ≃ q5 (q12.run i))
                                                                                                          (q14 : Rep q12.stage c q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q5 (q12.run i))
                                                                                                          (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q6 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                                                                                          (HPerm W) _ (fun i => q5 (q12.run i) ≃ q5 (q12.run i)) q16 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                                                          (@Transfer.Prog.models_push _ _ _ q4 _ W _ _ q16 (Rep.reidx q6 q12))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                          ρ.1.2 → ρ.2) _ _ q17 :); have q162 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → q5 (q12.run (q19.run i)) → q5
                                                                                                          (q12.run (q19.run i)) ≃ q5 (q12.run (q19.run i))) (q21 : Rep q19.stage d q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                          Type) q4 _ I _ (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q12) q19) :);
                                                                                                          have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q5 (q12.run (q19.run i))) q22 (Rep.reidx
                                                                                                          (Rep.reidx q6 q12) q19) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :);
                                                                                                          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2 (q12.run (q19.run i)) × q5 (q12.run (q19.run i)))
                                                                                                          (@Transfer.Prog.models_empty q19.stage) q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2
                                                                                                          (q12.run (q19.run i)) × q5 (q12.run (q19.run i))) q26 q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                          ρ.1.2 ≃ ρ.2) _ _ q27 :); have q161 := (fun (q29 : Reidx q19.stage) (q30 : (i : ShelfModel.Sample) → q2 (q12.run (q19.run
                                                                                                          (q29.run i))) × q5 (q12.run (q19.run (q29.run i))) ≃ q2 (q12.run (q19.run (q29.run i))) × q5 (q12.run (q19.run (q29.run i))))
                                                                                                          (q31 : Rep q29.stage e q30) => have q159 := (fun (q33 : Reidx q29.stage) (q34 : (i : ShelfModel.Sample) → q5 (q12.run (q19.run
                                                                                                          (q29.run (q33.run i))))) (q35 : Rep q33.stage u q34) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                                                          (Rep.reidx q3 q12) q19) q29) q33 :); have q158 := (fun (q37 : Reidx q33.stage) (q38 : (i : ShelfModel.Sample) → q2 (q12.run (q19.run
                                                                                                          (q29.run (q33.run (q37.run i)))))) (q39 : Rep q37.stage i q38) => have q117 := (Rep.reidx (@Rep.reidx _ q15 _ c _
                                                                                                          (@Rep.reidx _ q15 _ c _ (@Rep.reidx _ q15 _ c q13 q14 q19) q29) q33) q37 :); have q156 := (fun (q40 : Reidx q37.stage)
                                                                                                          (q41 : (i : ShelfModel.Sample) → q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i))))))) (q42 : Rep q40.stage w q41) =>
                                                                                                          have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run (q19.run (q29.run (q33.run (q37.run
                                                                                                          (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q36 q37) q40) :);
                                                                                                          have q48 := (Rep.reidx (@Rep.reidx _ q4 _ W _ (@Rep.reidx _ q4 _ W _ (Rep.reidx (Rep.reidx
                                                                                                          (Rep.reidx q6 q12) q19) q29) q33) q37) q40 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q5 (q12.run
                                                                                                          (q19.run (q29.run (q33.run (q37.run (q40.run i))))))) q47 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                          ρ.1.2 × ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2 (q12.run (q19.run (q29.run
                                                                                                          (q33.run (q37.run (q40.run i)))))) × q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i)))))))
                                                                                                          (@Transfer.Prog.models_empty q40.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2
                                                                                                          (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i)))))) × q5 (q12.run (q19.run (q29.run (q33.run (q37.run
                                                                                                          (q40.run i))))))) q51 q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool)
                                                                                                          (@Transfer.Prog.models_empty q40.stage) (@Transfer.tr_std q40.stage Type Bool) :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                          Type) q4 _ Bit _ (fun i => Bool) q53 (@Transfer.tr_std q40.stage Type Bool) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                          ρ.1.2 × ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q43 _ (fun i => Bool × Bool)
                                                                                                          (@Transfer.Prog.models_empty q40.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q5
                                                                                                          (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i))))))) q56 q48 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                          ρ.1.2 × ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket W) _ (fun i => (Bool × Bool) × q5
                                                                                                          (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage) q58 :);
                                                                                                          have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q2 (q12.run (q19.run (q29.run (q33.run (q37.run
                                                                                                          (q40.run i)))))) × q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i)))))) ≃ q2 (q12.run (q19.run (q29.run (q33.run (q37.run
                                                                                                          (q40.run i)))))) × q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i))))))) q59
                                                                                                          (@Transfer.Prog.rep_readType _ _ _ _ _ q52) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.2 ≃ ρ.2) q15 _ c _
                                                                                                          (fun i => q13 (q19.run (q29.run (q33.run (q37.run (q40.run i)))))) q49 (Rep.reidx q117 q40) :); have q119 := (Rep.reidx
                                                                                                          (@Rep.reidx _ q15 _ d _ (@Rep.reidx _ q15 _ d _ (@Rep.reidx _ q15 _ d q20 q21 q29) q33) q37) q40 :);
                                                                                                          have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.2 ≃ ρ.1.2) q15 _ d _ (fun i => q20 (q29.run (q33.run (q37.run
                                                                                                          (q40.run i))))) q118 q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2) q32 _ e _
                                                                                                          (fun i => q30 (q33.run (q37.run (q40.run i)))) q120 (@Rep.reidx _ q32 _ e _ (@Rep.reidx _ q32 _ e _
                                                                                                          (@Rep.reidx _ q32 _ e q30 q31 q33) q37) q40) :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                          (Transfer.doneClose _ _ q116) _ q121 :); have q123 := (@Transfer.Prog.models_push q40.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                                                          (fun ρ => ρ.1.2 → ρ.2) (Arr (Ticket W) q32) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                                                                          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Ticket W)) q32) (move c d e) (fun i =>
                                                                                                          ⟨⟨PUnit.unit, (Bool × Bool) × q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i))))))⟩, q2 (q12.run (q19.run (q29.run
                                                                                                          (q33.run (q37.run (q40.run i)))))) × q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i)))))) ≃ q2 (q12.run (q19.run (q29.run
                                                                                                          (q33.run (q37.run (q40.run i)))))) × q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i))))))⟩) (fun i => Std.move (q13
                                                                                                          (q19.run (q29.run (q33.run (q37.run (q40.run i)))))) (q20 (q29.run (q33.run (q37.run (q40.run i))))) (q30 (q33.run (q37.run
                                                                                                          (q40.run i))))) q60 q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Bit Bit (std true) (std false)) _
                                                                                                          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q54 (@Transfer.tr_std _ Bool _))
                                                                                                          (@Transfer.tr_std _ Bool _)) :); have q125 := (@Transfer.Prog.models_push q40.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                                                          ρ.1.2) q43 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                                          Type) q4 Transfer.Prog.empty q43) W) q44 (fun i => ⟨⟨PUnit.unit, Bool × Bool⟩, q5 (q12.run (q19.run (q29.run (q33.run (q37.run
                                                                                                          (q40.run i))))))⟩) (fun i => (true, false)) q57 q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) W _ u _ (fun i =>
                                                                                                          q34 (q37.run (q40.run i))) q125 (@Rep.reidx _ W _ u _ (@Rep.reidx _ W _ u q34 q35 q37) q40) :);
                                                                                                          have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q43 W q44 u) _ q126 :);
                                                                                                          have q128 := (@Transfer.Prog.models_push q40.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2)
                                                                                                          (Ticket W) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Ticket W) q32) (Transfer.Prog.push
                                                                                                          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Ticket W)) q32)
                                                                                                          (move c d e)) q45 (fun i => ⟨⟨⟨PUnit.unit, (Bool × Bool) × q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i))))))⟩, q2
                                                                                                          (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i)))))) × q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i)))))) ≃ q2
                                                                                                          (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i)))))) × q5 (q12.run (q19.run (q29.run (q33.run (q37.run
                                                                                                          (q40.run i))))))⟩, Std.move (q13 (q19.run (q29.run (q33.run (q37.run (q40.run i)))))) (q20 (q29.run (q33.run (q37.run (q40.run i)))))
                                                                                                          (q30 (q33.run (q37.run (q40.run i))))⟩) (fun i => ((true, false), q34 (q37.run (q40.run i)))) q123 q127 :);
                                                                                                          have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Ticket W) q32 (move c d e) q45) _ q128 :);
                                                                                                          have q130 := (@Transfer.Prog.models_push q40.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q25 q25)
                                                                                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                                          Type) q4 Transfer.Prog.empty q25) q25) q46 (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q19.run (q29.run (q33.run (q37.run
                                                                                                          (q40.run i)))))) × q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i))))))⟩, q2 (q12.run (q19.run (q29.run (q33.run (q37.run
                                                                                                          (q40.run i)))))) × q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i))))))⟩) (fun i => Std.move (q13 (q19.run (q29.run
                                                                                                          (q33.run (q37.run (q40.run i)))))) (q20 (q29.run (q33.run (q37.run (q40.run i))))) (q30 (q33.run (q37.run (q40.run i))))
                                                                                                          ((true, false), q34 (q37.run (q40.run i)))) q52 q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i =>
                                                                                                          q38 (q40.run i)) q49 (@Rep.reidx _ I _ i q38 q39 q40) :); have q132 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                          ρ.1.2) W _ w _ q41 q131 q42 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I W i w) _ q132 :);
                                                                                                          have q134 := (@Transfer.Prog.models_push q40.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q25
                                                                                                          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q25 q25) (Transfer.Prog.push
                                                                                                          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q25) q25) q46)
                                                                                                          (ipair i w) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i)))))) × q5 (q12.run (q19.run (q29.run
                                                                                                          (q33.run (q37.run (q40.run i))))))⟩, q2 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i)))))) × q5 (q12.run (q19.run (q29.run
                                                                                                          (q33.run (q37.run (q40.run i))))))⟩, Std.move (q13 (q19.run (q29.run (q33.run (q37.run (q40.run i)))))) (q20 (q29.run (q33.run
                                                                                                          (q37.run (q40.run i))))) (q30 (q33.run (q37.run (q40.run i)))) ((true, false), q34 (q37.run (q40.run i)))⟩) (fun i => (q38
                                                                                                          (q40.run i), q41 i)) q130 q133 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q25 q25 q46
                                                                                                          (ipair i w)) _ q134 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q5 (q12.run (q19.run (q29.run
                                                                                                          (q33.run (q37.run (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage) q48 :); have q138 := (Transfer.Prog.models_push _
                                                                                                          (fun ρ => Type) q4 _ W _ (fun i => q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i))))))) q137 q48 :);
                                                                                                          have q139 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                          Type) q4 _ (HPerm W) _ (fun i => q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i)))))) ≃ q5 (q12.run (q19.run (q29.run
                                                                                                          (q33.run (q37.run (q40.run i))))))) q137 q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr W
                                                                                                          (HPerm W)) _ d _ (fun i => q20 (q29.run (q33.run (q37.run (q40.run i))))) q140 q119 :); have q142 := (Transfer.Prog.models_push _
                                                                                                          (fun ρ => ρ.1.1.2) W _ u _ (fun i => q34 (q37.run (q40.run i))) q141 (@Rep.reidx _ W _ u _ (@Rep.reidx _ W _ u q34 q35 q37) q40) :);
                                                                                                          have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 W (HPerm W) d u) _ q142 :);
                                                                                                          have q144 := (@Transfer.Prog.models_push q40.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv W W)
                                                                                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                                          Type) q4 Transfer.Prog.empty W) W) (ieval d u) (fun i => ⟨⟨PUnit.unit, q5 (q12.run (q19.run (q29.run (q33.run (q37.run
                                                                                                          (q40.run i))))))⟩, q5 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i))))))⟩) (fun i => q20 (q29.run (q33.run (q37.run
                                                                                                          (q40.run i)))) (q34 (q37.run (q40.run i)))) q138 q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                          ρ.1.1.2) W _ w _ q41 q144 q42 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 W W (ieval d u) w) _ q145 :);
                                                                                                          have q147 := (@Transfer.Prog.models_push q40.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) W
                                                                                                          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                                                          Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) W) i) (HEquiv.eval (ieval d u) w) (fun i =>
                                                                                                          ⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run (q29.run (q33.run (q37.run (q40.run i))))))⟩, q5 (q12.run (q19.run (q29.run (q33.run (q37.run
                                                                                                          (q40.run i))))))⟩, q38 (q40.run i)⟩) (fun i => DFunLike.coe (q20 (q29.run (q33.run (q37.run (q40.run i)))) (q34 (q37.run
                                                                                                          (q40.run i)))) (q41 i)) q131 q146 :); have q148 := (Transfer.tr_eq _ _ (HEquiv.eval q46 (ipair i w)) (ipair i (HEquiv.eval
                                                                                                          (ieval d u) w)) _ _ q135 (Transfer.Prog.rep_read _ _ _ _ _ q136 _ q147) :);
                                                                                                          have q154 : (∀ (q149 : ShelfModel.Sample), DFunLike.coe (Std.move (q13 (q19.run (q29.run (q33.run (q37.run (q40.run q149)))))) (q20
                                                                                                            (q29.run (q33.run (q37.run (q40.run q149))))) (q30 (q33.run (q37.run (q40.run q149)))) ((true, false), q34 (q37.run
                                                                                                            (q40.run q149)))) (q38 (q40.run q149), q41 q149) = (q38 (q40.run q149), DFunLike.coe (q20 (q29.run (q33.run (q37.run
                                                                                                            (q40.run q149)))) (q34 (q37.run (q40.run q149)))) (q41 q149))) := (fun (q149 : ShelfModel.Sample) => let q150 := (q33.run (q37.run
                                                                                                          (q40.run q149)) :); let q151 := (q19.run (q29.run q150) :); let q152 := (q12.run q151 :); (@q0 (q2 q152) (q5 q152) (q13 q151) (q20
                                                                                                          (q29.run q150)) (q30 q150) (q34 (q37.run (q40.run q149))) (q38 (q40.run q149)) (q41 q149) :) :); (Transfer.doneBase q40.stage _
                                                                                                          (Transfer.finish _ _ q148 q154) :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ W _ (@Rep.reidx _ q4 _ W _ (Rep.reidx
                                                                                                          (Rep.reidx (Rep.reidx q6 q12) q19) q29) q33) q37) q156 :) :); (Transfer.discharge _ _ _ _ _ q36 q158 :) :);
                                                                                                          (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q19) q29) q159 :) :);
                                                                                                          (Transfer.discharge _ _ q32 _ _ q28 q161 :) :); (Transfer.discharge _ _ q15 _ _ q18 q162 :) :);
                                                                                                          (Transfer.discharge _ _ q15 _ _ q11 q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q164 :) :);
                                                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q166 :)
                                                                                                        exact Transfer.doneClose _ _ q168); rename_i qc3 qc2 qc1 qc0; clear I W c d e qc3 qc2 qc1 qc0 F l cost u i w h0; intro I W c d e u i w); rfl
  have h2 : move c d e (ipair (ipair (std true) (std true)) u) = e := by (suffices q0 : ∀ {x21 : Type}, ∀ {x22 : Type}, ∀ (x23 : x22 → x22 ≃ x22), ∀ (x24 : x22 → x22 ≃ x22), ∀ (x25 : x21 × x22 ≃ x21 × x22), ∀ (x26 : x22), @Eq
                                                                            (x21 × x22 ≃ x21 × x22) (Std.move x23 x24 x25 ((true, true), x26)) x25 from (by
                                                                             set_option backward.isDefEq.respectTransparency false in
                                                                             let q4 := GermKit.U.standard Type
                                                                             let q15 := Net W W
                                                                             let q25 := ProdObj I W
                                                                             let q32 := HPerm q25
                                                                             let q36 := Ticket W
                                                                             let q37 := ProdObj Bit Bit
                                                                             let q38 := ipair (std true) (std true)
                                                                             let q39 := ipair q38 u
                                                                             have q111 := fun (q56 : ShelfModel.Stage) => have q109 := (fun (q57 : ShelfModel.Sample → Type) (q58 : Rep q56 W q57) => have q59 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Type) q4 _ W _ q57 (@Transfer.Prog.models_empty q56) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ q57 q59 q58 :);
                                                                               have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm W) _ (fun i =>
                                                                               q57 i ≃ q57 i) q59 q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q108 := (fun (q64 : Reidx q56)
                                                                               (q65 : (i : ShelfModel.Sample) → q57 (q64.run i) → q57 (q64.run i) ≃ q57 (q64.run i)) (q66 : Rep q64.stage c q65) => have q67 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Type) q4 _ W _ (fun i => q57 (q64.run i)) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx q58 q64) :); have q68 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Type) q4 _ (HPerm W) _ (fun i => q57 (q64.run i) ≃ q57 (q64.run i)) q67 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                               (@Transfer.Prog.models_push _ _ _ q4 _ W _ _ q67 (Rep.reidx q58 q64))) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :);
                                                                               have q107 := (fun (q70 : Reidx q64.stage) (q71 : (i : ShelfModel.Sample) → q57 (q64.run (q70.run i)) → q57 (q64.run (q70.run i)) ≃ q57 (q64.run (q70.run i)))
                                                                               (q72 : Rep q70.stage d q71) => have q105 := (fun (q73 : ShelfModel.Sample → Type) (q74 : Rep q70.stage I q73) => have q75 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Type) q4 _ I _ q73 (@Transfer.Prog.models_empty q70.stage) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q57
                                                                               (q64.run (q70.run i))) q75 (Rep.reidx (Rep.reidx q58 q64) q70) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q76 :);
                                                                               have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q73 i × q57 (q64.run (q70.run i))) (@Transfer.Prog.models_empty q70.stage) q77 :);
                                                                               have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q73 i × q57 (q64.run (q70.run i))) q78 q77 :);
                                                                               have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q79 :); have q104 := (fun (q81 : Reidx q70.stage) (q82 : (i : ShelfModel.Sample) → q73
                                                                               (q81.run i) × q57 (q64.run (q70.run (q81.run i))) ≃ q73 (q81.run i) × q57 (q64.run (q70.run (q81.run i)))) (q83 : Rep q81.stage e q82) =>
                                                                               have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q73 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q74 q81) :);
                                                                               have q85 := (Rep.reidx (Rep.reidx (Rep.reidx q58 q64) q70) q81 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q57 (q64.run
                                                                               (q70.run (q81.run i)))) q84 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.2 ≃ ρ.2) q15 _ c _ (fun i => q65 (q70.run (q81.run i))) q86
                                                                               (Rep.reidx (@Rep.reidx _ q15 _ c q65 q66 q70) q81) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.2 ≃ ρ.1.2) q15 _ d _ (fun i => q71
                                                                               (q81.run i)) q87 (@Rep.reidx _ q15 _ d q71 q72 q81) :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2) q32 _ e _ q82 q88 q83 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool)
                                                                               (@Transfer.Prog.models_empty q81.stage) (@Transfer.tr_std q81.stage Type Bool) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i =>
                                                                               Bool) q90 (@Transfer.tr_std q81.stage Type Bool) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q91 :);
                                                                               have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i => Bool × Bool) (@Transfer.Prog.models_empty q81.stage) q92 :);
                                                                               have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q57 (q64.run (q70.run (q81.run i)))) q93 q85 :);
                                                                               have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i =>
                                                                               (Bool × Bool) × q57 (q64.run (q70.run (q81.run i)))) (@Transfer.Prog.models_empty q81.stage) q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               Type) q4 _ q25 _ (fun i => q73 (q81.run i) × q57 (q64.run (q70.run (q81.run i)))) (@Transfer.Prog.models_empty q81.stage)
                                                                               (@Transfer.Prog.rep_readType _ _ _ _ _ q86) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q86 :);
                                                                               have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q73 (q81.run i) × q57 (q64.run (q70.run (q81.run i)))) q97 q98 :);
                                                                               have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q73
                                                                               (q81.run i) × q57 (q64.run (q70.run (q81.run i))) ≃ q73 (q81.run i) × q57 (q64.run (q70.run (q81.run i)))) q96 q100 :);
                                                                               have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q101 :); have q103 := (@Transfer.Prog.fits q81.stage
                                                                               ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.2 ≃ ρ.2)) × (ρ.1.2 → ρ.1.2 ≃ ρ.1.2)) × (ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ =>
                                                                               (Bool × Bool) × ρ.1.1.1.2 → Equiv.Perm (ρ.1.1.1.1.2 × ρ.1.1.1.2)) (fun ρ => Std.move ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                               ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.2 ≃ ρ.2)) × (ρ.1.2 → ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2) q32
                                                                               (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.2 ≃ ρ.2)) (fun ρ => ρ.1.2 → ρ.1.2 ≃ ρ.1.2) q15 (Transfer.Prog.push
                                                                               ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.2 ≃ ρ.2) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) W) c) d) e) (Net q25 q36) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q73 (q81.run i)⟩, q57 (q64.run
                                                                               (q70.run (q81.run i)))⟩, q65 (q70.run (q81.run i))⟩, q71 (q81.run i)⟩, q82 i⟩) q89 q102 :); (Transfer.doneBase q81.stage _ q103 :) :);
                                                                               (Transfer.discharge _ _ q32 _ _ q80 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70.stage (Type 1) Type) q105 :) :);
                                                                               (Transfer.discharge _ _ q15 _ _ q69 q107 :) :); (Transfer.discharge _ _ q15 _ _ q63 q108 :) :);
                                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 1) Type) q109 :)
                                                                             let q116 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q36) q32
                                                                             have q139 := fun (q1 : ShelfModel.Stage) => have q137 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q135 := (fun
                                                                               (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 W q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ q5 (@Transfer.Prog.models_empty q1) q6 :);
                                                                               have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :);
                                                                               have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm W) _ (fun i => q5 i ≃ q5 i) q7 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                               ρ.1.2 → ρ.2) _ _ q10 :); have q134 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q5 (q12.run i) → q5 (q12.run i) ≃ q5 (q12.run i))
                                                                               (q14 : Rep q12.stage c q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q5 (q12.run i))
                                                                               (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q6 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm W) _ (fun i => q5
                                                                               (q12.run i) ≃ q5 (q12.run i)) q16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ W _ _ q16 (Rep.reidx q6 q12))) :);
                                                                               have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q133 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → q5
                                                                               (q12.run (q19.run i)) → q5 (q12.run (q19.run i)) ≃ q5 (q12.run (q19.run i))) (q21 : Rep q19.stage d q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               Type) q4 _ I _ (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q12) q19) :);
                                                                               have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q5 (q12.run (q19.run i))) q22 (Rep.reidx (Rep.reidx q6 q12) q19) :);
                                                                               have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2
                                                                               (q12.run (q19.run i)) × q5 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               Type) q4 _ q25 _ (fun i => q2 (q12.run (q19.run i)) × q5 (q12.run (q19.run i))) q26 q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                               ρ.1.2 ≃ ρ.2) _ _ q27 :); have q132 := (fun (q29 : Reidx q19.stage) (q30 : (i : ShelfModel.Sample) → q2 (q12.run (q19.run (q29.run i))) × q5 (q12.run (q19.run
                                                                               (q29.run i))) ≃ q2 (q12.run (q19.run (q29.run i))) × q5 (q12.run (q19.run (q29.run i)))) (q31 : Rep q29.stage e q30) => have q130 := (fun (q33 : Reidx q29.stage)
                                                                               (q34 : (i : ShelfModel.Sample) → q5 (q12.run (q19.run (q29.run (q33.run i))))) (q35 : Rep q33.stage u q34) => have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std q33.stage Type Bool) :); have q41 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q40 (@Transfer.tr_std q33.stage Type Bool) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                               ρ.1.2 × ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i => Bool × Bool)
                                                                               (@Transfer.Prog.models_empty q33.stage) q42 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q19) q29) q33 :);
                                                                               have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q5 (q12.run (q19.run (q29.run (q33.run i))))) q43 q44 :);
                                                                               have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i =>
                                                                               (Bool × Bool) × q5 (q12.run (q19.run (q29.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q46 :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                               (Rep.reidx q3 q12) q19) q29) q33 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run (q19.run (q29.run (q33.run i)))))
                                                                               (@Transfer.Prog.models_empty q33.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ W _ (fun i => q5 (q12.run (q19.run (q29.run
                                                                               (q33.run i))))) q49 q44 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               Type) q4 _ q25 _ (fun i => q2 (q12.run (q19.run (q29.run (q33.run i)))) × q5 (q12.run (q19.run (q29.run (q33.run i)))))
                                                                               (@Transfer.Prog.models_empty q33.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2 (q12.run (q19.run (q29.run
                                                                               (q33.run i)))) × q5 (q12.run (q19.run (q29.run (q33.run i))))) q52 q51 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q53 :);
                                                                               have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q2 (q12.run (q19.run (q29.run (q33.run i)))) × q5 (q12.run (q19.run (q29.run
                                                                               (q33.run i)))) ≃ q2 (q12.run (q19.run (q29.run (q33.run i)))) × q5 (q12.run (q19.run (q29.run (q33.run i))))) q47 q54 :);
                                                                               have q112 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.2 ≃ ρ.2) q15 _ c _ (fun i => q13 (q19.run (q29.run (q33.run i)))) q50 (@Rep.reidx _ q15 _ c _
                                                                               (@Rep.reidx _ q15 _ c _ (@Rep.reidx _ q15 _ c q13 q14 q19) q29) q33) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.2 ≃ ρ.1.2) q15 _ d _
                                                                               (fun i => q20 (q29.run (q33.run i))) q112 (@Rep.reidx _ q15 _ d _ (@Rep.reidx _ q15 _ d q20 q21 q29) q33) :); have q114 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               ρ.1.1.1.2 × ρ.1.1.2 ≃ ρ.1.1.1.2 × ρ.1.1.2) q32 _ e _ (fun i => q30 (q33.run i)) q113 (@Rep.reidx _ q32 _ e q30 q31 q33) :);
                                                                               have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q111) _ q114 :); have q117 := (@Transfer.Prog.models_push q33.stage
                                                                               ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q36 q32) q116 (move c d e) (fun i => ⟨⟨PUnit.unit, (Bool × Bool) × q5 (q12.run (q19.run
                                                                               (q29.run (q33.run i))))⟩, q2 (q12.run (q19.run (q29.run (q33.run i)))) × q5 (q12.run (q19.run (q29.run (q33.run i)))) ≃ q2 (q12.run (q19.run (q29.run
                                                                               (q33.run i)))) × q5 (q12.run (q19.run (q29.run (q33.run i))))⟩) (fun i => Std.move (q13 (q19.run (q29.run (q33.run i)))) (q20 (q29.run (q33.run i))) (q30
                                                                               (q33.run i))) q55 q115 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Bit Bit (std true) (std true)) _
                                                                               (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q41 (@Transfer.tr_std _ Bool _)) (@Transfer.tr_std _ Bool _)) :);
                                                                               have q119 := (@Transfer.Prog.models_push q33.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q37 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                               (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q37) W) q38 (fun i => ⟨⟨PUnit.unit, Bool × Bool⟩, q5 (q12.run (q19.run
                                                                               (q29.run (q33.run i))))⟩) (fun i => (true, true)) q45 q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) W _ u _ q34 q119 q35 :);
                                                                               have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q37 W q38 u) _ q120 :); have q122 := (@Transfer.Prog.models_push q33.stage
                                                                               ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q36 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                               ρ.1.2 → ρ.2) (Arr q36 q32) q116 (move c d e)) q39 (fun i => ⟨⟨⟨PUnit.unit, (Bool × Bool) × q5 (q12.run (q19.run (q29.run (q33.run i))))⟩, q2 (q12.run (q19.run
                                                                               (q29.run (q33.run i)))) × q5 (q12.run (q19.run (q29.run (q33.run i)))) ≃ q2 (q12.run (q19.run (q29.run (q33.run i)))) × q5 (q12.run (q19.run (q29.run
                                                                               (q33.run i))))⟩, Std.move (q13 (q19.run (q29.run (q33.run i)))) (q20 (q29.run (q33.run i))) (q30 (q33.run i))⟩) (fun i => ((true, true), q34 i)) q117 q121 :);
                                                                               have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q32 (move c d e) q39) _ q122 :); have q124 := (Transfer.tr_eq _ _ (ieval
                                                                               (move c d e) q39) _ _ _ q123 (@Rep.reidx _ q32 _ e q30 q31 q33) :);
                                                                               have q128 : (∀ (q125 : ShelfModel.Sample), Std.move (q13 (q19.run (q29.run (q33.run q125)))) (q20 (q29.run (q33.run q125))) (q30 (q33.run q125))
                                                                                 ((true, true), q34 q125) = q30 (q33.run q125)) := (fun (q125 : ShelfModel.Sample) => let q126 := (q19.run (q29.run (q33.run q125)) :); (@q0 (q2 (q12.run q126))
                                                                               (q5 (q12.run q126)) (q13 q126) (q20 (q29.run (q33.run q125))) (q30 (q33.run q125)) (q34 q125) :) :); (Transfer.doneBase q33.stage _
                                                                               (Transfer.finish _ _ q124 q128) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q19) q29) q130 :) :);
                                                                               (Transfer.discharge _ _ q32 _ _ q28 q132 :) :); (Transfer.discharge _ _ q15 _ _ q18 q133 :) :); (Transfer.discharge _ _ q15 _ _ q11 q134 :) :);
                                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q137 :)
                                                                             exact Transfer.doneClose _ _ q139); rename_i qc3 qc2 qc1 qc0; clear I W c d e qc3 qc2 qc1 qc0 F l cost u i w h0 h1; intro I W c d e u); rfl
  rw [h0,h0,h1,h2]; ring

omit l in
theorem residual (both : ∀ w, Function.Bijective fun u => c u (d u w))
    (A : W → V.Flag) (lA : Legal A) :
    variance A ≤ 2 * edge d A + 2 * edge c A := by
  have h :
      variance A = ravg fun u => ravg fun w => (A w).d (A (c u (d u w))) ^ 2 := by
    unfold variance; symm; rw [ravg_swap (hf := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (Plot.app
      (lA J_1) ‹Plot x_1›)) (Plot.app (lA J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
      Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W) J_1) (Plot.app (legal_ieval_const c J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
      (legal_ieval_const r J_1) (plot_id J_1))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
      Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W) J_1) (Plot.app (legal_ieval_const d J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
      (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›))))))) _]; congr; funext w
    exact ravg_reindex _ (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
      Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W) J) (Plot.app (legal_ieval_const c J) ‹Plot x›)) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty W) W) J) (Plot.app (legal_ieval_const d J) ‹Plot x›)) (legal_auto w J))))) (both w) (f:=fun x => (A w).d (A x)^2)
      (by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (legal_auto (A w) J)) (Plot.app (lA J) ‹Plot x›)))
  rw [h]; unfold edge
  (suffices q0 : ∀ (i : NSA.Obj.El W), (ravg fun w => Flag.d (A w) (A (HEquiv.eval (ieval c i) (HEquiv.eval (ieval d i) w))) ^ 2) ≤ (2 * ravg fun i_1 => Flag.d (A i_1) (A (HEquiv.eval (ieval d i) i_1)) ^ 2) + 2 * ravg fun i_1 => Flag.d
     (A i_1) (A (HEquiv.eval (ieval c i) i_1)) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q4 : (Space.{1}) := internalSpace Dyn
      have q22 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q23 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W
      let q37 := Space.witness q4
      have q39 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El W) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
        (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q36 := (fun (q13 : Probe) (q14 : NSA.Obj.El
        (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El W) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :); have q18 := (Plot.app (Plot.app (@Flag.legal_d G kx C q13) q17) (Plot.app
        (lA q13) q16) :); have q21 := (fun (q19 : NSA.Obj.El q13.obj) => @HEquiv.eval._proof_1 W W (ieval c (q2 (ieval q14 q19))) (HEquiv.eval (ieval d (q2 (ieval q14 q19))) (q15 q19)) :); have q24 := (Plot.app
        (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q25 := (Plot.app (@legal_ieval_const W (HPerm W) c q13) (Plot.app (Plot.asLegal q3 q13) q24) :); have q26 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
        (@legal_auto _ _ _ q22 q23 q13) q25 :); have q29 := (fun (q27 : NSA.Obj.El q13.obj) => @HEquiv.eval._proof_1 W W (ieval d (q2 (ieval q14 q27))) (q15 q27) :); have q30 := (Plot.app (@legal_ieval_const W (HPerm W) d q13) (Plot.app
        (Plot.asLegal q3 q13) q24) :); have q31 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q22 q23 q13) q30 :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q31 q16 :);
        have q33 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => HEquiv.eval (ieval d (q2 (ieval q14 i))) (q15 i)) q26 (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q32) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ (lA q13)
        (fun i => HEquiv.eval (ieval c (q2 (ieval q14 i))) (HEquiv.eval (ieval d (q2 (ieval q14 i))) (q15 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q33) :); (Plot.app (@Scale.legal_pow G 2 q13) (Plot.app q18 q34) :) :);
        have q38 := (@plot_fun q1 (fun i => NSA.Obj.El W) (fun i x => Scale.R G) q4 q37 (fun i => instLawElInternalSpaceDyn W) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => Flag.d (A w) (A (HEquiv.eval (ieval c (q2 i))
        (HEquiv.eval (ieval d (q2 i)) w))) ^ 2 :) q36 :); (Plot.app q12 q38 :)
      have q40 := @instHFiniteOfTestable _ qi1
      have q41 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q37 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun w => Flag.d (A w) (A (HEquiv.eval (ieval c i) (HEquiv.eval
        (ieval d i) w))) ^ 2 :) q39
      let q42 := HDist.measure (HDist.unif W)
      have q43 := @HMeasure.slim_of_testable _ q42 qi1
      have q44 := @instModMassMeasure W G (HDist.unif W)
      have q45 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q42) (fun i => ravg fun w => Flag.d (A w) (A (HEquiv.eval (ieval c i) (HEquiv.eval (ieval d i) w))) ^ 2 :) q41
      have q76 := fun (q46 : Probe) (q47 : NSA.Obj.El q46.obj → NSA.Obj.El W) (q48 : Plot q47) => have q49 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q46 :); have q51 := (plot_proof (fun
        (q50 : NSA.Obj.El q46.obj) => qi1) :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q46) q49) (fun (q50 : NSA.Obj.El q46.obj) => qi1) q51 :); have q54 := (plot_proof (fun (q53 : NSA.Obj.El q46.obj) => q40) :);
        have q55 := (@Plot.app _ _ _ _ _ _ _ _ q52 (fun (q53 : NSA.Obj.El q46.obj) => q40) q54 :); have q57 := (plot_proof (fun (q56 : NSA.Obj.El q46.obj) => qi2) :); have q58 := (@Plot.app _ _ _ _ _ _ _ _ q55 (fun
        (q56 : NSA.Obj.El q46.obj) => qi2) q57 :); have q74 := (fun (q59 : Probe) (q60 : NSA.Obj.El (Arr q59.obj q46.obj)) (q61 : NSA.Obj.El q59.obj → NSA.Obj.El W) (q62 : Plot q61) => have q63 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) V q59 :); have q64 := (Plot.app (Plot.app (@Flag.legal_d G kx C q59) q63) (Plot.app (lA q59) q62) :); have q67 := (fun (q65 : NSA.Obj.El q59.obj) => @HEquiv.eval._proof_1 W W (ieval d (q47
        (ieval q60 q65))) (q61 q65) :); have q68 := (Plot.app (@legal_ieval_const q59.obj q46.obj q60 q59) (plot_id q59) :); have q69 := (Plot.app (@legal_ieval_const W (HPerm W) d q59) (Plot.app (Plot.asLegal q48 q59) q68) :);
        have q70 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q22 q23 q59) q69 :); have q71 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q70 q62 :); have q72 := (@Plot.app _ _ _ _ _ _ _ _ (lA q59) (fun i =>
        HEquiv.eval (ieval d (q47 (ieval q60 i))) (q61 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q71) :); (Plot.app (@Scale.legal_pow G 2 q59) (Plot.app q64 q72) :) :); have q75 := (@plot_fun q46 (fun i => NSA.Obj.El W) (fun i x =>
        Scale.R G) q4 q37 (fun i => instLawElInternalSpaceDyn W) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (A i_1) (A (HEquiv.eval (ieval d (q47 i)) i_1)) ^ 2 :) q74 :); (Plot.app q58 q75 :)
      have q77 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q37 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (A i_1) (A (HEquiv.eval (ieval d i) i_1)) ^ 2 :) q76
      have q78 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q42) (fun i => ravg fun i_1 => Flag.d (A i_1) (A (HEquiv.eval (ieval d i) i_1)) ^ 2 :) q77
      have q79 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q110 := fun (q80 : Probe) (q81 : NSA.Obj.El q80.obj → NSA.Obj.El W) (q82 : Plot q81) => have q83 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q80 :); have q85 := (plot_proof (fun
        (q84 : NSA.Obj.El q80.obj) => qi1) :); have q86 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q80) q83) (fun (q84 : NSA.Obj.El q80.obj) => qi1) q85 :); have q88 := (plot_proof (fun (q87 : NSA.Obj.El q80.obj) => q40) :);
        have q89 := (@Plot.app _ _ _ _ _ _ _ _ q86 (fun (q87 : NSA.Obj.El q80.obj) => q40) q88 :); have q91 := (plot_proof (fun (q90 : NSA.Obj.El q80.obj) => qi2) :); have q92 := (@Plot.app _ _ _ _ _ _ _ _ q89 (fun
        (q90 : NSA.Obj.El q80.obj) => qi2) q91 :); have q108 := (fun (q93 : Probe) (q94 : NSA.Obj.El (Arr q93.obj q80.obj)) (q95 : NSA.Obj.El q93.obj → NSA.Obj.El W) (q96 : Plot q95) => have q97 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) V q93 :); have q98 := (Plot.app (Plot.app (@Flag.legal_d G kx C q93) q97) (Plot.app (lA q93) q96) :); have q101 := (fun (q99 : NSA.Obj.El q93.obj) => @HEquiv.eval._proof_1 W W (ieval c (q81
        (ieval q94 q99))) (q95 q99) :); have q102 := (Plot.app (@legal_ieval_const q93.obj q80.obj q94 q93) (plot_id q93) :); have q103 := (Plot.app (@legal_ieval_const W (HPerm W) c q93) (Plot.app (Plot.asLegal q82 q93) q102) :);
        have q104 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q22 q23 q93) q103 :); have q105 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q104 q96 :); have q106 := (@Plot.app _ _ _ _ _ _ _ _ (lA q93)
        (fun i => HEquiv.eval (ieval c (q81 (ieval q94 i))) (q95 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q101 q105) :); (Plot.app (@Scale.legal_pow G 2 q93) (Plot.app q98 q106) :) :); have q109 := (@plot_fun q80 (fun i => NSA.Obj.El W)
        (fun i x => Scale.R G) q4 q37 (fun i => instLawElInternalSpaceDyn W) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (A i_1) (A (HEquiv.eval (ieval c (q81 i)) i_1)) ^ 2 :) q108 :); (Plot.app q92 q109 :)
      have q111 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q37 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (A i_1) (A (HEquiv.eval (ieval c i) i_1)) ^ 2 :) q110
      have q112 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q42) (fun i => ravg fun i_1 => Flag.d (A i_1) (A (HEquiv.eval (ieval c i) i_1)) ^ 2 :) q111
      have q113 := Sums.add _ (Sums.mul_left _ 2 q78) (Sums.mul_left _ 2 q112)
      have q114 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q43 q44 _ (@instSupportSupp W q42)
      have q115 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q45 q113 True.intro q0)); intro u
  rw [←ravg_equiv (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (Plot.app (lA J) ‹Plot x›)) (Plot.app (lA J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv W W) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty W) W) (ieval c u)) J) ‹Plot x›))))) (d u) (fun x => (A x).d (A (c u x)) ^ 2)]
  (suffices q0 : ∀ (i : NSA.Obj.El W), Flag.d (A i) (A (HEquiv.eval (ieval c u) (HEquiv.eval (ieval d u) i))) ^ 2 ≤ 2 * Flag.d (A i) (A (HEquiv.eval (ieval d u) i)) ^ 2 + 2 * Flag.d (A (HEquiv.eval (ieval d u) i)) (A (HEquiv.eval
     (ieval c u) (HEquiv.eval (ieval d u) i))) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q7 := ieval d u
      have q10 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
      let q11 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W
      let q12 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv W W) q11 (ieval c u)
      let q15 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv W W) q11 q7
      have q20 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El W) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q5 := (Plot.app (Plot.app (@Flag.legal_d G kx C q1) q4) (Plot.app
        (lA q1) q3) :); have q9 := (fun (q6 : NSA.Obj.El q1.obj) => @HEquiv.eval._proof_1 W W (ieval c u) (HEquiv.eval q7 (q2 q6)) :); have q14 := (fun (q13 : NSA.Obj.El q1.obj) => @HEquiv.eval._proof_1 W W q7 (q2 q13) :);
        have q16 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q10 q15 q1) q3 :); have q17 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => HEquiv.eval q7 (q2 i)) (@legal_auto _ _ _ q10 q12 q1)
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q16) :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ (lA q1) (fun i => HEquiv.eval (ieval c u) (HEquiv.eval q7 (q2 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q17) :);
        (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q5 q18) :)
      let q21 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q22 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) (internalSpace Dyn) q21 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (A i) (A (HEquiv.eval (ieval c u)
        (HEquiv.eval q7 i))) ^ 2 :) q20
      have q23 := @instHFiniteOfTestable _ qi1
      let q24 := HDist.measure (HDist.unif W)
      have q25 := @HMeasure.slim_of_testable _ q24 qi1
      have q26 := @instModMassMeasure W G (HDist.unif W)
      have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q24) (fun i => Flag.d (A i) (A (HEquiv.eval (ieval c u) (HEquiv.eval q7 i))) ^ 2 :) q22
      have q38 := fun (q28 : Probe) (q29 : NSA.Obj.El q28.obj → NSA.Obj.El W) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q28 :); have q32 := (Plot.app (Plot.app (@Flag.legal_d G kx C q28) q31) (Plot.app
        (lA q28) q30) :); have q34 := (fun (q33 : NSA.Obj.El q28.obj) => @HEquiv.eval._proof_1 W W q7 (q29 q33) :); have q35 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q10 q15 q28) q30 :);
        have q36 := (@Plot.app _ _ _ _ _ _ _ _ (lA q28) (fun i => HEquiv.eval q7 (q29 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q35) :); (Plot.app (@Scale.legal_pow G 2 q28) (Plot.app q32 q36) :)
      have q39 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) (internalSpace Dyn) q21 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (A i) (A (HEquiv.eval q7 i)) ^ 2 :) q38
      have q40 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q24) (fun i => Flag.d (A i) (A (HEquiv.eval q7 i)) ^ 2 :) q39
      have q41 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q57 := fun (q42 : Probe) (q43 : NSA.Obj.El q42.obj → NSA.Obj.El W) (q44 : Plot q43) => have q45 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q42 :); have q47 := (fun (q46 : NSA.Obj.El q42.obj) =>
        @HEquiv.eval._proof_1 W W q7 (q43 q46) :); have q48 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q10 q15 q42) q44 :); have q49 := (@Plot.app _ _ _ _ _ _ _ _ (lA q42) (fun i => HEquiv.eval q7 (q43 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q48) :); have q50 := (Plot.app (Plot.app (@Flag.legal_d G kx C q42) q45) q49 :); have q53 := (fun (q51 : NSA.Obj.El q42.obj) => @HEquiv.eval._proof_1 W W (ieval c u) (HEquiv.eval q7
        (q43 q51)) :); have q54 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => HEquiv.eval q7 (q43 i)) (@legal_auto _ _ _ q10 q12 q42) (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q48) :);
        have q55 := (@Plot.app _ _ _ _ _ _ _ _ (lA q42) (fun i => HEquiv.eval (ieval c u) (HEquiv.eval q7 (q43 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 q54) :); (Plot.app (@Scale.legal_pow G 2 q42) (Plot.app q50 q55) :)
      have q58 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) (internalSpace Dyn) q21 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (A (HEquiv.eval q7 i)) (A (HEquiv.eval (ieval c u)
        (HEquiv.eval q7 i))) ^ 2 :) q57
      have q59 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q24) (fun i => Flag.d (A (HEquiv.eval q7 i)) (A (HEquiv.eval (ieval c u) (HEquiv.eval q7 i))) ^ 2 :) q58
      have q60 := Sums.add _ (Sums.mul_left _ 2 q40) (Sums.mul_left _ 2 q59)
      have q61 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q25 q26 _ (@instSupportSupp W q24)
      have q62 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q27 q60 True.intro q0)); intro; exact d_sq_tri ..

variable {J : NSA.Obj.{0}} [Testable J] [Nonempty J]

omit l in
def Projects (p : Net I J) (V : C.Obj) (e : HPerm (I ×ᵢ W)) : Prop :=
  ∀ A : I → V.Flag, Legal A →
    edge p A = gap (fun z => A (ifst z)) (fun z => A (ifst (e z)))

theorem hinge {p : Net I J} (h : Projects p V e) :
    ravg (fun w => edge p (fun i => F (ipair i w))) ≤
      6 * ravg (fun i => variance (fun w => F (ipair i w))) +
      4 * gap F (fun z => F (e z)) := by
  let fw (w : W) (z : I ×ᵢ W) := F (ipair (ifst z) w)
  have eq : ravg (fun w => gap (fw w) F) =
      ravg (fun i => variance (fun w => F (ipair i w))) := by
    unfold variance gap; symm; rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto W J_1)) (plot_proof fun i =>
                                                         ‹Testable W›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El W)›)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app
      (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2)) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
      (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
      (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (l J_2) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) W) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)))))) _]
    congr; funext w; symm; rw [ravg_pair (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (Plot.app (l J) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) W) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) W) J) ‹Plot x›))) (legal_auto w J))))) (Plot.app (l J) ‹Plot x›))) _]; simp [fw]
  rw [←eq]; (suffices q0 : ∀ (i : NSA.Obj.El W), (edge p fun i_1 => F (ipair i_1 i)) ≤ 6 * gap (fw i) F + 4 * gap F fun z => F (HEquiv.eval e z) from (by
                set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 qi3 qi4 qi5 qi6
                let q4 : (Space.{1}) := internalSpace Dyn
                have q28 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W
                have q36 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El W) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                  (GermKit.U.standard Type)) I q1 :); have q7 := (Plot.app (Plot.app (@legal_edge G kx C q1) q5) q6 :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q1 :);
                  have q10 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q7 q8) (fun (q9 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q9 : NSA.Obj.El q1.obj) => qi1)) :); have q12 := (plot_proof (fun (q11 : NSA.Obj.El q1.obj) => qi5) :);
                  have q13 := (@Plot.app _ _ _ _ _ _ _ _ q10 (fun (q11 : NSA.Obj.El q1.obj) => qi5) q12 :); have q15 := (plot_proof (fun (q14 : NSA.Obj.El q1.obj) => qi2) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun
                  (q14 : NSA.Obj.El q1.obj) => qi2) q15 :); have q18 := (plot_proof (fun (q17 : NSA.Obj.El q1.obj) => qi6) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ q16 (fun (q17 : NSA.Obj.El q1.obj) => qi6) q18 :);
                  have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I J)) p q1 :); have q34 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q1.obj)) (q23 : NSA.Obj.El q21.obj → NSA.Obj.El I) (q24 : Plot q23) => have q27 := (fun
                  (q25 : NSA.Obj.El q21.obj) => @ipair._proof_1 I W (q23 q25) (q2 (ieval q22 q25)) :); have q30 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q28 q29 q21) q24 :); have q31 := (Plot.app
                  (@legal_ieval_const q21.obj q1.obj q22 q21) (plot_id q21) :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q30 (Plot.app (Plot.asLegal q3 q21) q31) :); (@Plot.app _ _ _ _ _ _ _ _ (l q21) (fun i => ipair (q23 i)
                  (q2 (ieval q22 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q32) :) :); have q35 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                  Flag.instLawSpace) (fun i i_1 => F (ipair i_1 (q2 i))) q34 :); (Plot.app (Plot.app q19 q20) q35 :)
                have q37 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 (Space.witness q4) (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => edge p fun i_1 => F (ipair i_1 i)) q36
                have q38 := @instHFiniteOfTestable _ qi3
                let q39 := HDist.measure (HDist.unif W)
                have q40 := @HMeasure.slim_of_testable _ q39 qi3
                have q41 := @instModMassMeasure W G (HDist.unif W)
                have q42 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q39) (fun i => edge p fun i_1 => F (ipair i_1 i)) q37
                have q71 := fun (q43 : Probe) (q44 : NSA.Obj.El q43.obj → NSA.Obj.El W) (q45 : Plot q44) => have q46 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q43 :); have q47 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                  (GermKit.U.standard Type)) (ProdObj I W) q43 :); have q48 := (Plot.app (Plot.app (@legal_gap G kx C q43) q46) q47 :); have q50 := (fun (q49 : NSA.Obj.El q43.obj) => @testable_prod _ _ qi1 qi3 :);
                  have q51 := (@Plot.app _ _ _ _ _ _ _ _ q48 q50 (plot_proof q50) :); have q53 := (fun (q52 : NSA.Obj.El q43.obj) => @instNonemptyElProdObj _ _ qi2 qi4 :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ q51 q53 (plot_proof q53) :);
                  have q69 := (fun (q55 : Probe) (q56 : NSA.Obj.El (Arr q55.obj q43.obj)) (q57 : NSA.Obj.El q55.obj → NSA.Obj.El (ProdObj I W)) (q58 : Plot q57) => have q61 := (fun (q59 : NSA.Obj.El q55.obj) => @ipair._proof_1 I W (ifst
                  (q57 q59)) (q44 (ieval q56 q59)) :); have q63 := (fun (q62 : NSA.Obj.El q55.obj) => @ifst._proof_1 I W (q57 q62) :); have q64 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q63 (@Transfer.Prog.plot_push q55 _ _ _ _ q57
                  (@legal_auto _ _ _ q28 q29 q55) q58) :); have q65 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ifst (q57 i)) (@legal_auto _ _ _ q28 q29 q55) q64 :); have q66 := (Plot.app
                  (@legal_ieval_const q55.obj q43.obj q56 q55) (plot_id q55) :); have q67 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q65 (Plot.app (Plot.asLegal q45 q55) q66) :); (@Plot.app _ _ _ _ _ _ _ _ (l q55) (fun i => ipair (ifst
                  (q57 i)) (q44 (ieval q56 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 q67) :) :); have q70 := (@plot_fun q43 (fun i => NSA.Obj.El (ProdObj I W)) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i =>
                  instLawElInternalSpaceDyn (ProdObj I W)) (fun i x => Flag.instLawSpace) (fun i z => F (ipair (ifst z) (q44 i))) q69 :); (Plot.app (Plot.app q54 q70) (l q43) :)
                have q72 := @testable_prod _ _ qi1 qi3
                have q73 := @instNonemptyElProdObj _ _ qi2 qi4
                have q74 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 (Space.witness q4) (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => gap (fw i) F) q71
                have q75 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q39) (fun i => gap (fw i) F) q74
                have q76 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
                have q77 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                have q78 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q40) (4 * gap F fun z => F (HEquiv.eval e z)) rfl
                have q79 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q40 q41 _ (@instSupportSupp W q39)
                have q80 := @Scale.instIsStrictOrderedRingR G
                exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q42 (Sums.add _
                  (Sums.mul_left _ 6 q75) q78) True.intro q0)); intro w; rw [h _ (by exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W) J) ‹Plot x›) (legal_auto w J))))]
  exact gap_shift e (fw w) F (by exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
    ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W) J) ‹Plot x›))) (legal_auto w J)))) (by exact fun I => l I)

omit l in
set_option maxHeartbeats 4000000 in
/-- Lift expansion to product with residual data, via moves for refreshing
the residual (in two steps) and a move projecting to the original edge cost. -/
theorem mild {p : Net I J} {a : Clock G} (ex : Expands a.d V p)
    (both : ∀ w, Function.Bijective fun u => c u (d u w))
    (h : Projects p V e) : Mix.Mild a V (move c d e) := by
  intro F l v
  have ex' :
      ravg (fun w => variance (fun i => F (ipair i w))) ≤ₐ[a.d]
        100 * ravg (fun w => edge p (fun i => F (ipair i w))) := by
    (suffices q0 : ∀ (i : NSA.Obj.El W), AlmostLE (Clock.d a) (variance fun i_1 => F (ipair i_1 i)) (100 * edge p fun i_1 => F (ipair i_1 i)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4 qi5 qi6
        let q4 : (Space.{1}) := internalSpace Dyn
        have q20 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
        let q21 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W
        have q28 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El W) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) I q1 :); have q7 := (Plot.app (Plot.app (@legal_variance G kx C q1) q5) q6 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun (q8 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q8 : NSA.Obj.El q1.obj) =>
          qi1)) :); have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q26 := (fun (q13 : Probe) (q14 : NSA.Obj.El
          (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q19 := (fun (q17 : NSA.Obj.El q13.obj) => @ipair._proof_1 I W (q15 q17) (q2 (ieval q14 q17)) :); have q22 := (Transfer.Prog.plot_push _
          (fun ρ => ρ.1.2) (@legal_auto _ _ _ q20 q21 q13) q16 :); have q23 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q24 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q22 (Plot.app
          (Plot.asLegal q3 q13) q23) :); (@Plot.app _ _ _ _ _ _ _ _ (l q13) (fun i => ipair (q15 i) (q2 (ieval q14 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q19 q24) :) :); have q27 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x =>
          Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i i_1 => F (ipair i_1 (q2 i))) q26 :); (Plot.app q12 q27 :)
        have q29 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 (Space.witness q4) (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance fun i_1 => F (ipair i_1 i)) q28
        have q30 := @instHFiniteOfTestable _ qi3
        let q31 := HDist.measure (HDist.unif W)
        have q32 := @HMeasure.slim_of_testable _ q31 qi3
        have q33 := @instModMassMeasure W G (HDist.unif W)
        have q34 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q31) (fun i => variance fun i_1 => F (ipair i_1 i)) q29
        have q68 := fun (q35 : Probe) (q36 : NSA.Obj.El q35.obj → NSA.Obj.El W) (q37 : Plot q36) => have q38 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q35 :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) I q35 :); have q40 := (Plot.app (Plot.app (@legal_edge G kx C q35) q38) q39 :); have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q35 :); have q43 := (plot_proof (fun
          (q42 : NSA.Obj.El q35.obj) => qi1) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q40 q41) (fun (q42 : NSA.Obj.El q35.obj) => qi1) q43 :); have q46 := (plot_proof (fun (q45 : NSA.Obj.El q35.obj) => qi5) :);
          have q47 := (@Plot.app _ _ _ _ _ _ _ _ q44 (fun (q45 : NSA.Obj.El q35.obj) => qi5) q46 :); have q49 := (plot_proof (fun (q48 : NSA.Obj.El q35.obj) => qi2) :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ q47 (fun
          (q48 : NSA.Obj.El q35.obj) => qi2) q49 :); have q52 := (plot_proof (fun (q51 : NSA.Obj.El q35.obj) => qi6) :); have q53 := (@Plot.app _ _ _ _ _ _ _ _ q50 (fun (q51 : NSA.Obj.El q35.obj) => qi6) q52 :);
          have q54 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I J)) p q35 :); have q66 := (fun (q55 : Probe) (q56 : NSA.Obj.El (Arr q55.obj q35.obj)) (q57 : NSA.Obj.El q55.obj → NSA.Obj.El I) (q58 : Plot q57) => have q61 := (fun
          (q59 : NSA.Obj.El q55.obj) => @ipair._proof_1 I W (q57 q59) (q36 (ieval q56 q59)) :); have q62 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q20 q21 q55) q58 :); have q63 := (Plot.app
          (@legal_ieval_const q55.obj q35.obj q56 q55) (plot_id q55) :); have q64 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q62 (Plot.app (Plot.asLegal q37 q55) q63) :); (@Plot.app _ _ _ _ _ _ _ _ (l q55) (fun i => ipair (q57 i) (q36
          (ieval q56 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 q64) :) :); have q67 := (@plot_fun q35 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
          Flag.instLawSpace) (fun i i_1 => F (ipair i_1 (q36 i))) q66 :); (Plot.app (Plot.app q53 q54) q67 :)
        have q69 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 (Space.witness q4) (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => edge p fun i_1 => F (ipair i_1 i)) q68
        have q70 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q31) (fun i => edge p fun i_1 => F (ipair i_1 i)) q69
        have q71 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
        have q72 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d a) 1
        have q73 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q32 q33 _ (@instSupportSupp W q31)
        have q74 := @Scale.instIsStrictOrderedRingR G
        have q75 := @instDisplayRElRexpectOfNat _ G _ q32
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d a)) _ _ _ _ q34
          (Sums.mul_left _ 100 q70) q72 q0)); intro; exact ex _ (by (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7; exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W) J) ‹Plot x›) (legal_auto p4_7 J))))) (fun _ => v _)
  have r : ravg (fun i => variance (fun w => F (ipair i w))) ≤
      2 * ravg (fun i => edge d (fun w => F (ipair i w))) +
      2 * ravg (fun i => edge c (fun w => F (ipair i w))) := by
    (suffices q0 : ∀ (i : NSA.Obj.El I), (variance fun w => F (ipair i w)) ≤ (2 * edge d fun w => F (ipair i w)) + 2 * edge c fun w => F (ipair i w) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4 _ _
        let q4 : (Space.{1}) := internalSpace Dyn
        have q20 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
        let q21 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W
        have q28 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) W q1 :); have q7 := (Plot.app (Plot.app (@legal_variance G kx C q1) q5) q6 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun (q8 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q8 : NSA.Obj.El q1.obj) =>
          qi3)) :); have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi4) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q1.obj) => qi4) q11 :); have q26 := (fun (q13 : Probe) (q14 : NSA.Obj.El
          (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El W) (q16 : Plot q15) => have q19 := (fun (q17 : NSA.Obj.El q13.obj) => @ipair._proof_1 I W (q2 (ieval q14 q17)) (q15 q17) :); have q22 := (Plot.app
          (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q23 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q20 q21 q13) (Plot.app (Plot.asLegal q3 q13) q22) :); have q24 := (Transfer.Prog.plot_push _
          (fun ρ => ρ.1.2) q23 q16 :); (@Plot.app _ _ _ _ _ _ _ _ (l q13) (fun i => ipair (q2 (ieval q14 i)) (q15 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q19 q24) :) :); have q27 := (@plot_fun q1 (fun i => NSA.Obj.El W) (fun i x =>
          Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn W) (fun i x => Flag.instLawSpace) (fun i w => F (ipair (q2 i) w)) q26 :); (Plot.app q12 q27 :)
        let q29 := Space.witness q4
        have q30 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q29 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance fun w => F (ipair i w)) q28
        have q31 := @instHFiniteOfTestable _ qi1
        let q32 := HDist.measure (HDist.unif I)
        have q33 := @HMeasure.slim_of_testable _ q32 qi1
        have q34 := @instModMassMeasure I G (HDist.unif I)
        have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q32) (fun i => variance fun w => F (ipair i w)) q30
        have q64 := fun (q36 : Probe) (q37 : NSA.Obj.El q36.obj → NSA.Obj.El I) (q38 : Plot q37) => have q39 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q36 :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) W q36 :); have q41 := (Plot.app (Plot.app (@legal_edge G kx C q36) q39) q40 :); have q43 := (plot_proof (fun (q42 : NSA.Obj.El q36.obj) => qi3) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _
          (Plot.app q41 q40) (fun (q42 : NSA.Obj.El q36.obj) => qi3) q43 :); have q45 := (@Plot.app _ _ _ _ _ _ _ _ q44 (fun (q42 : NSA.Obj.El q36.obj) => qi3) q43 :); have q47 := (plot_proof (fun (q46 : NSA.Obj.El q36.obj) => qi4) :);
          have q48 := (@Plot.app _ _ _ _ _ _ _ _ q45 (fun (q46 : NSA.Obj.El q36.obj) => qi4) q47 :); have q49 := (@Plot.app _ _ _ _ _ _ _ _ q48 (fun (q46 : NSA.Obj.El q36.obj) => qi4) q47 :); have q50 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (Net W W)) d q36 :); have q62 := (fun (q51 : Probe) (q52 : NSA.Obj.El (Arr q51.obj q36.obj)) (q53 : NSA.Obj.El q51.obj → NSA.Obj.El W) (q54 : Plot q53) => have q57 := (fun (q55 : NSA.Obj.El q51.obj) =>
          @ipair._proof_1 I W (q37 (ieval q52 q55)) (q53 q55) :); have q58 := (Plot.app (@legal_ieval_const q51.obj q36.obj q52 q51) (plot_id q51) :); have q59 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q20 q21 q51)
          (Plot.app (Plot.asLegal q38 q51) q58) :); have q60 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q59 q54 :); (@Plot.app _ _ _ _ _ _ _ _ (l q51) (fun i => ipair (q37 (ieval q52 i)) (q53 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 q60) :) :); have q63 := (@plot_fun q36 (fun i => NSA.Obj.El W) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn W) (fun i x => Flag.instLawSpace) (fun i w => F
          (ipair (q37 i) w)) q62 :); (Plot.app (Plot.app q49 q50) q63 :)
        have q65 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q29 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => edge d fun w => F (ipair i w)) q64
        have q66 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q32) (fun i => edge d fun w => F (ipair i w)) q65
        have q67 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q96 := fun (q68 : Probe) (q69 : NSA.Obj.El q68.obj → NSA.Obj.El I) (q70 : Plot q69) => have q71 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q68 :); have q72 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) W q68 :); have q73 := (Plot.app (Plot.app (@legal_edge G kx C q68) q71) q72 :); have q75 := (plot_proof (fun (q74 : NSA.Obj.El q68.obj) => qi3) :); have q76 := (@Plot.app _ _ _ _ _ _ _ _
          (Plot.app q73 q72) (fun (q74 : NSA.Obj.El q68.obj) => qi3) q75 :); have q77 := (@Plot.app _ _ _ _ _ _ _ _ q76 (fun (q74 : NSA.Obj.El q68.obj) => qi3) q75 :); have q79 := (plot_proof (fun (q78 : NSA.Obj.El q68.obj) => qi4) :);
          have q80 := (@Plot.app _ _ _ _ _ _ _ _ q77 (fun (q78 : NSA.Obj.El q68.obj) => qi4) q79 :); have q81 := (@Plot.app _ _ _ _ _ _ _ _ q80 (fun (q78 : NSA.Obj.El q68.obj) => qi4) q79 :); have q82 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (Net W W)) c q68 :); have q94 := (fun (q83 : Probe) (q84 : NSA.Obj.El (Arr q83.obj q68.obj)) (q85 : NSA.Obj.El q83.obj → NSA.Obj.El W) (q86 : Plot q85) => have q89 := (fun (q87 : NSA.Obj.El q83.obj) =>
          @ipair._proof_1 I W (q69 (ieval q84 q87)) (q85 q87) :); have q90 := (Plot.app (@legal_ieval_const q83.obj q68.obj q84 q83) (plot_id q83) :); have q91 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q20 q21 q83)
          (Plot.app (Plot.asLegal q70 q83) q90) :); have q92 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q91 q86 :); (@Plot.app _ _ _ _ _ _ _ _ (l q83) (fun i => ipair (q69 (ieval q84 i)) (q85 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q89 q92) :) :); have q95 := (@plot_fun q68 (fun i => NSA.Obj.El W) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn W) (fun i x => Flag.instLawSpace) (fun i w => F
          (ipair (q69 i) w)) q94 :); (Plot.app (Plot.app q81 q82) q95 :)
        have q97 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q29 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => edge c fun w => F (ipair i w)) q96
        have q98 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q32) (fun i => edge c fun w => F (ipair i w)) q97
        have q99 := Sums.add _ (Sums.mul_left _ 2 q66) (Sums.mul_left _ 2 q98)
        have q100 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q33 q34 _ (@instSupportSupp I q32)
        have q101 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false
          (Attains.instAscendLe ravg false) _ _ _ _ q35 q99 True.intro q0)); intro; exact residual c d both _ (by (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7; exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W) p4_7) J) ‹Plot x›))))
  have n (s : Net W W) : 0 ≤ ravg (fun i => edge s (fun w => F (ipair i w))) := by
    (suffices q0 : ∀ (i : NSA.Obj.El I), 0 ≤ edge s fun w => F (ipair i w) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4 _ _
        have q1 := @instHFiniteOfTestable _ qi1
        have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
        have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
        have q26 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
        have q34 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q4 :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) W q4 :); have q9 := (Plot.app (Plot.app (@legal_edge G kx C q4) q7) q8 :); have q11 := (plot_proof (fun (q10 : NSA.Obj.El q4.obj) => qi3) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q9 q8) (fun
          (q10 : NSA.Obj.El q4.obj) => qi3) q11 :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun (q10 : NSA.Obj.El q4.obj) => qi3) q11 :); have q15 := (plot_proof (fun (q14 : NSA.Obj.El q4.obj) => qi4) :);
          have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun (q14 : NSA.Obj.El q4.obj) => qi4) q15 :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q16 (fun (q14 : NSA.Obj.El q4.obj) => qi4) q15 :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (Net W W)) s q4 :); have q32 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q4.obj)) (q21 : NSA.Obj.El q19.obj → NSA.Obj.El W) (q22 : Plot q21) => have q25 := (fun (q23 : NSA.Obj.El q19.obj) => @ipair._proof_1 I W (q5
          (ieval q20 q23)) (q21 q23) :); have q27 := (@legal_auto _ _ _ q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty I) W) q19 :); have q28 := (Plot.app (@legal_ieval_const q19.obj q4.obj q20 q19) (plot_id q19) :); have q29 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q27 (Plot.app
          (Plot.asLegal q6 q19) q28) :); have q30 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q29 q22 :); (@Plot.app _ _ _ _ _ _ _ _ (l q19) (fun i => ipair (q5 (ieval q20 i)) (q21 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q30) :) :); have q33 := (@plot_fun q4 (fun i => NSA.Obj.El W) (fun i x => Obj.Flag V) (internalSpace Dyn) (Flag.space C) (fun i => instLawElInternalSpaceDyn W) (fun i x =>
          Flag.instLawSpace) (fun i w => F (ipair (q5 i) w)) q32 :); (Plot.app (Plot.app q17 q18) q33 :)
        have q35 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => edge s fun w => F
          (ipair i w)) q34
        have q36 := @instModMassMeasure I G (HDist.unif I)
        have q37 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => edge s fun w => F (ipair i w)) q35
        have q38 := @instSupportSupp I (HDist.measure (HDist.unif I))
        have q39 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q36 _ q38
        have q40 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false
          (Attains.instAscendLe ravg false) _ _ _ _ q3 q37 True.intro q0)); intro; exact edge_nonneg (l := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7; exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) W) p4_7) J) ‹Plot x›))) _ _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 qi6
   let q2 := ProdObj I W
   have q3 := @testable_prod _ _ qi1 qi3
   have q4 := @instNonemptyElProdObj _ _ qi2 qi4
   have q5 := @Scale.instSmallFixedOfFinite ⊥ _ Bool.instFinite
   have q6 := @testable_prod _ _ (@Scale.instTestableOfSmallBot _ q5) (@Scale.instTestableOfSmallBot _ q5)
   have q7 := @testable_prod _ _ q6 qi3
   have q8 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
   have q9 := @instNonemptyElProdObj _ _ (@instNonemptyElProdObj _ _ q8 q8) qi4
   let q10 := edge (move c d e) F
   let q11 := 1000000 * q10
   have q13 := @Scale.instIsStrictOrderedRingR G
   let q14 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q13 }
   let q15 := variance F - q11
   let q16 := max q15 0
   let q17 := Tropic.Step.zero q14
   let q18 := Tropic.Op.sub q14 q16 q17
   have q19 := @instHFiniteOfTestable _ qi3
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
   let q21 := max ((ravg fun w => variance fun i => F (ipair i w)) - 100 * ravg fun w => edge p fun i => F (ipair i w)) 0
   have q22 := Tropic.Op.scaleMul q14 1000000 q10 q11 1 1000000 rfl (Tropic.Op.castRow q14 1000000)
   let q23 := Tropic.Step.one q14
   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q25 := @instHFiniteOfTestable _ qi1
   let q26 := 2 * ravg fun i => edge c fun w => F (ipair i w)
   let q27 := ravg fun i => variance fun w => F (ipair i w)
   let q28 := Tropic.Op.sub q14 q27 ((2 * ravg fun i => edge d fun w => F (ipair i w)) + q26)
   have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q30 := 4 * q10
   let q31 := gap F fun z => F (HEquiv.eval e z)
   have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
   let q33 := Tropic.Op.sub q14 (ravg fun w => edge p fun i => F (ipair i w)) (6 * q27 + 4 * q31)
   let q34 : (Tropic.Basis q14) := { base := 6506851, env := Tropic.fork q14 16 (Tropic.fork q14 7 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q21) fun h => q23) (Tropic.fork q14 2 (fun h => q16) fun h => q18))
                                       (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q11) fun h => q10) (Tropic.fork q14 6 (fun h => q15) fun h => variance F))) (Tropic.fork q14 11 (Tropic.fork q14 9 (Tropic.fork q14 8 (fun h =>
                                       Tropic.Op.sub q14 q16 q15) fun h => q17) (Tropic.fork q14 10 (fun h => 100 * ravg fun w => edge p fun i => F (ipair i w)) fun h => ravg fun w => edge p fun i => F (ipair i w))) (Tropic.fork q14 13
                                       (Tropic.fork q14 12 (fun h => (ravg fun w => variance fun i => F (ipair i w)) - 100 * ravg fun w => edge p fun i => F (ipair i w)) fun h => ravg fun w => variance fun i => F (ipair i w))
                                       (Tropic.fork q14 14 (fun h => Tropic.Op.sub q14 q21 ((ravg fun w => variance fun i => F (ipair i w)) - 100 * ravg fun w => edge p fun i => F (ipair i w))) (Tropic.fork q14 15 (fun h => 2 * ravg
                                       fun i => edge d fun w => F (ipair i w)) fun h => ravg fun i => edge d fun w => F (ipair i w)))))) (Tropic.fork q14 25 (Tropic.fork q14 20 (Tropic.fork q14 18 (Tropic.fork q14 17 (fun h => q26) fun h =>
     ravg fun i => edge c fun w => F (ipair i w)) (Tropic.fork q14 19 (fun h => (2 * ravg fun i => edge d fun w => F (ipair i w)) + q26) fun h => q28)) (Tropic.fork q14 22 (Tropic.fork q14 21 (fun h => q27) fun h => 2 * q27)
     (Tropic.fork q14 23 (fun h => 2 * ravg fun j => variance fun i => F (ipair i j)) (Tropic.fork q14 24 (fun h => 2 * q27 + 2 * ravg fun j => variance fun i => F (ipair i j)) fun h => Tropic.Op.sub q14 (variance F) (2 * q27 + 2 * ravg
     fun j => variance fun i => F (ipair i j)))))) (Tropic.fork q14 29 (Tropic.fork q14 27 (Tropic.fork q14 26 (fun h => q30) fun h => q26 + ravg fun i => edge d fun w => F (ipair i w)) (Tropic.fork q14 28 (fun h => q31) fun h =>
     (q26 + ravg fun i => edge d fun w => F (ipair i w)) + q31)) (Tropic.fork q14 31 (Tropic.fork q14 30 (fun h => Tropic.Op.sub q14 q30 ((q26 + ravg fun i => edge d fun w => F (ipair i w)) + q31)) fun h => 6 * q27) (Tropic.fork q14 32
     (fun h => 4 * q31) (Tropic.fork q14 33 (fun h => 6 * q27 + 4 * q31) fun h => q33))))) }
   have q35 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q14 q34 4 q11 6506851 rfl rfl) _ _ (Tropic.spot_intro q14 q34 5 q10 6506851 rfl rfl) _ _ q22
   have q36 := Tropic.spot_intro q14 q34 7 (variance F) 6506851 rfl rfl
   have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q34 6 q15 6506851 rfl rfl) _ _ (Tropic.spot_intro q14 q34 4 q11 6506851 rfl rfl) _ _ q36 (Tropic.Op.subRow q14 (variance F) q11)
   have q38 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzNeg _ _ _ q37)
   have q39 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q14 q34 _ _ (@Tropic.spot_intro q14 q34 10 _ 6506851 rfl rfl) _ _ (@Tropic.spot_intro q14 q34 11 _ 6506851 rfl rfl) 1 100 (@Tropic.Op.scaleMul q14 _ _ _ 1 100 rfl
     (@Tropic.Op.castRow q14 100)))
   have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q34 _ (@Tropic.Lin.radd q14 q34 q18 _ (@Tropic.spot_intro q14 q34 3 q18 6506851 rfl rfl) q17 _ (@Tropic.spot_intro q14 q34 9 q17 6506851 rfl rfl) q16 _
     (@Tropic.spot_intro q14 q34 2 q16 6506851 rfl rfl) (@Tropic.Op.subRow q14 q16 q17))) _ (Tropic.Lin.rzTimes _ _ _ q39 2)
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 q34 _ _ (@Tropic.spot_intro q14 q34 8 _ 6506851 rfl rfl) q15 _ (Tropic.spot_intro q14 q34 6 q15 6506851 rfl rfl) q16 _ (@Tropic.spot_intro q14 q34 2 q16 6506851 rfl rfl)
     (@Tropic.Op.subRow q14 q16 q15)) _ q40
   have q42 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q14 q34 _ (@Tropic.Lin.radd q14 q34 _ _ (@Tropic.spot_intro q14 q34 14 _ 6506851 rfl rfl) _ _ (@Tropic.spot_intro q14 q34 12 _ 6506851 rfl rfl) q21 _
     (@Tropic.spot_intro q14 q34 0 q21 6506851 rfl rfl) (@Tropic.Op.subRow q14 q21 _))) 2
   have q43 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q14 q34 _ _ (@Tropic.spot_intro q14 q34 15 _ 6506851 rfl rfl) _ _ (@Tropic.spot_intro q14 q34 16 _ 6506851 rfl rfl) 1 2 (@Tropic.Op.scaleMul q14 _ _ _ 1 2 rfl
     (@Tropic.Op.castRow q14 2)))
   have q44 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzTimes _ _ _ q43 1202)
   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q14 q34 _ (@Tropic.Lin.radd q14 q34 _ _ (@Tropic.spot_intro q14 q34 12 _ 6506851 rfl rfl) _ _ (@Tropic.spot_intro q14 q34 10 _ 6506851 rfl rfl) _ _
     (@Tropic.spot_intro q14 q34 13 _ 6506851 rfl rfl) (@Tropic.Op.subRow q14 _ _)) 2) _ q44
   have q46 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale q14 q34 q26 _ (@Tropic.spot_intro q14 q34 17 q26 6506851 rfl rfl) _ _ (@Tropic.spot_intro q14 q34 18 _ 6506851 rfl rfl) 1 2 (@Tropic.Op.scaleMul q14 _ _ q26 1 2 rfl
     (@Tropic.Op.castRow q14 2))) 248798
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q14 q34 _ (@Tropic.Lin.radd q14 q34 _ _ (@Tropic.spot_intro q14 q34 15 _ 6506851 rfl rfl) q26 _ (@Tropic.spot_intro q14 q34 17 q26 6506851 rfl rfl) _ _
     (@Tropic.spot_intro q14 q34 19 _ 6506851 rfl rfl) rfl) 1202) _ (@Tropic.Lin.rzTimes q14 q34 _ (@Tropic.Lin.radd q14 q34 q28 _ (@Tropic.spot_intro q14 q34 20 q28 6506851 rfl rfl) _ _
     (@Tropic.spot_intro q14 q34 19 _ 6506851 rfl rfl) q27 _ (@Tropic.spot_intro q14 q34 21 q27 6506851 rfl rfl) (@Tropic.Op.subRow q14 q27 _)) 1202)
   have q48 := Tropic.Lin.rzPlus _ _ _ q45 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q47)
   have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q38 _ q41) _ q48
   have q50 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q14 q34 _ _ (@Tropic.spot_intro q14 q34 22 _ 6506851 rfl rfl) q27 _ (@Tropic.spot_intro q14 q34 21 q27 6506851 rfl rfl) 1 2 (@Tropic.Op.scaleMul q14 _ q27 _ 1 2 rfl
     (@Tropic.Op.castRow q14 2)))
   have q51 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q14 q34 _ _ (@Tropic.spot_intro q14 q34 23 _ 6506851 rfl rfl) _ _ (@Tropic.spot_intro q14 q34 13 _ 6506851 rfl rfl) 1 2 (@Tropic.Op.scaleMul q14 _ _ _ 1 2 rfl
     (@Tropic.Op.castRow q14 2)))
   have q52 := Tropic.Lin.rzPlus _ _ _ q51 _ (@Tropic.Lin.radd q14 q34 _ _ (@Tropic.spot_intro q14 q34 22 _ 6506851 rfl rfl) _ _ (@Tropic.spot_intro q14 q34 23 _ 6506851 rfl rfl) _ _ (@Tropic.spot_intro q14 q34 24 _ 6506851 rfl rfl) rfl)
   have q53 := Tropic.Op.scaleMul q14 4 q10 q30 1 4 rfl (Tropic.Op.castRow q14 4)
   have q54 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q14 q34 26 q30 6506851 rfl rfl) _ _ (Tropic.spot_intro q14 q34 5 q10 6506851 rfl rfl) _ _ q53
   have q55 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q54) 250000
   have q56 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q14 q34 _ (@Tropic.Lin.radd q14 q34 q26 _ (@Tropic.spot_intro q14 q34 17 q26 6506851 rfl rfl) _ _ (@Tropic.spot_intro q14 q34 16 _ 6506851 rfl rfl) _ _
     (@Tropic.spot_intro q14 q34 27 _ 6506851 rfl rfl) rfl)) 250000
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 q34 _ _ (@Tropic.spot_intro q14 q34 25 _ 6506851 rfl rfl) _ _ (@Tropic.spot_intro q14 q34 24 _ 6506851 rfl rfl) _ _ q36 (@Tropic.Op.subRow q14 _ _)) _
     (Tropic.Lin.rzPlus _ _ _ q55 _ q56)
   have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q52) _ q57
   have q59 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q14 q34 _ (@Tropic.Lin.radd q14 q34 _ _ (@Tropic.spot_intro q14 q34 27 _ 6506851 rfl rfl) q31 _ (@Tropic.spot_intro q14 q34 28 q31 6506851 rfl rfl) _ _
     (@Tropic.spot_intro q14 q34 29 _ 6506851 rfl rfl) rfl)) 250000
   have q60 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q14 q34 _ (@Tropic.Lin.radd q14 q34 _ _ (@Tropic.spot_intro q14 q34 30 _ 6506851 rfl rfl) _ _ (@Tropic.spot_intro q14 q34 29 _ 6506851 rfl rfl) q30 _
     (Tropic.spot_intro q14 q34 26 q30 6506851 rfl rfl) (@Tropic.Op.subRow q14 q30 _))) 250000
   have q61 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q14 q34 _ _ (@Tropic.spot_intro q14 q34 31 _ 6506851 rfl rfl) q27 _ (@Tropic.spot_intro q14 q34 21 q27 6506851 rfl rfl) 1 6 (@Tropic.Op.scaleMul q14 _ q27 _ 1 6 rfl
     (@Tropic.Op.castRow q14 6)))
   have q62 := Tropic.Lin.rzPlus _ _ _ q60 _ (Tropic.Lin.rzTimes _ _ _ q61 200)
   have q63 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q14 q34 _ (@Tropic.Lin.rscale q14 q34 _ _ (@Tropic.spot_intro q14 q34 32 _ 6506851 rfl rfl) q31 _ (@Tropic.spot_intro q14 q34 28 q31 6506851 rfl rfl) 1 4
     (@Tropic.Op.scaleMul q14 _ q31 _ 1 4 rfl (Tropic.Op.castRow q14 4)))) 200
   have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q14 q34 _ (@Tropic.Lin.radd q14 q34 _ _ (@Tropic.spot_intro q14 q34 31 _ 6506851 rfl rfl) _ _ (@Tropic.spot_intro q14 q34 32 _ 6506851 rfl rfl) _ _
     (@Tropic.spot_intro q14 q34 33 _ 6506851 rfl rfl) rfl) 200) _ (@Tropic.Lin.rzTimes q14 q34 _ (@Tropic.Lin.radd q14 q34 q33 _ (@Tropic.spot_intro q14 q34 34 q33 6506851 rfl rfl) _ _ (@Tropic.spot_intro q14 q34 33 _ 6506851 rfl rfl) _ _
     (@Tropic.spot_intro q14 q34 11 _ 6506851 rfl rfl) (@Tropic.Op.subRow q14 _ _)) 200)
   have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q59 _ q62) _ (Tropic.Lin.rzPlus _ _ _ q63 _ q64)
   have q66 := Tropic.Lin.rzPlus _ _ _ q49 _ (Tropic.Lin.rzPlus _ _ _ q58 _ q65)
   have q67 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q17)
   have q68 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q14 q34 9 q17 6506851 rfl rfl) q67
   let q71 := Tropic.Step.two q14
   have q72 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q14 q34 _ (@Tropic.Lin.radd q14 q34 q18 _ (@Tropic.spot_intro q14 q34 3 q18 6506851 rfl rfl) q17 _ (Tropic.spot_intro q14 q34 9 q17 6506851 rfl rfl) q16 _
     (Tropic.spot_intro q14 q34 2 q16 6506851 rfl rfl) (@Tropic.Op.subRow q14 q16 q17)))
   have q73 := Tropic.Lin.ofGood _ _ false q16 false _ _ (Tropic.spot_intro q14 q34 9 q17 6506851 rfl rfl) rfl
   let q77 := Scale.res G (hnatCast (Clock.q a))
   have q79 := @Iff.mp _ (¬Tropic.Cmp q14 q77 q23 q21) (@Iff.refl _) ex'
   have q91 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q14 q34 14 _ 6506851 rfl rfl) (@Tropic.Op.maxX q14 _ q17)
   have q92 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 6506851 14)) q91 2
   have q93 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q14 q34 16 _ 6506851 rfl rfl) (n d)
   have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 6506851 16)) q93 247596
   have q96 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q14 q34 18 _ 6506851 rfl rfl) (n c)
   have q97 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 6506851 18)) q96 497596
   have q98 := @Iff.mp _ (Tropic.Good q14 true true q28) (@Tropic.Op.leSub q14 q27 _) r
   have q99 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q14 q34 20 q28 6506851 rfl rfl) q98
   have q100 := Tropic.Lin.times q14 q34 true q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 20))) q99 1202
   have q102 := @variance_pair _ _ _ _ _ _ qi1 qi2 qi3 qi4 _ (fun (q101 : Probe) => l q101)
   have q103 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (variance F) (2 * q27 + 2 * ravg fun j => variance fun i => F (ipair i j)))) (@Tropic.Op.leSub q14 _ _) q102
   have q104 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q14 q34 25 _ 6506851 rfl rfl) q103
   have q105 := Tropic.Lin.plus _ _ _ _ _ q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 25))) q104
   have q113 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
   have q119 := fun (q106 : Probe) => have q117 := (fun (q107 : Probe) (q108 : NSA.Obj.El (Arr q107.obj q106.obj)) (q109 : NSA.Obj.El q107.obj → NSA.Obj.El q2) (q110 : Plot q109) => have q112 := (fun (q111 : NSA.Obj.El q107.obj) =>
     @HEquiv.eval._proof_1 q2 q2 e (q109 q111) :); have q114 := (@legal_auto _ _ _ q113 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q2 q2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
     Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q2) q2) e) q107 :); have q115 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q114 q110 :);
     (@Plot.app _ _ _ _ _ _ _ _ (l q107) (fun i => HEquiv.eval e (q109 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q112 q115) :) :);
     (@plot_fun q106 (fun i => NSA.Obj.El q2) (fun i x => Obj.Flag V) (internalSpace Dyn) (Flag.space C) (fun i => instLawElInternalSpaceDyn q2) (fun i x => Flag.instLawSpace) (fun i z => F (HEquiv.eval e z)) q117 :)
   have q120 := @gap_nonneg _ _ _ _ _ q3 q4 _ _ (fun (q101 : Probe) => l q101) q119
   have q121 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q14 q34 28 q31 6506851 rfl rfl) q120
   have q122 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 6506851 28)) q121 249200
   have q123 := Tropic.spot_intro q14 q34 30 (Tropic.Op.sub q14 q30 ((q26 + ravg fun i => edge d fun w => F (ipair i w)) + q31)) 6506851 rfl rfl
   have q124 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q30 _) (@cost G kx C V I W c d e qi1 qi2 qi3 qi4 F l))
   have q125 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 6506851 30)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q123 q124) 250000
   have q126 := @hinge _ _ _ _ _ _ _ qi1 qi2 qi3 qi4 _ l _ qi5 qi6 _ h
   have q127 := @Iff.mp _ (Tropic.Good q14 true true q33) (@Tropic.Op.leSub q14 _ _) q126
   have q128 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q14 q34 34 q33 6506851 rfl rfl) q127
   have q129 := Tropic.Lin.times q14 q34 true q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 34))) q128 200
   have q130 := Tropic.Lin.plus _ _ _ _ _ q122 _ (Tropic.Lin.plus _ _ _ _ _ q125 _ q129)
   have q131 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q97 _ q105) _ q130
   have q143 := Tropic.checked q14 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6506851 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6506851 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 3))))))) 6506851 rfl rfl
   have q145 := fun (q1 : ¬AlmostLE (Clock.d a) (variance F) q11) => have q78 := (fun (q76 : ¬Tropic.Cmp q14 q77 q23 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q76) :); have q80 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78)
     (Tropic.Step.cmp_z _ _ _ _ q79) :); have q82 := (fun (q70 : ¬Tropic.Cmp q14 q71 q16 q18) => have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q34 3 q18 6506851 rfl rfl) q70 :);
     have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6506851 9)) q73 (Tropic.Pack.spot (Nat.pow 6506851 3)) q74 :); (Tropic.Lin.finish q14 q34 false q16 false (Tropic.Pack.spot (Nat.pow 6506851 2))
     (Tropic.spot_intro q14 q34 2 q16 6506851 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 3)) (Tropic.Pack.spot (Nat.pow 6506851 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6506851 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 9)) (Tropic.Pack.spot (Nat.pow 6506851 3)))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q75) 0 (@Tropic.checked q14 q34 _ 6506851 rfl rfl) q80 :) :);
     have q84 := (fun (q69 : ¬Tropic.Good q14 false false (Tropic.Op.sub q14 q16 q15)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q80 (Tropic.Op.maxComp q14 q15 q17 q69) :); have q85 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q84) :); have q86 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q14 q34 8 _ 6506851 rfl rfl) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6506851 9)) q68
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 8))) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q66) _ q87 :); have q136 := (fun (q133 : Tropic.Good q14 true true q18) =>
     have q134 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q14 q15 q17) q133 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q80 q134 :) :); have q138 := (fun (q12 : ¬Tropic.Promo q14 true q18 q21) =>
     have q89 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q34 0 q21 6506851 rfl rfl) q12 :); have q90 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 0))) q89 2 :);
     have q95 := (Tropic.Lin.plus _ _ _ _ _ q90 _ (Tropic.Lin.plus _ _ _ _ _ q92 _ q94) :); have q132 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q88 _ q95) _ q131 :); (Tropic.Lin.finish q14 q34 true q18 true (Tropic.Pack.spot
     (Nat.pow 6506851 3)) (@Tropic.spot_intro q14 _ 3 q18 6506851 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 6506851 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 5)) 1000000))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 6))
     (Tropic.Pack.spot (Nat.pow 6506851 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 8)) (Tropic.Pack.spot (Nat.pow 6506851 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 3)) (Tropic.Pack.spot (Nat.pow 6506851 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6506851 2))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6506851 11)) 100)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 12)) (Tropic.Pack.spot (Nat.pow 6506851 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6506851 13)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 14)) (Tropic.Pack.spot (Nat.pow 6506851 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6506851 0))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6506851 16)) 2)))) 1202))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6506851 18)) 2))) 248798) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 15)) (Tropic.Pack.spot (Nat.pow 6506851 17))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6506851 19)))) 1202) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 20)) (Tropic.Pack.spot (Nat.pow 6506851 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 21)))) 1202)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 21)) 2))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 13)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6506851 22)) (Tropic.Pack.spot (Nat.pow 6506851 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6506851 25)) (Tropic.Pack.spot (Nat.pow 6506851 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 7)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6506851 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 5)) 4)))) 250000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 17))
     (Tropic.Pack.spot (Nat.pow 6506851 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 27))))) 250000)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6506851 27)) (Tropic.Pack.spot (Nat.pow 6506851 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 29))))) 250000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 30)) (Tropic.Pack.spot (Nat.pow 6506851 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 26))))) 250000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 21)) 6)))) 200))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 28)) 4)))) 200) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6506851 31)) (Tropic.Pack.spot (Nat.pow 6506851 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 33)))) 200) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6506851 34)) (Tropic.Pack.spot (Nat.pow 6506851 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 11)))) 200)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6506851 9)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6506851 8))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 0))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 14)) 2) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 6506851 16)) 247596)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 18)) 497596) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6506851 20))) 1202) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 25))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6506851 28)) 249200) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6506851 30)) 250000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6506851 34))) 200))))) q132 0 (@Tropic.checked q14 q34 _ 6506851 rfl rfl) q136 :) :); have q139 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q138) :); have q140 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q80 :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q34 1 q23 6506851 rfl rfl) _ _
     (Tropic.spot_intro q14 q34 2 q16 6506851 rfl rfl) (Classical.byContradiction q78) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.rootMark q14 q77) :); have q142 := (Tropic.Mag.plus _ _ _ _ q141 _ (@Tropic.Mag.plus q14 q34 q77 _
     (@Tropic.Mag.weak q14 q34 q77 q71 q16 _ (Tropic.spot_intro q14 q34 2 q16 6506851 rfl rfl) q18 _ (Tropic.spot_intro q14 q34 3 q18 6506851 rfl rfl) (Classical.byContradiction q82) q80 (@Tropic.Mag.twoMark q14 q77)) _
     (@Tropic.Mag.weak q14 q34 q77 q71 q18 _ (Tropic.spot_intro q14 q34 3 q18 6506851 rfl rfl) q21 _ (Tropic.spot_intro q14 q34 0 q21 6506851 rfl rfl) q139 q140 (@Tropic.Mag.twoMark q14 q77))) :);
     have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q34 0 q21 6506851 rfl rfl) _ _ (Tropic.spot_intro q14 q34 1 q23 6506851 rfl rfl) q79 (Tropic.Step.cmp_link _ q71 _ _ q139 q140) _ q142 q143 :);
     (Tropic.Mag.finish _ _ q144 :)
   exact Classical.byContradiction q145)

end Hinge

theorem Mix.Mild.equiv {I I' J : NSA.Obj.{0}} [Testable I] [Nonempty I]
    [Testable I'] [Nonempty I'] [Testable J] [Nonempty J]
    {p : Net I J} {p' : Net I' J} {c : Clock G}
    (m : Mix.Mild c V p) (e : HEquiv I I')
    (eq : ∀ j i, p' j (e i) = e (p j i)) : Mix.Mild c V p' := by
  intro F l v
  rw [←variance_equiv (l := by exact fun I => l I) e F,←edge_equiv (l := by exact fun I => l I) e p' p eq F]
  exact m _ (by exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I') (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I') e) J) ‹Plot x›))) (fun _ => v _)

end OAI.NumberTheory.EllipticRank.SAM
