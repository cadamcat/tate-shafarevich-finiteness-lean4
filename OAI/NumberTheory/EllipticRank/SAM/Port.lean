-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Clock
public import OAI.NumberTheory.EllipticRank.SAM.Balance
public import OAI.NumberTheory.RankCircuits.SQ.RawPts

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX.Obj

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {I J : NSA.Obj.{0}}

/-- An internal permutation net. Vertices I, seed J. -/
abbrev Net (I J : NSA.Obj.{0}) := J ⟶ᵢ HPerm I

section
variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]

def variance (F : I → V.Flag) := ravg fun i => ravg fun i' => (F i).d (F i') ^ 2
def edge (p : Net I J) (F : I → V.Flag) :=
  ravg fun j => ravg fun i => (F i).d (F (p j i)) ^ 2

theorem legal_variance : Legal (@variance G kx C) := by unfold variance; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app
                                                          (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                          (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 i)))) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => x_3
                                                          (ieval r_3 i))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app
  (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (plot_proof
  fun i => instHFiniteOfTestable)) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 i)))) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Scale.legal_pow 2 J_6) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6)
  (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
  (plot_id J_6))))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) (Plot.app (Plot.asLegal ‹Plot x_5› J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›))))
theorem legal_edge : Legal (@edge G kx C) := by unfold edge; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                  fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => plot_fun fun J_8 r_7 x_8 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_8) (Plot.app
                                                  (Plot.asLegal ‹Plot x_2› J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8)
                                                  (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i)))))) (plot_proof
                                                  fun i => instHFiniteOfTestable)) (plot_proof fun i => x_6 (ieval r_6 (ieval r_7 i)))) (plot_fun fun J_9 r_8 x_9 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_9)
  (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9)
  (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 i))))))))
  (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => x_5 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 i)))))) (plot_fun fun J_10 r_9 x_10 a => Plot.app (Scale.legal_pow 2 J_10) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_10)
  (Plot.app (Plot.asLegal ‹Plot x› J_10) (Plot.app (legal_ieval_const r J_10) (Plot.app (legal_ieval_const r_1 J_10) (Plot.app (legal_ieval_const r_2 J_10) (Plot.app (legal_ieval_const r_3 J_10) (Plot.app (legal_ieval_const r_4 J_10)
  (Plot.app (legal_ieval_const r_5 J_10) (Plot.app (legal_ieval_const r_6 J_10) (Plot.app (legal_ieval_const r_7 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10))))))))))))) (Plot.app
  (Plot.app (Plot.asLegal ‹Plot x_8› J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10)))) ‹Plot x_10›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_8› J_10) (Plot.app
  (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2)
  (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_10) (Plot.app (Plot.asLegal ‹Plot x_1› J_10) (Plot.app
  (legal_ieval_const r_1 J_10) (Plot.app (legal_ieval_const r_2 J_10) (Plot.app (legal_ieval_const r_3 J_10) (Plot.app (legal_ieval_const r_4 J_10) (Plot.app (legal_ieval_const r_5 J_10) (Plot.app (legal_ieval_const r_6 J_10) (Plot.app
    (legal_ieval_const r_7 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10)
    (plot_id J_10)))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_10) (Plot.app (legal_ieval_const r_1 J_10) (Plot.app (legal_ieval_const r_2 J_10) (Plot.app (legal_ieval_const r_3 J_10) (Plot.app (legal_ieval_const r_4 J_10) (Plot.app (legal_ieval_const r_5 J_10) (Plot.app (legal_ieval_const r_6 J_10) (Plot.app (legal_ieval_const r_7 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10)))))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_10) (Plot.app (Plot.asLegal ‹Plot x_2› J_10) (Plot.app (legal_ieval_const r_2 J_10) (Plot.app (legal_ieval_const r_3 J_10) (Plot.app (legal_ieval_const r_4 J_10) (Plot.app (legal_ieval_const r_5 J_10) (Plot.app (legal_ieval_const r_6 J_10) (Plot.app (legal_ieval_const r_7 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10))))))))))) (Transfer.Prog.plot_readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_10) (Plot.app (Plot.asLegal ‹Plot x_1› J_10) (Plot.app (legal_ieval_const r_1 J_10) (Plot.app (legal_ieval_const r_2 J_10) (Plot.app (legal_ieval_const r_3 J_10) (Plot.app (legal_ieval_const r_4 J_10) (Plot.app (legal_ieval_const r_5 J_10) (Plot.app (legal_ieval_const r_6 J_10) (Plot.app (legal_ieval_const r_7 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10)))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_10) (Plot.app (legal_ieval_const r_1 J_10) (Plot.app (legal_ieval_const r_2 J_10) (Plot.app (legal_ieval_const r_3 J_10) (Plot.app (legal_ieval_const r_4 J_10) (Plot.app (legal_ieval_const r_5 J_10) (Plot.app (legal_ieval_const r_6 J_10) (Plot.app (legal_ieval_const r_7 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10)))))))))))))) (Plot.app (Plot.asLegal ‹Plot x_7› J_10) (Plot.app (legal_ieval_const r_7 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10)))))) (Plot.app (Plot.asLegal ‹Plot x_9› J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10))))) ‹Plot x_10›))))))

/-- Poincaré inequality on flags, up to negligible additive errors. -/
def Expands (d : G.R) (V : C.Obj) (p : Net I J) : Prop :=
  ∀ (F : I → V.Flag), Legal F → (∀ i, (F i).Within 0 1) →
    variance F ≤ₐ[d] 100 * edge p F
end

/-- Some short-seeded expanding permutation net exists.

Geo target: **failure** of this property. Thus in XTR one can
extract a non-expansion witness for a net of one's choice.
-/
def Port (c : Clock G) (V : C.Obj) : Prop :=
  ∃ (I J : NSA.Obj.{0}) (_ : Testable I) (_ : Testable J)
    (_ : Nonempty I) (_ : Nonempty J)
    (h s : ℕˢ), 2^50 ≤ h ∧ h ≤ c.q ∧ 2^40 * s ≤ h ∧
      hcard I = 2^h ∧ hcard J = 2^s ∧
      ∃ p : Net I J, Expands c.d V p

end OAI.NumberTheory.EllipticRank.SAM
