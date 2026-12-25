-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Grain
public import OAI.NumberTheory.EllipticRank.XTR.Current.Power

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

open scoped Classical

variable {I J : NSA.Obj.{0}}

def toss (g : I → HPerm Vertex) (h : J → HPerm Vertex)
    (z : SumSeed I J) : HPerm Vertex :=
  if ifst z = std false then g (ifst (isnd z)) else h (isnd (isnd z))

variable {X : Vertex → V.Flag} (lx : Legal X) {g : I → HPerm Vertex} {h : J → HPerm Vertex}

theorem toss_legal (lg : Legal g) (lh : Legal h) : Legal (toss g h) := by unfold toss; exact fun I_1 => plot_fun fun J_1 r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto Bit J_1)) (Transfer.Prog.plot_read
                                                                            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                            (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                            Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (I ×ᵢ J)) J_1) ‹Plot x›))) (legal_auto (std false) J_1)) (Plot.app (lg J_1) (Transfer.Prog.plot_read
                                                                            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                            (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                            Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
                                                                            (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                            (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit)
                                                                            (I ×ᵢ J)) J_1) ‹Plot x›))))) (Plot.app (lh J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
  (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit)
  (I ×ᵢ J)) J_1) ‹Plot x›)))))

include lx

set_option maxHeartbeats 4000000 in
theorem toss_cost [Nonempty I] [Nonempty J] [Testable I] [Testable J]
    (lg : Legal g) (lh : Legal h) :
    ravg (fun z => cost X (toss g h z)) =
    (ravg (fun i => cost X (g i)) + ravg (fun j => cost X (h j)))/2 := by
  unfold toss
  have a : (std true : Bit) ≠ std false := by (suffices q0 : ¬true = false from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                                  have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                                  have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q2)
                                                  exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide
  rw [ravg_pair (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J_1) (legal_auto V J_1)) (legal_auto Vertex J_1)) (plot_proof fun i => instTestableOfAir Vertex))
                            (plot_proof fun i => tape_nonempty Row)) (lx J_1)) (plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto Bit J_1)) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (I ×ᵢ J)) J_1) ‹Plot x›))) (legal_auto (std false) J_1)) (Plot.app (lg J_1)
    (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (I ×ᵢ J)) J_1) ‹Plot x›))))) (Plot.app (lh J_1) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
    (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (I ×ᵢ J)) J_1) ‹Plot x›))))))) _, ravg_bit
    (h := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (I ×ᵢ J) J_1)) (plot_proof fun i => testable_prod I J)) (plot_proof fun i => instHFiniteOfTestable))
               (plot_proof fun i => instNonemptyElProdObj)) (plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J_2) (legal_auto V J_2)) (legal_auto Vertex J_2)) (plot_proof fun i =>
    instTestableOfAir Vertex)) (plot_proof fun i => tape_nonempty Row)) (lx J_2)) (plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2) (legal_auto Bit J_2)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (I ×ᵢ J)) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (I ×ᵢ J)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›))))) (legal_auto (std false) J_2)) (Plot.app (lg J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (I ×ᵢ J)) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (I ×ᵢ J)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›))))))) (Plot.app (lh J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (I ×ᵢ J)) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (I ×ᵢ J)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›)))))))))) _]
  simp only [ifst_ipair,isnd_ipair,if_true, if_neg a]
  congr 2
  all_goals rw [ravg_pair (hf := by first
                                 | exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J_1) (legal_auto V J_1)) (legal_auto Vertex J_1)) (plot_proof fun i => instTestableOfAir Vertex)) (plot_proof fun i => tape_nonempty Row)) (lx J_1)) (Plot.app (lg J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›)))
                                 | exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J_1) (legal_auto V J_1)) (legal_auto Vertex J_1)) (plot_proof fun i => instTestableOfAir Vertex)) (plot_proof fun i => tape_nonempty Row)) (lx J_1)) (Plot.app (lh J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›)))) _]; simp

/-- Roster of row gates indexed by columns (the index need not specify
any support). -/
abbrev File := Col ⟶ᵢ HPerm (Packet Col)

/-- Mix column permutations, file gates (applied in parallel on rows),
and refreshes by flipping one fixed column on one piece. -/
def gen (i : Col) (f : File) : Gen → HPerm Vertex :=
  toss ren (toss (fun c => align (f c)) (fun z => grain i (ifst z) (isnd z)))

omit lx in
theorem gen_legal (i : Col) (f : File) : Legal (gen i f) :=
  toss_legal (by exact fun I => Plot.app (Plot.app (legal_ren I) (legal_auto Col I)) (legal_auto Row I)) (toss_legal
    (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool))) (fun ρ => (ρ.1.1.2 → ρ.1.2 → Bool) ≃ (ρ.1.1.2 → ρ.1.2 → Bool)) (fun ρ => Equiv.arrowCongr
          (Equiv.refl ρ.1.1.2) ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Row) Col) J) (Plot.app (legal_ieval_const f J) ‹Plot x›)))
    (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) × Fin ρ.1.1.2) × (Fin ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm
          (Fin ρ.1.1.1.1.2 × Fin ρ.1.1.1.2 → Fin ρ.1.1.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r k => if k = ρ.1.1.2 ∧ r.1 = ρ.1.2 then ρ.2 r.2 else false) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) × Fin ρ.1.1.2) (fun ρ => Fin ρ.1.1.2 → Bool) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) (fun ρ => Fin ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Fin ρ.1.1.2) Col (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty cols) chunks) height) i) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Piece) (Packet Depth)) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Piece) (Packet Depth)) J) ‹Plot x›)))))

theorem split [Breeze G] (i : Col) (f : File) {p : G.R}
    (m : ravg (fun z => cost X (gen i f z)) ≤ p) :
    (∀ q, cost X (ren q) ≤ 8 * p) ∧
    (∀ c, cost X (align (f c)) ≤ G.res cols * (4 * p)) ∧
    (∀ j b, cost X (single j b) ≤ G.res chunks * (200 * p)) := by
  let r q := cost X (ren q)
  let a c := cost X (align (f c))
  let k j := ravg fun q => cost X (grain i j q)
  have M : (ravg r + (ravg a + ravg k)/2)/2 ≤ p := by
    unfold gen at m
    rw [toss_cost lx (by exact fun I => Plot.app (Plot.app (legal_ren I) (legal_auto Col I)) (legal_auto Row I)) (toss_legal
      (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool))) (fun ρ => (ρ.1.1.2 → ρ.1.2 → Bool) ≃ (ρ.1.1.2 → ρ.1.2 → Bool)) (fun ρ => Equiv.arrowCongr
            (Equiv.refl ρ.1.1.2) ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Row) Col) J) (Plot.app (legal_ieval_const f J) ‹Plot x›)))
      (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) × Fin ρ.1.1.2) × (Fin ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm
            (Fin ρ.1.1.1.1.2 × Fin ρ.1.1.1.2 → Fin ρ.1.1.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r k => if k = ρ.1.1.2 ∧ r.1 = ρ.1.2 then ρ.2 r.2 else false) (Transfer.Prog.plot_push
      ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) × Fin ρ.1.1.2) (fun ρ => Fin ρ.1.1.2 → Bool) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) (fun ρ => Fin ρ.1.1.2) (legal_auto
      (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Fin ρ.1.1.2) Col (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty cols) chunks) height) i) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty Piece) (Packet Depth)) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty Piece) (Packet Depth)) J) ‹Plot x›))))),
      toss_cost lx (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool))) (fun ρ => (ρ.1.1.2 → ρ.1.2 → Bool) ≃ (ρ.1.1.2 → ρ.1.2 → Bool)) (fun ρ =>
                         Equiv.arrowCongr (Equiv.refl ρ.1.1.2) ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Row) Col) J) (Plot.app (legal_ieval_const f J) ‹Plot x›)))
        (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) × Fin ρ.1.1.2) × (Fin ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm
              (Fin ρ.1.1.1.1.2 × Fin ρ.1.1.1.2 → Fin ρ.1.1.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r k => if k = ρ.1.1.2 ∧ r.1 = ρ.1.2 then ρ.2 r.2 else false) (Transfer.Prog.plot_push
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) × Fin ρ.1.1.2) (fun ρ => Fin ρ.1.1.2 → Bool) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) (fun ρ => Fin ρ.1.1.2)
        (legal_auto (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Fin ρ.1.1.2) Col (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
        (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty cols) chunks) height) i) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
        (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Piece) (Packet Depth)) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Piece) (Packet Depth)) J) ‹Plot x›)))), ravg_pair
        (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J) (legal_auto V J)) (legal_auto Vertex J)) (plot_proof fun i => instTestableOfAir Vertex)) (plot_proof fun i =>
                    tape_nonempty Row)) (lx J)) (Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) × Fin ρ.1.1.2) × (Fin ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm
        (Fin ρ.1.1.1.1.2 × Fin ρ.1.1.1.2 → Fin ρ.1.1.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r k =>
        if k = ρ.1.1.2 ∧ r.1 = ρ.1.2 then ρ.2 r.2 else false) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) × Fin ρ.1.1.2) (fun ρ => Fin ρ.1.1.2 → Bool) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) (fun ρ => Fin ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Fin ρ.1.1.2) Col (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty cols) chunks) height) i) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Piece) (Packet Depth)) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Piece) (Packet Depth)) J) ‹Plot x›))))) (fun z => cost X (grain i (ifst z) (isnd z)))] at m
    simpa using m
  have r0 : 0 ≤ ravg r := by unfold r; (suffices q0 : ∀ (i : NSA.Obj.El (HPerm Col)), 0 ≤ cost X (ren i) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q1 := @instTestableOfAir _ (@instAirHPermOfSmallRoot _ instSmallRootCol)
                                           let q2 := HPerm Col
                                           have q3 := @instHFiniteHEquiv _ _ (instHFiniteHFin cols) (instHFiniteHFin cols)
                                           let q4 := HDist.measure (HDist.unif q2)
                                           have q5 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q4 q1)
                                           have q12 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                           have q13 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                           have q14 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q13)
                                           have q15 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q12 q14)
                                           have q24 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El q2) (q8 : Plot q7) => have q9 := (Plot.app (@legal_cost G κ C q6) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q6) :);
                                             have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Vertex q6 :); have q16 := (plot_proof (fun (q11 : NSA.Obj.El q6.obj) => q15) :);
                                             have q17 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q9 q10) (fun (q11 : NSA.Obj.El q6.obj) => q15) q16 :); have q19 := (fun (q18 : NSA.Obj.El q6.obj) => @tape_nonempty Col Row :);
                                             have q20 := (@Plot.app _ _ _ _ _ _ _ _ q17 q19 (plot_proof q19) :); have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Col q6 :); have q22 := (@legal_auto _ _ _
                                             (NSA.instAllLegalEl (GermKit.U.standard Type)) Row q6 :); have q23 := (Plot.app (Plot.app (Plot.app (legal_ren q6) q21) q22) q8 :); (Plot.app (Plot.app q20 (lx q6)) q23 :)
                                           have q25 := @tape_nonempty Col Row
                                           have q26 := @legal_fun (NSA.Obj.El q2) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q2) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                             (fun i => cost X (ren i)) q24
                                           have q27 := @HMeasure.slim_of_testable _ q4 q1
                                           have q28 := @instModMassMeasure q2 G (HDist.unif q2)
                                           have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q2) ravg (instSummatorRElReval q4) (fun i => cost X (ren i)) q26
                                           have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q27 q28 _ (@instSupportSupp q2 q4)
                                           have q31 := @Scale.instIsStrictOrderedRingR G
                                           exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (@Display.probability _ _ _ _ _ _ q5 0 rfl) q29 True.intro q0)); intro; exact cost_nonneg lx _
  have a0 : 0 ≤ ravg a := by unfold a; (suffices q0 : ∀ (i : NSA.Obj.El Col), 0 ≤ cost X (align (ieval f i)) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q1 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootCol)
                                           have q2 := instHFiniteHFin cols
                                           have q3 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Col)) q1
                                           have q4 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q3) 0 rfl
                                           have q11 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                           have q12 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                           have q13 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q12)
                                           have q14 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q11 q13)
                                           have q22 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                           have q27 := fun (q5 : Probe) (q6 : NSA.Obj.El q5.obj → NSA.Obj.El Col) (q7 : Plot q6) => have q8 := (Plot.app (@legal_cost G κ C q5) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q5) :);
                                             have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Vertex q5 :); have q15 := (plot_proof (fun (q10 : NSA.Obj.El q5.obj) => q14) :);
                                             have q16 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q8 q9) (fun (q10 : NSA.Obj.El q5.obj) => q14) q15 :); have q18 := (fun (q17 : NSA.Obj.El q5.obj) => @tape_nonempty Col Row :);
                                             have q19 := (@Plot.app _ _ _ _ _ _ _ _ q16 q18 (plot_proof q18) :); have q21 := (fun (q20 : NSA.Obj.El q5.obj) => @align._proof_1 Col Row (ieval f (q6 q20)) :); have q23 := (@legal_auto _ _ _ q22
                                             (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Row) Col) q5 :);
                                             have q24 := (Plot.app (@legal_ieval_const Col (HPerm (Packet Col)) f q5) q7 :); have q25 := (Transfer.Prog.plot_push _ (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) q23 q24 :);
                                             (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q19 (lx q5)) (fun i => align (ieval f (q6 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q25) :)
                                           have q28 := @tape_nonempty Col Row
                                           have q29 := @legal_fun (NSA.Obj.El Col) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Col) (fun x =>
                                             Scale.instLawRWitnessInternalSpaceDyn G) (fun i => cost X (align (ieval f i))) q27
                                           have q30 := @instModMassMeasure Col G (HDist.unif Col)
                                           have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Col) ravg (instSummatorRElReval (HDist.measure (HDist.unif Col))) (fun i => cost X (align (ieval f i))) q29
                                           have q32 := @instSupportSupp Col (HDist.measure (HDist.unif Col))
                                           have q33 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q3 q30 _ q32
                                           have q34 := @Scale.instIsStrictOrderedRingR G
                                           exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q4 q31 True.intro q0)); intro; exact cost_nonneg lx _
  have k0 : 0 ≤ ravg k := by unfold k; (suffices q0 : ∀ (i_1 : NSA.Obj.El Piece), 0 ≤ ravg fun q => cost X (grain i i_1 q) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q1 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootPiece)
                                           have q2 := instHFiniteHFin chunks
                                           let q3 := HDist.measure (HDist.unif Piece)
                                           have q4 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q3 q1)
                                           have q10 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                           have q11 := @instAirArrOfSmallRoot _ _ instSmallRootDepth (@instAirOfSmallRoot _ q10)
                                           have q15 := @instHFiniteArr _ _ (instHFiniteHFin height) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                           have q29 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                           have q30 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q10)
                                           have q31 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q29 q30)
                                           have q39 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2)))
                                           have q46 := @tape_nonempty Col Row
                                           have q48 := fun (q5 : Probe) (q6 : NSA.Obj.El q5.obj → NSA.Obj.El Piece) (q7 : Plot q6) => have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Packet Depth) q5 :);
                                             have q12 := (fun (q9 : NSA.Obj.El q5.obj) => @instTestableOfAir _ q11 :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q5) q8) q12 (plot_proof q12) :);
                                             have q16 := (plot_proof (fun (q14 : NSA.Obj.El q5.obj) => q15) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun (q14 : NSA.Obj.El q5.obj) => q15) q16 :); have q19 := (fun
                                             (q18 : NSA.Obj.El q5.obj) => @packet_nonempty Depth :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ q17 q19 (plot_proof q19) :); have q45 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q5.obj))
                                             (q23 : NSA.Obj.El q21.obj → NSA.Obj.El (Packet Depth)) (q24 : Plot q23) => have q25 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q21 :); have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                             (GermKit.U.standard Type)) Vertex q21 :); have q27 := (Plot.app (Plot.app (@legal_cost G κ C q21) q25) q26 :); have q32 := (plot_proof (fun (q28 : NSA.Obj.El q21.obj) => q31) :);
                                             have q33 := (@Plot.app _ _ _ _ _ _ _ _ q27 (fun (q28 : NSA.Obj.El q21.obj) => q31) q32 :); have q35 := (fun (q34 : NSA.Obj.El q21.obj) => @tape_nonempty Col Row :);
                                             have q36 := (@Plot.app _ _ _ _ _ _ _ _ q33 q35 (plot_proof q35) :); have q38 := (fun (q37 : NSA.Obj.El q21.obj) => grain._proof_1 i (q6 (ieval q22 q37)) (q23 q37) :);
                                             have q40 := (@legal_auto _ _ _ q39 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Fin ρ.1.1.2) Col (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ)
                                             (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty cols) chunks) height) i) q21 :);
                                             have q41 := (Plot.app (@legal_ieval_const q21.obj q5.obj q22 q21) (plot_id q21) :); have q42 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.1.2) q40 (Plot.app (Plot.asLegal q7 q21) q41) :);
                                             have q43 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.1.2 → Bool) q42 q24 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q36 (lx q21)) (fun i_1 => grain i (q6 (ieval q22 i_1)) (q23 i_1))
                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q43) :) :); have q47 := (@plot_fun q5 (fun i => NSA.Obj.El (Packet Depth)) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn))
                                             (fun i => instLawElInternalSpaceDyn (Packet Depth)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 q => cost X (grain i (q6 i_1) q)) q45 :); (Plot.app q20 q47 :)
                                           have q49 := @packet_nonempty Depth
                                           have q50 := @legal_fun (NSA.Obj.El Piece) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Piece) (fun x =>
                                             Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun q => cost X (grain i i_1 q)) q48
                                           have q51 := @HMeasure.slim_of_testable _ q3 q1
                                           have q52 := @instModMassMeasure Piece G (HDist.unif Piece)
                                           have q53 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Piece) ravg (instSummatorRElReval q3) (fun i_1 => ravg fun q => cost X (grain i i_1 q)) q50
                                           have q54 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q51 q52 _ (@instSupportSupp Piece q3)
                                           have q55 := @Scale.instIsStrictOrderedRingR G
                                           exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (@Display.probability _ _ _ _ _ _ q4 0 rfl) q53 True.intro q0)); intro; 
                                                         (suffices q0 : (by rename_i qi1; exact (∀ (i_1 : NSA.Obj.El (Packet Depth)), 0 ≤ cost X (grain i qi1 i_1)) : Prop) from (by
                                                             rename_i qi1
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             have q1 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                                             have q2 := @instAirArrOfSmallRoot _ _ instSmallRootDepth (@instAirOfSmallRoot _ q1)
                                                             let q3 := Packet Depth
                                                             have q4 := @instHFiniteArr _ _ (instHFiniteHFin height) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                             have q5 := @packet_nonempty Depth
                                                             let q6 := HDist.measure (HDist.unif q3)
                                                             have q7 := @HMeasure.slim_of_testable _ q6 (@instTestableOfAir _ q2)
                                                             have q8 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q7) 0 rfl
                                                             have q15 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                                             have q16 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q1)
                                                             have q17 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q15 q16)
                                                             have q25 := NSA.instAllLegalEl (fixed (Option ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) × Fin ρ.1.1.2)))
                                                             have q29 := fun (q9 : Probe) (q10 : NSA.Obj.El q9.obj → NSA.Obj.El q3) (q11 : Plot q10) => have q12 := (Plot.app (@legal_cost G κ C q9) (@legal_auto _ _ _
                                                               (@Obj.instAllLegal G κ C) V q9) :); have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Vertex q9 :); have q18 := (plot_proof (fun
                                                               (q14 : NSA.Obj.El q9.obj) => q17) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q12 q13) (fun (q14 : NSA.Obj.El q9.obj) => q17) q18 :); have q21 := (fun
                                                               (q20 : NSA.Obj.El q9.obj) => @tape_nonempty Col Row :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ q19 q21 (plot_proof q21) :); have q24 := (fun (q23 : NSA.Obj.El q9.obj) =>
                                                               grain._proof_1 i qi1 (q10 q23) :); have q26 := (@legal_auto _ _ _ q25 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Fin ρ.1.1.2) (fun ρ =>
                                                               Fin ρ.1.1.2) Piece (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Fin ρ.1.1.2) Col (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ)
                                                               (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                               (fixed ℕ) Transfer.Prog.empty cols) chunks) height) i) qi1) q9 :); have q27 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.1.2 → Bool) q26 q11 :);
                                                               (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q22 (lx q9)) (fun i_1 => grain i qi1 (q10 i_1)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q27) :)
                                                             have q30 := @tape_nonempty Col Row
                                                             have q31 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x =>
                                                               Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => cost X (grain i qi1 i_1)) q29
                                                             have q32 := @instModMassMeasure q3 G (HDist.unif q3)
                                                             have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q6) (fun i_1 => cost X (grain i qi1 i_1)) q31
                                                             have q34 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q7 q32 _ (@instSupportSupp q3 q6)
                                                             have q35 := @Scale.instIsStrictOrderedRingR G
                                                             exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q8 q33 True.intro q0)); intro; exact cost_nonneg lx _
  have p0 : 0 ≤ p := by linarith only [M,r0,a0,k0]
  have u := Breeze.le (G := G)
  have R q : cost X (ren q) ≤ 8 * p := by
    obtain ⟨l,e⟩ : ∃ l : HPerm (HPerm Col), ∀ g, l g = q * g := by
      (suffices qqq0 : ∀ (capture : ℕ) (q : Fin capture ≃ Fin capture), ∃ (l : Fin capture ≃ Fin capture ≃ (Fin capture ≃ Fin capture)), ∀ (g : Fin capture ≃ Fin capture), DFunLike.coe l g = Equiv.trans g q from (by
          set_option backward.isDefEq.respectTransparency false in
          let qq4 := GermKit.U.standard Type
          let qq13 := HPerm Col
          have qq56 := fun (qq1 : ShelfModel.Stage) => have qq54 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 cols qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ qq2
            (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq5 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Col _ (fun i => Fin (qq2 i))
            (@Transfer.Prog.models_empty qq1) qq6 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Col _ (fun i => Fin (qq2 i)) qq7 qq6 :); have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq8 :);
            have qq53 := (fun (qq10 : Reidx qq1) (qq11 : (i : ShelfModel.Sample) → Fin (qq2 (qq10.run i)) ≃ Fin (qq2 (qq10.run i))) (qq12 : Rep qq10.stage q qq11) => have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Col _
            (fun i => Fin (qq2 (qq10.run i))) (@Transfer.Prog.models_empty qq10.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq10.stage)
            (@Rep.reidx qq1 _ _ _ qq2 qq3 qq10))) :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Col _ (fun i => Fin (qq2 (qq10.run i))) qq14 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq10.stage) (@Rep.reidx qq1 _ _ _ qq2 qq3 qq10))) :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq15 :); have qq17 := (Transfer.Prog.models_push _
            (fun ρ => Type) qq4 _ qq13 _ (fun i => Fin (qq2 (qq10.run i)) ≃ Fin (qq2 (qq10.run i))) (@Transfer.Prog.models_empty qq10.stage) qq16 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq13 _ (fun i => Fin (qq2
            (qq10.run i)) ≃ Fin (qq2 (qq10.run i))) qq17 qq16 :); have qq19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq18 :); have qq48 := (fun (qq20 : NSA.Obj.El (HPerm qq13)) (qq21 : Reidx qq10.stage)
            (qq22 : (i : ShelfModel.Sample) → Fin (qq2 (qq10.run (qq21.run i))) ≃ Fin (qq2 (qq10.run (qq21.run i))) ≃ (Fin (qq2 (qq10.run (qq21.run i))) ≃ Fin (qq2 (qq10.run (qq21.run i))))) (qq23 : Rep qq21.stage qq20 qq22) =>
            have qq24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => qq2 (qq10.run (qq21.run i))) (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx (Rep.reidx qq3 qq10) qq21) :);
            have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq24 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Col _ (fun i => Fin (qq2 (qq10.run (qq21.run i))))
            (@Transfer.Prog.models_empty qq21.stage) qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Col _ (fun i => Fin (qq2 (qq10.run (qq21.run i)))) qq26 qq25 :); have qq28 := (Transfer.Prog.rep_readType _
            (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq27 :); have qq46 := (fun (qq29 : NSA.Obj.El qq13) (qq30 : Reidx qq21.stage) (qq31 : (i : ShelfModel.Sample) → Fin (qq2 (qq10.run (qq21.run (qq30.run i)))) ≃ Fin (qq2 (qq10.run (qq21.run
            (qq30.run i))))) (qq32 : Rep qq30.stage qq29 qq31) => have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Col _ (fun i => Fin (qq2 (qq10.run (qq21.run (qq30.run i))))) (@Transfer.Prog.models_empty qq30.stage)
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq30.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq10) qq21) qq30))) :);
            have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Col _ (fun i => Fin (qq2 (qq10.run (qq21.run (qq30.run i))))) qq33 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
            (@Transfer.Prog.models_empty qq30.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq10) qq21) qq30))) :); have qq35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq34 :);
            have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq13 _ (fun i => Fin (qq2 (qq10.run (qq21.run (qq30.run i)))) ≃ Fin (qq2 (qq10.run (qq21.run (qq30.run i))))) (@Transfer.Prog.models_empty qq30.stage) qq35 :);
            have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq13 _ (fun i => Fin (qq2 (qq10.run (qq21.run (qq30.run i)))) ≃ Fin (qq2 (qq10.run (qq21.run (qq30.run i))))) qq36 qq35 :);
            have qq38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv qq13 qq13) _ qq20 _ (fun i => qq22 (qq30.run i)) qq37 (@Rep.reidx _ _ _ qq20 qq22 qq23 qq30) :); have qq39 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) qq13 _ qq29 _ qq31 qq38 qq32 :); have qq40 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 qq13 qq13 qq20 qq29) _ qq39 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Col _ (fun i => Fin
            (qq2 (qq10.run (qq21.run (qq30.run i))))) qq34 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq30.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
            (Rep.reidx qq3 qq10) qq21) qq30))) :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv Col Col) _ qq29 _ qq31 qq41 qq32 :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2)
            (HEquiv Col Col) _ q _ (fun i => qq11 (qq21.run (qq30.run i))) qq42 (@Rep.reidx _ qq13 _ q _ (@Rep.reidx _ qq13 _ q qq11 qq12 qq21) qq30) :); have qq44 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hetrans._proof_1 Col Col Col qq29 q) _ qq43 :); (Transfer.tr_eq _ _ (HEquiv.eval qq20 qq29) (q * qq29) _ _ qq40 qq44 :) :); (@Transfer.tr_all qq21.stage qq13 (fun i => Fin (qq2 (qq10.run (qq21.run i))) ≃ Fin (qq2 (qq10.run
            (qq21.run i)))) (fun g => HEquiv.eval qq20 g = q * g) (fun i g => DFunLike.coe (qq22 i) g = Equiv.trans g (qq11 (qq21.run i))) qq28 qq46 :) :); have qq49 := (@Transfer.tr_ex qq10.stage (HPerm qq13) (fun i => Fin (qq2
            (qq10.run i)) ≃ Fin (qq2 (qq10.run i)) ≃ (Fin (qq2 (qq10.run i)) ≃ Fin (qq2 (qq10.run i)))) (fun l => ∀ (g : NSA.Obj.El qq13), HEquiv.eval l g = q * g) (fun i l => ∀ (g : Fin (qq2 (qq10.run i)) ≃ Fin (qq2
            (qq10.run i))), DFunLike.coe l g = Equiv.trans g (qq11 i)) qq19 qq48 :); have qq51 := (fun (qq50 : ShelfModel.Sample) => qqq0 (qq2 (qq10.run qq50)) (qq11 qq50) :); (Transfer.doneBase qq10.stage _
            (Transfer.finish _ _ qq49 qq51) :) :); (Transfer.discharge _ _ qq13 _ _ qq9 qq53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq54 :)
          exact Transfer.doneClose _ _ qq56); clear q; intro capture q)
      exact ⟨⟨fun g => g.trans q, fun g => g.trans q.symm, by intro; ext; simp,
        by intro; ext; simp⟩, fun _ => rfl⟩
    refine (cost_shift (lg := by exact fun I => Plot.app (Plot.app (legal_ren I) (legal_auto Col I)) (legal_auto Row I)) lx ren l (ren q) (by intro; rw [e,ren_mul])).trans ?_
    change 4 * ravg r ≤ _
    linarith only [M,a0,k0]
  refine ⟨R, fun c => ?_, fun j b => ?_⟩
  · have := lift_small G Col
    apply (Scale.single_le_sum (f := a) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J) (legal_auto V J)) (legal_auto Vertex J)) (plot_proof fun i =>
                                              instTestableOfAir Vertex)) (plot_proof fun i => tape_nonempty Row)) (lx J)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool))) (fun ρ =>
      (ρ.1.1.2 → ρ.1.2 → Bool) ≃ (ρ.1.1.2 → ρ.1.2 → Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl ρ.1.1.2) ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (legal_auto
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Row) Col) J) (Plot.app
      (legal_ieval_const f J) ‹Plot x›)))) (fun _ => cost_nonneg lx _) c).trans
    rw [← flatten (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J) (legal_auto V J)) (legal_auto Vertex J)) (plot_proof fun i => instTestableOfAir Vertex)) (plot_proof
                             fun i => tape_nonempty Row)) (lx J)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool))) (fun ρ => (ρ.1.1.2 → ρ.1.2 → Bool) ≃ (ρ.1.1.2 → ρ.1.2 → Bool)) (fun ρ =>
      Equiv.arrowCongr (Equiv.refl ρ.1.1.2) ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
      (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Row) Col) J) (Plot.app (legal_ieval_const f J) ‹Plot x›)))) _, Col_card]
    exact mul_le_mul_of_nonneg_left (by linarith only [M,r0,k0]) (by (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 : (Hy ℝ) := hnatCast cols
                                                                      let q3 := Scale.res G q2
                                                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                      let q7 := Tropic.Step.one q6
                                                                      let q9 := Slack 700000000
                                                                      have q11 := fun (q8 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _
                                                                        (@Slack_growth _)) (Tropic.Step.of_zero q6 q9 true q8)
                                                                      have q12 := Tropic.Step.cmp_link q6 (Scale.v root) q9 q7 (@And.right _ _ (@SlackS_cmp _)) q11
                                                                      let q13 := q2 - Scale.R.val q3
                                                                      let q14 := Tropic.Step.cost q6 (hnatCast base)
                                                                      let q15 : (Hy ℝ) := hnatCast base ^ 100
                                                                      let q16 := Tropic.Step.cost q6 (Scale.v root)
                                                                      have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                      let q18 : (Tropic.Basis q6) := { base := 409, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q13) (Tropic.fork q6 1 (fun h => q7) fun h => q14))
                                                                                                         (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => hnatCast base) fun h => q15) (Tropic.fork q6 5 (fun h => q2) fun h =>
                                                                                                         Tropic.Op.sub q6 q2 q15))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (hnatCast base) q9)
                                                                        fun h => q9) (Tropic.fork q6 9 (fun h => q16) fun h => Scale.v root)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v root))
                                                                        (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 q9) fun h => Scale.R.val q3))) }
                                                                      have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl)
                                                                      have q20 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q19)
                                                                      have q21 := Tropic.spot_intro q6 q18 3 (hnatCast base) 409 rfl rfl
                                                                      let q23 := Tropic.Step.two q6
                                                                      have q25 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q9 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                                      have q26 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ q19)
                                                                      have q31 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ q19
                                                                      have q33 := fun (q24 : Tropic.Cmp q6 q23 (Tropic.Step.cost q6 q9) q7) => have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q6 q18 _ q23 _ _
                                                                        (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q7 _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) q24 (@Tropic.Step.cmp_link q6 q23 q9 _ (@Tropic.Step.cost_lb q6 q9) q11)
                                                                        (@Tropic.Mag.twoMark q6 _)) :); have q28 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) _ q27
                                                                        (@Tropic.checked q6 q18 _ 409 rfl rfl) :); have q29 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q28 :);
                                                                        have q30 := (Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q6 q18 _ q23 q9 _ (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) (@Tropic.Step.cost_lb q6 q9) q11 (@Tropic.Mag.twoMark q6 _)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                        (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) _ _ (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) q25 q12 _ (Tropic.Mag.plus _ _ _ _ q31 _ q30)
                                                                        (@Tropic.checked q6 q18 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :)
                                                                      have q34 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q19)
                                                                      have q37 := fun (q35 : Tropic.Good q6 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q35)
                                                                      have q43 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 7 _ 409 rfl rfl) q9 _
                                                                        (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) _ _ q21 (@Tropic.Op.subRow q6 _ q9)))
                                                                      have q44 := Tropic.spot_intro q6 q18 7 (Tropic.Op.sub q6 (hnatCast base) q9) 409 rfl rfl
                                                                      have q45 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) base_cast)
                                                                      have q48 := fun (q42 : ¬Tropic.Cmp q6 q23 q9 (hnatCast base)) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 3)))
                                                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q42) (Tropic.Pack.spot (Nat.pow 409 7)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q44 q45) :);
                                                                        (Tropic.Lin.finish q6 q18 true q9 true (Tropic.Pack.spot (Nat.pow 409 8)) (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 7)) (Tropic.Pack.spot (Nat.pow 409 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 3)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 3))) (Tropic.Pack.spot (Nat.pow 409 7)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) 0
                                                                           (@Tropic.checked q6 q18 _ 409 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Slack_growth _))) :)
                                                                      have q49 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q11
                                                                      have q50 := Tropic.Mag.weak _ _ _ q23 _ _ q21 _ _ (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl) (Tropic.Step.cost_lb q6 (hnatCast base)) q49 (Tropic.Mag.rootMark q6 q23)
                                                                      have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) _ _ q21 (Classical.byContradiction q48) q11 (Tropic.Mag.rootMark q6 q23)
                                                                      have q57 := fun (q22 : Tropic.Cmp q6 q23 q14 q7) => have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl) _ _
                                                                        (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) q22 q37 (Tropic.Mag.rootMark q6 q23) :); have q39 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                        (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q34 _ q38) (@Tropic.checked q6 q18 _ 409 rfl rfl) :); have q40 := (Tropic.Mag.marked _ _ _ _ _
                                                                        (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl) q39 :); have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q18 q23 q23 _ _
                                                                        (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q9 _ (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) (@Tropic.Step.cost_ub q6 q9 q33) (@Tropic.Step.cmp_link q6 q23 q9 _
                                                                        (@Tropic.Step.cost_lb q6 q9) q11) (@Tropic.Mag.rootMark q6 q23)) _ q40 :); have q52 := (Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q50 _ q51) :);
                                                                        have q53 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) _ q52 (@Tropic.checked q6 q18 _ 409 rfl rfl) :);
                                                                        have q54 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q53 :); have q55 := (Tropic.Mag.plus _ _ _ _
                                                                        (Tropic.Mag.ofUnit _ _ q23 _ q19) _ q54 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q33 q12 _ q55 (@Tropic.checked q6 q18 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :)
                                                                      have q58 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl) _ _ q21 (Tropic.Step.cost_ub _ _ q57) q37 (Tropic.Mag.twoMark q6 (Scale.v G))
                                                                      have q59 := Tropic.spot_intro q6 q18 10 (Scale.v root) 409 rfl rfl
                                                                      have q61 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q18 _ (@Tropic.Lin.rscale q6 q18 _ _ (@Tropic.spot_intro q6 q18 11 _ 409 rfl rfl) q7 _
                                                                        (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 12 _ 409 rfl rfl) _ _ q59 _ _
                                                                        (@Tropic.spot_intro q6 q18 11 _ 409 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                                                      have q62 := Tropic.spot_intro q6 q18 12 (Tropic.Op.sub q6 2 (Scale.v root)) 409 rfl rfl
                                                                      have q63 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v root))) (Tropic.Op.leSub q6 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                                                                      have q66 := fun (q60 : ¬Tropic.Promo q6 true q7 (Scale.v root)) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 10)))
                                                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q59 q60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 12))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q62 q63) :);
                                                                        (Tropic.Lin.finish q6 q18 true q7 true (Tropic.Pack.spot (Nat.pow 409 1)) (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 1)) 2)))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 12)) (Tropic.Pack.spot (Nat.pow 409 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 11)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 12)))))
                                                                           (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 1 (@Tropic.checked q6 q18 _ 409 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                                      have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
                                                                      have q68 := Tropic.Mag.weak _ _ _ _ _ _ q59 _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) u (Tropic.Step.cmp_link _ q23 _ _ q67 q12) (Tropic.Mag.rootMark q6
                                                                        (Scale.v G))
                                                                      have q72 := fun (q70 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q70)
                                                                      have q81 := fun (q69 : Tropic.Cmp q6 q23 q16 q7) => have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 9 q16 409 rfl rfl) _ _
                                                                        (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) q69 q72 (Tropic.Mag.rootMark q6 q23) :); have q74 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                        (Tropic.spot_intro q6 q18 9 q16 409 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q34 _ q73) (@Tropic.checked q6 q18 _ 409 rfl rfl) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                        (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q11 q74 :);
                                                                        have q76 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q18 q23 q23 _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q9 _ (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl)
                                                                        (@Tropic.Step.cost_ub q6 q9 q33) (@Tropic.Step.cmp_link q6 q23 q9 _ (@Tropic.Step.cost_lb q6 q9) q11) (Tropic.Mag.rootMark q6 q23)) _ q75 :);
                                                                        have q77 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q34 _ q76)
                                                                        (@Tropic.checked q6 q18 _ 409 rfl rfl) :); have q78 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q77 :);
                                                                        have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q19) _ q78 :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                        (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q33 q12 _ q79 (@Tropic.checked q6 q18 _ 409 rfl rfl) :);
                                                                        (Tropic.Mag.finish _ _ q80 :)
                                                                      have q82 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q18 9 q16 409 rfl rfl) _ _ q59 (Tropic.Step.cost_ub _ _ q81) q72 (Tropic.Mag.twoMark q6 (Scale.v G))
                                                                      have q83 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q68 _ q82)
                                                                      have q84 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 9 q16 409 rfl rfl) _ q83 (@Tropic.checked q6 q18 _ 409 rfl rfl)
                                                                      have q85 := Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) (@And.right _ _ root_cmp) q49 q84
                                                                      have q86 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q58 _ q85)
                                                                      have q87 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 409 rfl rfl) _ q86 (@Tropic.checked q6 q18 _ 409 rfl rfl)
                                                                      have q88 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl) q87
                                                                      have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 409 rfl rfl))) _
                                                                        (Tropic.Mag.times _ _ _ _ q88 100)
                                                                      have q92 := Tropic.spot_intro q6 q18 6 (Tropic.Op.sub q6 q2 q15) 409 rfl rfl
                                                                      have q93 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q15) cols_cast)
                                                                      have q98 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ q92 q15 _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) q2 _
                                                                        (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) (@Tropic.Op.subRow q6 q2 q15)))
                                                                      have q100 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q15) cols_cast)
                                                                      have q104 := fun (q102 : Tropic.Good q6 true true q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q11 (@Iff.mp _ _
                                                                        (@Tropic.Step.pow_zero_link q6 _ q15 99 rfl) (@Tropic.Step.sign_zero q6 q15 (@Tropic.Step.pow_even q6 _ q15 50 rfl) q102))
                                                                      have q106 := fun (q97 : ¬Tropic.Cmp q6 q23 q15 q2) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) q97 :);
                                                                        have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))) q99 (Tropic.Pack.spot (Nat.pow 409 6))
                                                                        (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q92 q100) :); (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 409 4)) (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl)
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 6))
                                                                                                                            (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))))) (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))) (Tropic.Pack.spot (Nat.pow 409 6))))
                                                                                                                            (Tropic.Lin.plus _ _ _ _ _ q98 _ q101) 0 (@Tropic.checked q6 q18 _ 409 rfl rfl) q104 :)
                                                                      have q109 := fun (q107 : Tropic.Good q6 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q11 (@Iff.mp _ _
                                                                        (@Tropic.Step.pow_zero_link q6 _ q15 99 rfl) q107)
                                                                      have q112 := fun (q96 : Tropic.Good q6 true true q2) => have q110 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast cols) q96 :);
                                                                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q109 q110 :)
                                                                      have q114 := fun (q90 : ¬Tropic.Cmp q6 q23 q2 q15) => have q91 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) q90 :);
                                                                        have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4))) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 6)))
                                                                        (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q92 q93) :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q2 _ (@Tropic.Lin.radd q6 q18 _ _
                                                                        (@Tropic.spot_intro q6 q18 6 _ 409 rfl rfl) q15 _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) q2 _ (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl)
                                                                        (@Tropic.Op.subRow q6 q2 q15))) _ q94 :); (Tropic.Lin.finish q6 q18 true q2 true (Tropic.Pack.spot (Nat.pow 409 5)) (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl)
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Pack.spot
                                                                                                                     (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                     (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 6))))) q95 0
                                                                                                                     (@Tropic.checked q6 q18 _ 409 rfl rfl) q112 :)
                                                                      have q115 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q109
                                                                      have q116 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl)
                                                                        (Classical.byContradiction q114) q115 (Tropic.Mag.twoMark q6 (Scale.v G))
                                                                      have q117 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q18 _ _ (@Tropic.Mag.ofPow q6 q18 _ _ q21 q15 _
                                                                        (@Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) 100 rfl q49)) _ q116
                                                                      have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q18 _ _ (@Tropic.Mag.weak q6 q18 _ q23 _ _ q21 q14 _ (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl)
                                                                        (Tropic.Step.cost_lb q6 (hnatCast base)) q49 (Tropic.Mag.twoMark q6 (Scale.v G))) 100) _ q117
                                                                      have q120 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 409 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q6 _ 5 q2 409 rfl rfl) q4 q12 _ (Tropic.Mag.plus _ _ _ _ q89 _ q118) (@Tropic.checked q6 q18 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :)
                                                                      have q121 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q120)
                                                                      have q122 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q13) (@Iff.refl _) q121
                                                                      have q124 := Tropic.spot_intro q6 q18 14 (Scale.R.val q3) 409 rfl rfl
                                                                      have q125 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 0 q13 409 rfl rfl) _ _ q124 _ _ (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) (Tropic.Op.subRow q6 q2
                                                                        (Scale.R.val q3))
                                                                      have q126 := Tropic.Lin.rzPlus _ _ _ q125 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ q92 q15 _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) q2 _
                                                                        (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) (@Tropic.Op.subRow q6 q2 q15)))
                                                                      have q136 := Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.plus q6 q18 _ _ (@Tropic.Mag.times q6 q18 _ _ (@Tropic.Mag.scaleLB q6 q18 _ _ _
                                                                        (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl)) 100) _ (@Tropic.Mag.times q6 q18 _ _ q58 100))
                                                                      have q137 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) _ _ (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl)
                                                                        (Classical.byContradiction q106) q109 (Tropic.Mag.twoMark q6 (Scale.v G))
                                                                      have q143 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.spot
                                                                        (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 409 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))) 1))) 409 rfl rfl
                                                                      have q148 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 2)) 100)
                                                                        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 2)))) 100))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 3)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4))))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))))))) 409 rfl rfl
                                                                      have q150 := fun (q1 : ¬0 ≤ q3) => have q128 := (fun (q127 : Tropic.Good q6 true false (Scale.R.val q3)) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q3) q127) :);
                                                                        have q129 := (Tropic.Lin.ofGood _ _ true q15 true _ _ q124 (Tropic.Step.sign_cover _ _ q128) :); have q130 := (Tropic.Lin.plus _ _ _ _ _
                                                                        (Tropic.Lin.ofZero _ _ true q15 _ q126) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) q129 :); have q134 := (fun (q123 : ¬Tropic.Promo q6 true q15 q13) =>
                                                                        have q131 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q13 409 rfl rfl) q123 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 409 0))) q131 (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q92 q100) :); (Tropic.Lin.finish q6 q18 true q15 true
                                                                        (Tropic.Pack.spot (Nat.pow 409 4)) (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))))))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))) (Tropic.Pack.spot (Nat.pow 409 6))))
                                                                        (Tropic.Lin.plus _ _ _ _ _ q130 _ q132) 0 (@Tropic.checked q6 q18 _ 409 rfl rfl) q104 :) :); have q135 := (Tropic.Step.promo_cmp _ _ _ _
                                                                        (Classical.byContradiction q134) :); have q139 := (Tropic.Lin.ofGood _ _ true q2 true _ _ q124 (Tropic.Step.sign_cover _ _ q128) :); have q145 := (fun
                                                                        (q138 : ¬Tropic.Cmp q6 q23 q2 q13) => have q140 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 0 q13 409 rfl rfl) q138 :);
                                                                        have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) q139 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))) q140 :);
                                                                        have q142 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q2 _ q125) _ q141 :); (Tropic.Lin.finish q6 q18 true q2 true (Tropic.Pack.spot (Nat.pow 409 5))
                                                                        (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.spot
                                                                        (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 409 0))))) q142 0 q143 q112 :) :); have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) _ _
                                                                        (Tropic.spot_intro q6 q18 0 q13 409 rfl rfl) (Classical.byContradiction q145) q115 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q147 := (Tropic.Mag.plus _ _ _ _
                                                                        (@Tropic.Mag.ofUnit q6 q18 _ _ (@Tropic.Mag.negUnit q6 q18 _ (@Tropic.Mag.ofPow q6 q18 _ _ q21 q15 _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) 100 rfl q49))) _
                                                                        (Tropic.Mag.plus _ _ _ _ q137 _ q146) :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q13 409 rfl rfl) _ _
                                                                        (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) q122 (Tropic.Step.cmp_link _ q23 _ _ q135 q109) _ (Tropic.Mag.plus _ _ _ _ q136 _ q147) q148 :);
                                                                        (Tropic.Mag.finish _ _ q149 :)
                                                                      exact Classical.byContradiction q150))
  · have := lift_small G Piece
    have u1 : 1 ≤ G.res chunks := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (Hy ℝ) := hnatCast chunks
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      let q6 := Tropic.Step.one q5
                                      let q8 := Slack 700000000
                                      have q10 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Slack_growth _))
                                        (Tropic.Step.of_zero q5 q8 true q7)
                                      have q11 := Tropic.Step.cmp_link q5 (Scale.v root) q8 q6 (@And.right _ _ (@SlackS_cmp _)) q10
                                      let q12 := Scale.R.val (Scale.res G q2)
                                      let q13 := q2 - q12
                                      let q14 := Tropic.Step.cost q5 (hnatCast base)
                                      have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q16 : (Hy ℝ) := 2 ^ 60
                                      let q17 : (Hy ℝ) := hnatCast cols
                                      let q18 := q17 ^ 10
                                      let q19 := q16 * q18
                                      let q20 : (Hy ℝ) := hnatCast base ^ 100
                                      let q21 := Tropic.Step.cost q5 (Scale.v root)
                                      let q22 : (Tropic.Basis q5) := { base := 6289, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q6) (Tropic.fork q5 2 (fun h => q14)
                                                                         (Tropic.fork q5 3 (fun h => hnatCast base) fun h => 2))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q16) fun h => q17) (Tropic.fork q5 7 (fun h => q18)
                                                                         (Tropic.fork q5 8 (fun h => q19) fun h => q20)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 q17 q20) fun h =>
                                        Tropic.Op.sub q5 (hnatCast base) q8) (Tropic.fork q5 12 (fun h => q8) (Tropic.fork q5 13 (fun h => Tropic.Op.sub q5 q2 q19) fun h => q2))) (Tropic.fork q5 17 (Tropic.fork q5 15 (fun h => q21)
                                        (Tropic.fork q5 16 (fun h => Scale.v root) fun h => Tropic.Op.sub q5 2 (Scale.v root))) (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q8) (Tropic.fork q5 19 (fun h => q12) fun h =>
                                        Tropic.Op.sub q5 q6 q12)))) }
                                      have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl)
                                      have q24 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q23)
                                      have q25 := Tropic.spot_intro q5 q22 3 (hnatCast base) 6289 rfl rfl
                                      let q27 := Tropic.Step.two q5
                                      have q28 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 11 _ 6289 rfl rfl) q8 _
                                        (Tropic.spot_intro q5 q22 12 q8 6289 rfl rfl) _ _ q25 (@Tropic.Op.subRow q5 _ q8)))
                                      have q29 := Tropic.spot_intro q5 q22 11 (Tropic.Op.sub q5 (hnatCast base) q8) 6289 rfl rfl
                                      have q30 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q8) base_cast)
                                      have q33 := fun (q26 : ¬Tropic.Cmp q5 q27 q8 (hnatCast base)) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 3)))
                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q25 q26) (Tropic.Pack.spot (Nat.pow 6289 11)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q29 q30) :);
                                        (Tropic.Lin.finish q5 q22 true q8 true (Tropic.Pack.spot (Nat.pow 6289 12)) (Tropic.spot_intro q5 q22 12 q8 6289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 6289 11)) (Tropic.Pack.spot (Nat.pow 6289 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 6289 3))) (Tropic.Pack.spot (Nat.pow 6289 11)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0 (@Tropic.checked q5 q22 _ 6289 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8)
                                        (@And.left _ _ (@Slack_growth _))) :)
                                      have q34 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q10
                                      have q35 := Tropic.spot_intro q5 q22 16 (Scale.v root) 6289 rfl rfl
                                      have q37 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q22 _ (@Tropic.Lin.rscale q5 q22 _ _ (@Tropic.spot_intro q5 q22 4 _ 6289 rfl rfl) q6 _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) 1 2
                                        (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 17 _ 6289 rfl rfl) _ _ q35 _ _ (@Tropic.spot_intro q5 q22 4 _ 6289 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                      have q38 := Tropic.spot_intro q5 q22 17 (Tropic.Op.sub q5 2 (Scale.v root)) 6289 rfl rfl
                                      have q39 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v root))) (Tropic.Op.leSub q5 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                                      have q42 := fun (q36 : ¬Tropic.Promo q5 true q6 (Scale.v root)) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 16)))
                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q35 q36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 17))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q38 q39) :);
                                        (Tropic.Lin.finish q5 q22 true q6 true (Tropic.Pack.spot (Nat.pow 6289 1)) (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 6289 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6289 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6289 17))
                                           (Tropic.Pack.spot (Nat.pow 6289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 16))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 6289 17))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 1 (@Tropic.checked q5 q22 _ 6289 rfl rfl) (Tropic.Step.pos_one q5) :)
                                      have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
                                      have q44 := Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) u (Tropic.Step.cmp_link _ q27 _ _ q43 q11) (Tropic.Mag.rootMark q5 (Scale.v G))
                                      let q47 := Q 509999999
                                      have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q47 q8 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                      have q49 := Tropic.Mag.ofUnit _ _ q47 _ (Tropic.Mag.negUnit _ _ _ q23)
                                      have q54 := Tropic.Mag.ofUnit _ _ q47 _ q23
                                      have q56 := fun (q46 : Tropic.Cmp q5 q27 (Tropic.Step.cost q5 q8) q6) => have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.weak q5 q22 q47 q27 _ _
                                        (@Tropic.spot_intro q5 q22 18 _ 6289 rfl rfl) q6 _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) q46 (@Tropic.Step.cmp_link q5 q27 q8 _ (@Tropic.Step.cost_lb q5 q8) q10)
                                        (@Tropic.Mag.twoMark q5 q47)) :); have q51 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q22 18 _ 6289 rfl rfl) _ q50 (@Tropic.checked q5 q22 _ 6289 rfl rfl) :);
                                        have q52 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q22 18 _ 6289 rfl rfl) q51 :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.weak q5 q22 q47 q27 q8 _
                                        (Tropic.spot_intro q5 q22 12 q8 6289 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 18 _ 6289 rfl rfl) (@Tropic.Step.cost_lb q5 q8) q10 (@Tropic.Mag.twoMark q5 q47)) :);
                                        have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 12 q8 6289 rfl rfl) q48 q11 _ (Tropic.Mag.plus _ _ _ _ q54 _ q53)
                                        (@Tropic.checked q5 q22 _ 6289 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :)
                                      have q57 := Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q23)
                                      have q60 := fun (q58 : Tropic.Good q5 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q58)
                                      have q69 := fun (q45 : Tropic.Cmp q5 q27 q21 q6) => have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 15 q21 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) q45 q60
                                        (Tropic.Mag.rootMark q5 q27) :); have q62 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q22 15 q21 6289 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q57 _ q61)
                                        (@Tropic.checked q5 q22 _ 6289 rfl rfl) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 12 q8 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) (@And.right _ _
                                        (@SlackS_cmp _)) q10 q62 :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q22 q27 q27 _ _ (@Tropic.spot_intro q5 q22 18 _ 6289 rfl rfl) q8 _ (Tropic.spot_intro q5 q22 12 q8 6289 rfl rfl)
                                        (@Tropic.Step.cost_ub q5 q8 q56) (@Tropic.Step.cmp_link q5 q27 q8 _ (@Tropic.Step.cost_lb q5 q8) q10) (@Tropic.Mag.rootMark q5 q27)) _ q63 :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _
                                        (@Tropic.spot_intro q5 q22 18 _ 6289 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q57 _ q64) (@Tropic.checked q5 q22 _ 6289 rfl rfl) :); have q66 := (Tropic.Mag.marked _ _ _ _ _
                                        (@Tropic.spot_intro q5 q22 18 _ 6289 rfl rfl) q65 :); have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q23) _ q66 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 18 _ 6289 rfl rfl) q56 q11 _ q67 (@Tropic.checked q5 q22 _ 6289 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :)
                                      have q70 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q22 15 q21 6289 rfl rfl) _ _ q35 (Tropic.Step.cost_ub _ _ q69) q60 (Tropic.Mag.twoMark q5 (Scale.v G))
                                      have q71 := Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q44 _ q70)
                                      have q72 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q22 15 q21 6289 rfl rfl) _ q71 (@Tropic.checked q5 q22 _ 6289 rfl rfl)
                                      have q73 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) (@And.right _ _ root_cmp) q34 q72
                                      have q74 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q24 1059) _ (Tropic.Mag.times _ _ _ _ q73 1000)
                                      have q77 := fun (q75 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q75)
                                      have q78 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q22 4 2 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 5 q16 6289 rfl rfl) _ rfl q77
                                      have q80 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 10 _ 6289 rfl rfl) q20 _
                                        (Tropic.spot_intro q5 q22 9 q20 6289 rfl rfl) q17 _ (Tropic.spot_intro q5 q22 6 q17 6289 rfl rfl) (@Tropic.Op.subRow q5 q17 q20)))
                                      have q82 := Tropic.spot_intro q5 q22 10 (Tropic.Op.sub q5 q17 q20) 6289 rfl rfl
                                      have q83 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q17 q20) cols_cast)
                                      have q87 := fun (q85 : Tropic.Good q5 true true q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q10 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q20 99 rfl)
                                        (@Tropic.Step.sign_zero q5 q20 (@Tropic.Step.pow_even q5 _ q20 50 rfl) q85))
                                      have q89 := fun (q79 : ¬Tropic.Cmp q5 q27 q20 q17) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 6 q17 6289 rfl rfl) q79 :); have q84 := (Tropic.Lin.plus _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 6))) q81 (Tropic.Pack.spot (Nat.pow 6289 10)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q82 q83) :);
                                        (Tropic.Lin.finish q5 q22 true q20 true (Tropic.Pack.spot (Nat.pow 6289 9)) (Tropic.spot_intro q5 q22 9 q20 6289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 6289 10)) (Tropic.Pack.spot (Nat.pow 6289 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 6289 6))) (Tropic.Pack.spot (Nat.pow 6289 10)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q84) 0 (@Tropic.checked q5 q22 _ 6289 rfl rfl) q87 :)
                                      have q92 := fun (q90 : Tropic.Good q5 false false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q10 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q20 99 rfl) q90)
                                      have q93 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) q92
                                      have q94 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q22 6 q17 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 7 q18 6289 rfl rfl) _ rfl q93
                                      have q95 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q78
                                      have q96 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q94
                                      have q97 := Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.plus _ _ _ _ q95 _ q96)
                                      have q101 := fun (q98 : Tropic.Good q5 false false q16) => have q99 := (Tropic.Step.of_zero q5 2 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q16 59 rfl) q98) :);
                                        (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) q99 :)
                                      have q104 := fun (q102 : Tropic.Good q5 false false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) q92 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q17 q18 9 rfl) q102)
                                      have q105 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q22 5 q16 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 7 q18 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 8 q19 6289 rfl rfl) rfl
                                        (Tropic.Step.prod_nz q5 q16 q18 q19 rfl q101 q104)
                                      have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q105) _ (@Tropic.Mag.times q5 q22 _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofPow q5 q22 _ _ q25 q20 _
                                        (Tropic.spot_intro q5 q22 9 q20 6289 rfl rfl) 100 rfl q34)) 10)
                                      have q109 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q17 q20) cols_cast)
                                      have q115 := fun (q112 : Tropic.Good q5 true true q17) => have q113 := (Tropic.Step.sign_zero q5 q17 (trop_hnatCast cols) q112 :);
                                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) q92 q113 :)
                                      have q117 := fun (q107 : ¬Tropic.Cmp q5 q27 q17 q20) => have q108 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 9 q20 6289 rfl rfl) q107 :); have q110 := (Tropic.Lin.plus _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 9))) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 10))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q82 q109) :);
                                        have q111 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ q17 _ (@Tropic.Lin.radd q5 q22 _ _ q82 q20 _ (Tropic.spot_intro q5 q22 9 q20 6289 rfl rfl) q17 _
                                        (Tropic.spot_intro q5 q22 6 q17 6289 rfl rfl) (@Tropic.Op.subRow q5 q17 q20))) _ q110 :);
                                        (Tropic.Lin.finish q5 q22 true q17 true (Tropic.Pack.spot (Nat.pow 6289 6)) (Tropic.spot_intro q5 q22 6 q17 6289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 6289 10)) (Tropic.Pack.spot (Nat.pow 6289 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 9)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 10))))) q111 0 (@Tropic.checked q5 q22 _ 6289 rfl rfl) q115 :)
                                      have q118 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 6 q17 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 9 q20 6289 rfl rfl) (Classical.byContradiction q117) q93 (Tropic.Mag.twoMark q5
                                        (Scale.v G))
                                      have q121 := Tropic.spot_intro q5 q22 13 (Tropic.Op.sub q5 q2 q19) 6289 rfl rfl
                                      have q122 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q19) chunks_cast)
                                      have q127 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ q121 q19 _ (Tropic.spot_intro q5 q22 8 q19 6289 rfl rfl) q2 _
                                        (Tropic.spot_intro q5 q22 14 q2 6289 rfl rfl) (@Tropic.Op.subRow q5 q2 q19)))
                                      have q129 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q19) chunks_cast)
                                      have q132 := Tropic.Step.prod_sign q5 q16 q18 q19 rfl false false (Tropic.Step.pow_even q5 2 q16 30 rfl) (Tropic.Step.pow_even q5 q17 q18 5 rfl)
                                      have q134 := fun (q131 : Tropic.Good q5 true true q19) => Tropic.Step.prod_nz q5 q16 q18 q19 rfl q101 q104 (Tropic.Step.sign_zero _ _ q132 q131)
                                      have q136 := fun (q126 : ¬Tropic.Cmp q5 q27 q19 q2) => have q128 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 14 q2 6289 rfl rfl) q126 :); have q130 := (Tropic.Lin.plus _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 14))) q128 (Tropic.Pack.spot (Nat.pow 6289 13)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q121 q129) :);
                                        (Tropic.Lin.finish q5 q22 true q19 true (Tropic.Pack.spot (Nat.pow 6289 8)) (Tropic.spot_intro q5 q22 8 q19 6289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 6289 13)) (Tropic.Pack.spot (Nat.pow 6289 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 6289 14))) (Tropic.Pack.spot (Nat.pow 6289 13)))) (Tropic.Lin.plus _ _ _ _ _ q127 _ q130) 0 (@Tropic.checked q5 q22 _ 6289 rfl rfl) q134 :)
                                      have q139 := fun (q125 : Tropic.Good q5 true true q2) => have q137 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast chunks) q125 :);
                                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q136) (Tropic.Step.prod_nz q5 q16 q18 q19 rfl q101 q104) q137 :)
                                      have q141 := fun (q119 : ¬Tropic.Cmp q5 q27 q2 q19) => have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 8 q19 6289 rfl rfl) q119 :); have q123 := (Tropic.Lin.plus _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 8))) q120 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 13))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q121 q122) :);
                                        have q124 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ q2 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 13 _ 6289 rfl rfl) q19 _
                                        (Tropic.spot_intro q5 q22 8 q19 6289 rfl rfl) q2 _ (Tropic.spot_intro q5 q22 14 q2 6289 rfl rfl) (@Tropic.Op.subRow q5 q2 q19))) _ q123 :);
                                        (Tropic.Lin.finish q5 q22 true q2 true (Tropic.Pack.spot (Nat.pow 6289 14)) (Tropic.spot_intro q5 q22 14 q2 6289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 6289 13)) (Tropic.Pack.spot (Nat.pow 6289 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 8)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 13))))) q124 0 (@Tropic.checked q5 q22 _ 6289 rfl rfl) q139 :)
                                      have q142 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q136) (Tropic.Step.prod_nz q5 q16 q18 q19 rfl q101 q104)
                                      have q143 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 14 q2 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 8 q19 6289 rfl rfl) (Classical.byContradiction q141) q142 (Tropic.Mag.twoMark q5
                                        (Scale.v G))
                                      have q148 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2)
                                      have q150 := fun (q144 : ¬Tropic.Cmp q5 q27 2 q6) => have q145 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) q144 :); have q146 := (Tropic.Lin.times _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 1))) q145 2 :); have q147 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.rscale q5 q22 _ _
                                        (Tropic.spot_intro q5 q22 4 2 6289 rfl rfl) q6 _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) 1 2 (Tropic.Op.castRow q5 2)))) _ q146 :);
                                        (Tropic.Lin.finish q5 q22 true 2 true (Tropic.Pack.spot (Nat.pow 6289 4)) (Tropic.spot_intro q5 q22 4 2 6289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 6289 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6289 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 6289 1))) 2)) q147 0 (@Tropic.checked q5 q22 _ 6289 rfl rfl) q148 :)
                                      have q151 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 4 2 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) (Classical.byContradiction q150) q77 (Tropic.Mag.twoMark q5
                                        (Scale.v G))
                                      have q152 := Tropic.Mag.plus _ _ _ _ q143 _ (Tropic.Mag.times _ _ _ _ q151 60)
                                      have q153 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q118 10) _ q152
                                      have q154 := Tropic.Mag.plus _ _ _ _ q97 _ (Tropic.Mag.plus _ _ _ _ q106 _ q153)
                                      have q156 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 6289 rfl rfl) _ _
                                        (@Tropic.spot_intro q5 _ 14 q2 6289 rfl rfl) q3 q11 _ q154 (@Tropic.checked q5 q22 _ 6289 rfl rfl) :); (Tropic.Mag.finish _ _ q155 :)
                                      have q157 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q156)
                                      have q158 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q13) (@Iff.refl _) q157
                                      have q160 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q22 0 q13 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 19 q12 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 14 q2 6289 rfl rfl)
                                        (Tropic.Op.subRow q5 q2 q12)
                                      have q161 := Tropic.Lin.rzPlus _ _ _ q160 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ q121 q19 _ (Tropic.spot_intro q5 q22 8 q19 6289 rfl rfl) q2 _
                                        (Tropic.spot_intro q5 q22 14 q2 6289 rfl rfl) (@Tropic.Op.subRow q5 q2 q19)))
                                      have q163 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 q47 _ (@Tropic.Mag.negUnit q5 q22 _ q94)) _ (@Tropic.Mag.plus q5 q22 q47 _ (@Tropic.Mag.ofUnit q5 q22 q47 _
                                        (@Tropic.Mag.negUnit q5 q22 _ q105)) _ (@Tropic.Mag.times q5 q22 q47 _ (@Tropic.Mag.strong q5 q22 q47 q47 q6 _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) q8 _
                                        (Tropic.spot_intro q5 q22 12 q8 6289 rfl rfl) q48 q11) 999))
                                      have q164 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q22 q47 _ (@Tropic.Mag.times q5 q22 q47 _ q54 1059) _ (@Tropic.Mag.ofUnit q5 q22 q47 _ (@Tropic.Mag.negUnit q5 q22 _ q78))) _ q163
                                      have q165 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 q47 _ (@Tropic.Mag.negUnit q5 q22 _ (@Tropic.Mag.ofPow q5 q22 _ _ q25 q20 _
                                        (Tropic.spot_intro q5 q22 9 q20 6289 rfl rfl) 100 rfl q34))) 10
                                      have q166 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q22 q47 _ (@Tropic.Mag.weak q5 q22 q47 q27 q8 _ (Tropic.spot_intro q5 q22 12 q8 6289 rfl rfl) _ _ q25 (Classical.byContradiction q33) q10
                                        (@Tropic.Mag.twoMark q5 q47)) 1000) _ (@Tropic.Mag.times q5 q22 q47 _ (@Tropic.Mag.weak q5 q22 q47 q27 q20 _ (Tropic.spot_intro q5 q22 9 q20 6289 rfl rfl) q17 _
                                        (Tropic.spot_intro q5 q22 6 q17 6289 rfl rfl) (Classical.byContradiction q89) q92 (@Tropic.Mag.twoMark q5 q47)) 10)
                                      have q171 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6289 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 6289 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 4)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 1))) 2))) 6289 rfl rfl
                                      have q173 := fun (q168 : ¬Tropic.Cmp q5 q27 q6 2) => have q169 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 4 2 6289 rfl rfl) q168 :); have q170 := (Tropic.Lin.plus _ _ _ _ _
                                        (@Tropic.Lin.ofZero q5 q22 _ q6 _ (@Tropic.Lin.rscale q5 q22 _ _ (Tropic.spot_intro q5 q22 4 2 6289 rfl rfl) q6 _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) 1 2 (Tropic.Op.castRow q5 2)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 4))) q169 :); (Tropic.Lin.finish q5 q22 true q6 true (Tropic.Pack.spot (Nat.pow 6289 1)) (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl)
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6289 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                           (Tropic.Pack.spot (Nat.pow 6289 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 4)))) q170 1 q171
                                                                                                           (Tropic.Step.pos_one q5) :)
                                      have q174 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 4 2 6289 rfl rfl) (Classical.byContradiction q173) q11 (Tropic.Mag.twoMark q5 q47)
                                      have q176 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 20 _ 6289 rfl rfl) q12 _
                                        (Tropic.spot_intro q5 q22 19 q12 6289 rfl rfl) q6 _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) (@Tropic.Op.subRow q5 q6 q12)))
                                      have q199 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q23) 59
                                      have q200 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q22 2 q14 6289 rfl rfl)
                                      have q201 := Tropic.Mag.plus _ _ _ _ q199 _ (Tropic.Mag.times _ _ _ _ q200 1000)
                                      have q205 := fun (q203 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q203)
                                      have q215 := fun (q202 : Tropic.Cmp q5 q27 q14 q6) => have q206 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 2 q14 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) q202 q205
                                        (Tropic.Mag.rootMark q5 q27) :); have q207 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q22 2 q14 6289 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q57 _ q206)
                                        (@Tropic.checked q5 q22 _ 6289 rfl rfl) :); have q208 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q22 2 q14 6289 rfl rfl) q207 :); have q209 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.weak q5 q22 q27 q27 _ _ (@Tropic.spot_intro q5 q22 18 _ 6289 rfl rfl) q8 _ (Tropic.spot_intro q5 q22 12 q8 6289 rfl rfl) (@Tropic.Step.cost_ub q5 q8 q56)
                                        (@Tropic.Step.cmp_link q5 q27 q8 _ (@Tropic.Step.cost_lb q5 q8) q10) (Tropic.Mag.rootMark q5 q27)) _ q208 :); have q210 := (Tropic.Mag.plus _ _ _ _ q209 _ (@Tropic.Mag.plus q5 q22 q27 _
                                        (@Tropic.Mag.weak q5 q22 q27 q27 _ _ q25 q14 _ (Tropic.spot_intro q5 q22 2 q14 6289 rfl rfl) (@Tropic.Step.cost_lb q5 _) q34 (Tropic.Mag.rootMark q5 q27)) _ (@Tropic.Mag.weak q5 q22 q27 q27 q8 _
                                        (Tropic.spot_intro q5 q22 12 q8 6289 rfl rfl) _ _ q25 (Classical.byContradiction q33) q10 (Tropic.Mag.rootMark q5 q27))) :); have q211 := (Tropic.Mag.forceMark _ _ _ _ _
                                        (@Tropic.spot_intro q5 q22 18 _ 6289 rfl rfl) _ q210 (@Tropic.checked q5 q22 _ 6289 rfl rfl) :); have q212 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q22 18 _ 6289 rfl rfl) q211 :);
                                        have q213 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q23) _ q212 :); have q214 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) _ _
                                        (@Tropic.spot_intro q5 q22 18 _ 6289 rfl rfl) q56 q11 _ q213 (@Tropic.checked q5 q22 _ 6289 rfl rfl) :); (Tropic.Mag.finish _ _ q214 :)
                                      have q216 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q22 2 q14 6289 rfl rfl) _ _ q25 (Tropic.Step.cost_ub _ _ q215) q205 (Tropic.Mag.twoMark q5 (Scale.v G))
                                      have q217 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q216 1000) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.negUnit q5 q22 _ q78)) _
                                        (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.negUnit q5 q22 _ q94)))
                                      have q218 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q5 q22 _ (@Tropic.Mag.ofPow q5 q22 _ _ q25 q20 _ (Tropic.spot_intro q5 q22 9 q20 6289 rfl rfl) 100 rfl q34))
                                      have q219 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.negUnit q5 q22 _ q105)) _ (Tropic.Mag.times _ _ _ _ q218 10)
                                      have q223 := fun (q1 : ¬1 ≤ Scale.res G q2) => have q180 := (fun (q178 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q6 q12)) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _
                                        (@Tropic.Op.leSub q5 q6 q12) (@Tropic.Step.sign_cover q5 _ q178))) :); have q181 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q22 20 _ 6289 rfl rfl)
                                        (Classical.byContradiction q180) :); have q190 := (fun (q162 : Tropic.Promo q5 true q19 q12) => have q167 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q22 8 q19 6289 rfl rfl) _ _
                                        (Tropic.spot_intro q5 q22 19 q12 6289 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q162) (Tropic.Step.prod_nz q5 q16 q18 q19 rfl q101 q104) (Tropic.Mag.twoMark q5 q47) :); have q184 := (fun
                                        (q175 : ¬Tropic.Cmp q5 q27 q12 q6) => have q177 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) q175 :); have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 6289 1))) q177 (Tropic.Pack.spot (Nat.pow 6289 20)) q181 :); (Tropic.Lin.finish q5 q22 true q12 true (Tropic.Pack.spot (Nat.pow 6289 19))
                                        (Tropic.spot_intro q5 q22 19 q12 6289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6289 20)) (Tropic.Pack.spot (Nat.pow 6289 19)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 1))) (Tropic.Pack.spot (Nat.pow 6289 20))))
                                        (Tropic.Lin.plus _ _ _ _ _ q176 _ q182) 0 (@Tropic.checked q5 q22 _ 6289 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q162) :) :); have q185 := (Tropic.Step.cmp_link _ q27 _ _
                                        (Tropic.Step.promo_cmp _ _ _ _ q162) (Tropic.Step.prod_nz q5 q16 q18 q19 rfl q101 q104) :); have q186 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 19 q12 6289 rfl rfl) _ _
                                        (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) (Classical.byContradiction q184) q185 (Tropic.Mag.twoMark q5 q47) :); have q187 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q174 60) _ q186 :);
                                        have q188 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q165 _ q166) _ (Tropic.Mag.plus _ _ _ _ q167 _ q187) :); have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 12 q8 6289 rfl rfl) q48 q11 _ (Tropic.Mag.plus _ _ _ _ q164 _ q188) (@Tropic.checked q5 q22 _ 6289 rfl rfl) :);
                                        (Tropic.Mag.finish _ _ q189 :) :); have q191 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 19 q12 6289 rfl rfl) q190 :); have q192 := (Tropic.Lin.plus _ _ _ _ _
                                        (Tropic.Lin.ofZero _ _ true q19 _ q161) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 19))) q191 :); have q196 := (fun (q159 : ¬Tropic.Promo q5 true q19 q13) =>
                                        have q193 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q13 6289 rfl rfl) q159 :); have q194 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 0))) q193
                                        (Tropic.Pack.spot (Nat.pow 6289 13)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q121 q129) :); (Tropic.Lin.finish q5 q22 true q19 true (Tropic.Pack.spot (Nat.pow 6289 8))
                                        (Tropic.spot_intro q5 q22 8 q19 6289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6289 0)) (Tropic.Pack.spot
                                        (Nat.pow 6289 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6289 13)) (Tropic.Pack.spot
                                        (Nat.pow 6289 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6289 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 6289 0))) (Tropic.Pack.spot (Nat.pow 6289 13)))) (Tropic.Lin.plus _ _ _ _ _ q192 _ q194) 0 (@Tropic.checked q5 q22 _ 6289 rfl rfl) q134 :) :); have q197 := (Tropic.Step.promo_cmp _ _ _ _
                                        (Classical.byContradiction q196) :); have q198 := (Tropic.Step.cmp_link _ q27 _ _ q197 (Tropic.Step.prod_nz q5 q16 q18 q19 rfl q101 q104) :); have q220 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.times q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ q27 q20 _ (Tropic.spot_intro q5 q22 9 q20 6289 rfl rfl) q17 _ (Tropic.spot_intro q5 q22 6 q17 6289 rfl rfl) (Classical.byContradiction q89) q92
                                        (Tropic.Mag.twoMark q5 (Scale.v G))) 10) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ q27 q19 _ (Tropic.spot_intro q5 q22 8 q19 6289 rfl rfl) q13 _
                                        (Tropic.spot_intro q5 q22 0 q13 6289 rfl rfl) q197 (Tropic.Step.prod_nz q5 q16 q18 q19 rfl q101 q104) (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.times q5 q22 _ _
                                        (@Tropic.Mag.weak q5 q22 _ q27 q6 _ (Tropic.spot_intro q5 q22 1 q6 6289 rfl rfl) _ _ (Tropic.spot_intro q5 q22 4 2 6289 rfl rfl) (Classical.byContradiction q173) q11 (Tropic.Mag.twoMark q5
                                        (Scale.v G))) 60)) :); have q221 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q201 _ q217) _ (Tropic.Mag.plus _ _ _ _ q219 _ q220) :); have q222 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (@Tropic.spot_intro _ _ 0 _ 6289 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 6289 rfl rfl) q158 q198 _ q221 (@Tropic.checked q5 q22 _ 6289 rfl rfl) :); (Tropic.Mag.finish _ _ q222 :)
                                      exact Classical.byContradiction q223)
    have l := mul_le_mul_of_nonneg_left (show ravg k ≤ 4*p by linarith only [M,r0,a0])
      (zero_le_one.trans u1)
    obtain ⟨q,e⟩ : ∃ q : HPerm Col, q i = j := by
      (suffices q0 : ∀ (capture : ℕ) (i j : Fin capture), ∃ (q : Fin capture ≃ Fin capture), DFunLike.coe q i = j from (by
          set_option backward.isDefEq.respectTransparency false in
          have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q33 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage i q5) =>
            have q31 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage j q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q4.run
            (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q4.run (q7.run i)))) (@Transfer.Prog.models_empty q7.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin
            (q2 (q4.run (q7.run i)))) q12 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q25 := (fun (q15 : NSA.Obj.El (HPerm Col)) (q16 : Reidx q7.stage) (q17 : (i : ShelfModel.Sample) → Fin (q2
            (q4.run (q7.run (q16.run i)))) ≃ Fin (q2 (q4.run (q7.run (q16.run i))))) (q18 : Rep q16.stage q15 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q4.run
            (q7.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx _ _ _ _ _
            (Rep.reidx (Rep.reidx q3 q4) q7) q16))) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q4.run (q7.run (q16.run i))))) q19 (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q16))) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
            (HEquiv Col Col) _ q15 _ q17 q20 q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Col _ i _ (fun i => q5 (q7.run (q16.run i))) q21 (Rep.reidx (Rep.reidx q6 q7) q16) :);
            have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 Col Col q15 i) _ q22 :); (Transfer.tr_eq _ _ (HEquiv.eval q15 i) _ _ _ q23 (Rep.reidx q9 q16) :) :); have q26 := (@Transfer.tr_ex q7.stage (HPerm Col)
            (fun i => Fin (q2 (q4.run (q7.run i))) ≃ Fin (q2 (q4.run (q7.run i)))) (fun q => HEquiv.eval q i = j) (fun i q => DFunLike.coe q (q5 (q7.run i)) = q8 i) q14 q25 :); have q29 := (fun (q27 : ShelfModel.Sample) => q0 (q2 (q4.run
            (q7.run q27))) (q5 (q7.run q27)) (q8 q27) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q26 q29) :) :); (Transfer.discharge _ _ Col _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q31 :) :); (Transfer.discharge _ _ Col _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
            (@Transfer.Prog.models_empty q1) q3)) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :)
          exact Transfer.doneClose _ _ q37); clear i m k M k0 j l; intro capture i j); exact ⟨Equiv.swap i j, by simp⟩
    rw [← e]
    unfold k at l
    linarith only [cost_single lx q i b,R q,grain_total lx i b,l,
      mul_le_mul_of_nonneg_right u1 p0,p0]
