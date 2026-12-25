-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Braid
public import OAI.NumberTheory.EllipticRank.XTR.BaseSpec

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

/-- Shallow moves from an endpoint, using constants indicated by predicate. -/
inductive Move (tokens : V.Sector → Prop) (x : V.Sector) : ℕ → V.Sector → Prop
  | read : Move tokens x 0 x
  | token {a} (h : tokens a) : Move tokens x 0 a
  | inf {d a b} (l : Move tokens x d a) (r : Move tokens x d b) :
      Move tokens x (d+1) (a ⊓ b)
  | sup {d a b} (l : Move tokens x d a) (r : Move tokens x d b) :
      Move tokens x (d+1) (a ⊔ b)

variable {tokens : V.Sector → Prop} {x : V.Sector} {d : ℕ} {a : V.Sector}

theorem Move.mono (h : Move tokens x d a) {e} (k : d ≤ e) : Move tokens x e a := by
  induction e, k using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => simpa using ih.inf ih

open BraidAux

theorem move_codes (q : Scale) {J : NSA.Obj.{0}} [q.Small J] [Nonempty J]
    {tile : J → V.Sector} (leg : Legal tile) (d : ℕ) :
    ∃ (K : NSA.Obj.{0}) (_ : q.Small K) (_ : Nonempty K)
        (f : K → V.Sector → V.Sector),
      (∀ x a, Move (· ∈ Set.range tile) x d a → ∃ k, f k x = a) ∧
      ∀ {P I : NSA.Obj.{0}} {r : P → K} {g : P → (I → V.Sector) → V.Sector},
        Legal r → Braid g → Braid (fun p w => f (r p) (g p w)) := by
  induction d with
  | zero =>
    refine ⟨Bit ×ᵢ J, inferInstance,⟨ipair off Classical.ofNonempty⟩,
      fun p x => if ifst p = off then x else tile (isnd p), ?_,?_⟩
    · intro x a h
      cases h with
      | read => exact ⟨ipair off (Classical.ofNonempty),by simp⟩
      | token l =>
        obtain ⟨j,rfl⟩ := l
        exact ⟨ipair on j, by simp [show on ≠ off by (suffices qqq0 : ¬true = false from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have qq1 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                                         have qq2 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                                         have qq3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ on off _ _ qq1 qq2)
                                                         exact Transfer.finish _ _ qq3 (fun (qq4 : ShelfModel.Sample) => qqq0))); decide]⟩
    · intro P I r g l b
      exact b.ite (.const (by exact fun I => plot_fun fun J_1 r_1 x a => Plot.app (leg J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Bit) J) J_1) (Plot.app (l J_1) ‹Plot x›)))))
        (by exact fun I => plot_fun fun J_1 r_1 x a => Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto Bit J_1)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
              (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) J) J_1) (Plot.app (l J_1) ‹Plot x›)))) (legal_auto off J_1))
  | succ d ih =>
    obtain ⟨K,m,n,f,enc,w⟩ := ih
    refine ⟨Bit ×ᵢ K ×ᵢ K,inferInstance,
      ⟨ipair off (ipair Classical.ofNonempty Classical.ofNonempty)⟩,fun p x =>
      let a := f (ifst (isnd p)) x
      let b := f (isnd (isnd p)) x
      if ifst p = off then a ⊓ b else a ⊔ b, ?_,?_⟩
    · intro x a h
      cases h with
      | inf l r =>
        obtain ⟨i,rfl⟩ := enc _ _ l; obtain ⟨j,rfl⟩ := enc _ _ r
        exact ⟨ipair off (ipair i j),by simp⟩
      | sup l r =>
        obtain ⟨i,rfl⟩ := enc _ _ l; obtain ⟨j,rfl⟩ := enc _ _ r
        exact ⟨ipair on (ipair i j),by simp [show on ≠ off by (suffices qqq0 : ¬true = false from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have qq1 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                                                  have qq2 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                                                  have qq3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ on off _ _ qq1 qq2)
                                                                  exact Transfer.finish _ _ qq3 (fun (qq4 : ShelfModel.Sample) => qqq0))); decide]⟩
    · intro P I r g l b
      exact .ite (.inf (w (by exact fun I => plot_fun fun J r_1 x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty K) K) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Bit) (K ×ᵢ K)) J) (Plot.app (l J) ‹Plot x›))))) b) (w
        (by exact fun I => plot_fun fun J r_1 x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty K) K) J)
        (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (K ×ᵢ K)) J) (Plot.app (l J) ‹Plot x›))))) b))
        (.sup (w (by exact fun I => plot_fun fun J r_1 x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
           ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
           (GermKit.U.standard Type) Transfer.Prog.empty K) K) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
           ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
           (GermKit.U.standard Type) Transfer.Prog.empty Bit) (K ×ᵢ K)) J) (Plot.app (l J) ‹Plot x›))))) b) (w
          (by exact fun I => plot_fun fun J r_1 x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty K) K) J)
          (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (K ×ᵢ K)) J) (Plot.app (l J) ‹Plot x›))))) b))
          (by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto Bit J)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ =>
                ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (K ×ᵢ K)) J) (Plot.app (l J) ‹Plot x›)))) (legal_auto off J))

end OAI.NumberTheory.RankCircuits.XTR.Vertical
