-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Join

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace BraidAux
abbrev Bit := fixed Bool
def off : Bit := std false
def on : Bit := std true

variable {I : NSA.Obj.{0}}

def gath (x : (I ×ᵢ Bit) → V.Sub) (i : I) :=
  Sector.pair (x (ipair i off)) (x (ipair i on))
def pick (x : V.Sector) (b : Bit) := if b = off then x.lo else x.hi

theorem legal_gath : Legal (@gath G κ C) := by unfold gath; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Sector.legal_pair J_3)
                                                 (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app
                                                 (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
                                                 ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push
                                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type)
                                                 (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                                                 (legal_auto Bit J_3)) ‹Plot x_3›) (legal_auto off J_3))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_3)
  (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Bit J_3)) ‹Plot x_3›) (legal_auto on J_3))))
theorem legal_pick : Legal (@pick G κ C) := by unfold pick; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2)
                                                 (legal_auto Bit J_2)) ‹Plot x_2›) (legal_auto off J_2)) (Plot.app (Plot.app (Sector.legal_lo J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                 (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.app (Sector.legal_hi J_2)
  (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))

@[simp] theorem pick_off (x : V.Sector) : pick x off = x.lo := if_pos rfl
@[simp] theorem pick_on (x : V.Sector) : pick x on = x.hi :=
  if_neg (by (suffices q0 : ¬true = false from (by
                 set_option backward.isDefEq.respectTransparency false in
                 have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                 have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                 have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ on off _ _ q1 q2)
                 exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide)
end BraidAux

open BraidAux
variable {I P : NSA.Obj.{0}}

/-- Schematic operation on sectors using a table of their parts as input. -/
structure Braid (f : P → (I → V.Sector) → V.Sector) : Prop where
  lo : Schematic (fun p x => (f p (gath x)).lo)
  hi : Schematic (fun p x => (f p (gath x)).hi)

namespace Braid

theorem read {r : P → I} (l : Legal r) :
    Braid (V := V) (fun p x => x (r p)) := by
  have h (b : Bit) : Schematic (V := V) (fun p x => x (ipair (r p) b)) :=
    .read (by exact fun I_1 => plot_fun fun J r_1 x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
      (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) Bit) J) (Plot.app (l J) ‹Plot x›)) (legal_auto b J)))
  exact ⟨(h off).inf (h on),h on⟩

theorem const {c : P → V.Sector} (l : Legal c) :
    Braid (I := I) (fun p _ => c p) :=
  ⟨.const (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sector.legal_lo J) (legal_auto V J)) (Plot.app (l J) ‹Plot x›)),.const
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sector.legal_hi J) (legal_auto V J)) (Plot.app (l J) ‹Plot x›))⟩

variable {f g : P → (I → V.Sector) → V.Sector}

theorem reindex {Q : NSA.Obj.{0}} (h : Braid f) {r : Q → P} (l : Legal r) :
    Braid (fun q => f (r q)) :=
  ⟨h.lo.reindex l,h.hi.reindex l⟩

theorem inf (h : Braid f) (k : Braid g) : Braid (fun p x => f p x ⊓ g p x) :=
  ⟨h.lo.inf k.lo, h.hi.inf k.hi⟩
theorem sup (h : Braid f) (k : Braid g) : Braid (fun p x => f p x ⊔ g p x) :=
  ⟨h.lo.sup k.lo, h.hi.sup k.hi⟩

theorem ite (h : Braid f) (k : Braid g) {c : P → Prop} [DecidablePred c] (l : Legal c) :
    Braid (fun p x => if c p then f p x else g p x) := by
  constructor
  · simpa only [apply_ite] using h.lo.ite k.lo l
  · simpa only [apply_ite] using h.hi.ite k.hi l

theorem join {J : NSA.Obj.{0}} [G.Small J] {F : P → (I → V.Sector) → J → V.Sector}
    (h : Braid (fun p x => F (ifst p) x (isnd p))) :
    Braid (fun p x => Sector.join (F p x)) :=
  let a := Schematic.join (f := fun p j x => (F p (gath x) j).lo) h.lo
  let b := Schematic.join (f := fun p j x => (F p (gath x) j).hi) h.hi
  ⟨a.inf b,b⟩

end Braid

theorem IDC.braid {d : ℕˢ} (h : V.IDC d) [Testable I]
    {x : I → V.Sector} (lx : Legal x)
    (f : ℕˢ → I → (I → V.Sector) → V.Sector)
    (b : Braid (fun p => f (ifst p) (isnd p))) :
    ∃ y : ℕˢ → I → V.Sector, Legal y ∧ y 0 = x ∧
      ∀ t < d, ∀ i, y (t+1) i = f t i (y t) := by
  let z (p : I ×ᵢ Bit) := pick (x (ifst p)) (isnd p)
  let step (t : ℕˢ) (p : I ×ᵢ Bit) w := pick (f t (ifst p) (gath w)) (isnd p)
  have b' : Braid (fun p : ℕˢ ×ᵢ I ×ᵢ Bit => f (ifst p) (ifst (isnd p))) := by
    simpa using b.reindex (r := fun p : ℕˢ ×ᵢ I ×ᵢ Bit => ipair (ifst p) (ifst (isnd p)))
      (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) I) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
        ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (I ×ᵢ Bit)) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
        (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) Bit) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
        (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (I ×ᵢ Bit)) J) ‹Plot x›))))))
  obtain ⟨w,lw,w0,s⟩ := h (x := z) (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (legal_pick J) (legal_auto V J)) (Plot.app (lx J) (Transfer.Prog.plot_read
                                         ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
                                         (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                         (GermKit.U.standard Type) Transfer.Prog.empty I) Bit) J) ‹Plot x_1›)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) Bit) J) ‹Plot x_1›))) (f := step)
    (b'.lo.ite b'.hi (c := fun p => isnd (isnd p) = off) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto Bit J)) (Transfer.Prog.plot_read
                                                               ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                                                               (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                               (GermKit.U.standard Type) Transfer.Prog.empty I) Bit) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
                                                               (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                               (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (I ×ᵢ Bit)) J) ‹Plot x›)))))
                                                               (legal_auto off J)))
  refine ⟨fun t => gath (w t),by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_gath J) (legal_auto V J)) (legal_auto I J)) (Plot.app (lw J) ‹Plot x›), ?_,fun t k i => ?_⟩
  · funext; simp [w0,z,gath]
  · simp [gath,s t k,step]

end OAI.NumberTheory.RankCircuits.HX.Obj
