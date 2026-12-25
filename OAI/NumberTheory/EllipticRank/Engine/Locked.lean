-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Detection

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

/-- Impose further constraints. -/
def Card.plus {a : Target s} (E : Card b a) {g} (hg : b.Ok g) : Card b a :=
  ⟨E.g ⊔ g,E.x,E.ok.sup hg,E.good⟩

theorem Card.legal_plus : Legal (@Card.plus _ _ b) := by unfold plus; exact fun I => plot_fun (α := fun i => Target s) (β := fun i x => Card b x → {g : Guard s} → Budget.Ok b g → Card b x) fun J r x a => plot_fun (α := fun i => Card b
                                                           (x i)) (β := fun i x_1 => {g : Guard s} → Budget.Ok b g → Card b (x i)) fun J_1 r x_1 a => plot_fun (α := fun i => Guard s) (β := fun i x_2 => Budget.Ok b x_2 → Card b (x
                                                           (ieval r i))) fun J_2 r_1 x_2 a => plot_fun (α := fun i => Budget.Ok b (x_2 i)) (β := fun i x_3 => Card b (x (ieval r (ieval r_1 i)))) fun J_3 r_2 x_3 a => Plot.app (α := fun i =>
                                                           Budget.Good (a := x (ieval r (ieval r_1 (ieval r_2 i)))) b (Card.x (x_1 (ieval r_1 (ieval r_2 i))))) (β := fun i x_4 => Card b (x (ieval r (ieval r_1 (ieval r_2 i)))))
                                                           (f := fun i => mk (g (a := x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i))) ⊔ x_2 (ieval r_2 i)) (Card.x (x_1 (ieval r_1 (ieval r_2 i))))
                                                           ((fun {s : AlphabetH} {G : Scale} {b : Budget G s} {a : Target s} (E : Card b a) {g : Guard s} (hg : Budget.Ok b g) => Budget.Ok.sup E.ok hg) (x_1 (ieval r_1 (ieval r_2 i)))
                                                           (x_3 i))) (Plot.app (α := fun i => Budget.Ok b (g (a := x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i))) ⊔ x_2 (ieval r_2 i))) (β := fun i x_4 => Budget.Good
  (a := x (ieval r (ieval r_1 (ieval r_2 i)))) b (Card.x (x_1 (ieval r_1 (ieval r_2 i)))) → Card b (x (ieval r (ieval r_1 (ieval r_2 i))))) (Plot.app (α := fun i => Expr (x (ieval r (ieval r_1 (ieval r_2 i))))) (β := fun i x_4 =>
  Budget.Ok b (g (a := x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i))) ⊔ x_2 (ieval r_2 i)) → Budget.Good b x_4 → Card b (x (ieval r (ieval r_1 (ieval r_2 i))))) (Plot.app (α := fun i => Guard s) (β := fun i x_4 =>
  (x_5 : Expr (x (ieval r (ieval r_1 (ieval r_2 i))))) → Budget.Ok b x_4 → Budget.Good b x_5 → Card b (x (ieval r (ieval r_1 (ieval r_2 i))))) (Plot.app (α := fun i => Target s) (β := fun i x =>
  (g : Guard s) → (x_4 : Expr x) → Budget.Ok b g → Budget.Good b x_4 → Card b x) (legal_mk J_3) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 i)))) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Target s) (T := internalSpace Dyn)
  (f := fun x_4 => x) (Plot.asLegal (α := fun i => Target s) ‹Plot (α := fun i => Target s) (S := internalSpace Dyn) x› J_3) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_3) (Plot.app
  (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (x := fun i => g (a := x (ieval r
  (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i))) ⊔ x_2 (ieval r_2 i)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => Union.union
  (self := @Finset.instUnion _ fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                                                                    ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (legal_auto
                                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (claims s)) J_3) (Plot.app (α := fun i => Card b (x (ieval r (ieval r_1
                                                                      (ieval r_2 i))))) (β := fun i x => Guard s) (Plot.app (α := fun i => Target s) (β := fun i x => Card b x → Guard s) (legal_g J_3) (x := fun i => x (ieval r (ieval r_1
                                                                      (ieval r_2 i)))) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Target s) (T := internalSpace Dyn) (f := fun x_4 => x) (Plot.asLegal (α := fun i => Target s) ‹Plot
                                                                      (α := fun i => Target s) (S := internalSpace Dyn) x› J_3) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_3) (Plot.app
                                                                      (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2)
                                                                      (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (x := fun i => x_1 (ieval r_1 (ieval r_2 i))) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x_4 => Card b (x
                                                                      (ieval r x_4))) (T := space) (f := fun x => x_1) (Plot.asLegal (α := fun i => Card b (x (ieval r i))) ‹Plot (α := fun i => Card b (x (ieval r i))) (S := space) x_1› J_3)
                                                                      (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2)
                                                                      (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Guard s) (T := internalSpace Dyn) (f := fun x => x_2) (Plot.asLegal
                                                                      (α := fun i => Guard s) ‹Plot (α := fun i => Guard s) (S := internalSpace Dyn) x_2› J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2)
                                                                      (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (x := fun i => Card.x (x_1 (ieval r_1 (ieval r_2 i)))) (Plot.app (α := fun i => Card b (x (ieval r (ieval r_1 (ieval r_2 i))))) (β := fun i x_4 => Expr (x (ieval r (ieval r_1 (ieval r_2 i))))) (Plot.app (α := fun i => Target s) (β := fun i x => Card b x → Expr x) (legal_x J_3) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 i)))) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Target s) (T := internalSpace Dyn) (f := fun x_4 => x) (Plot.asLegal (α := fun i => Target s) ‹Plot (α := fun i => Target s) (S := internalSpace Dyn) x› J_3) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_3) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (x := fun i => x_1 (ieval r_1 (ieval r_2 i))) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x_4 => Card b (x (ieval r x_4))) (T := space) (f := fun x => x_1) (Plot.asLegal (α := fun i => Card b (x (ieval r i))) ‹Plot (α := fun i =>
                                                                    Card b (x (ieval r i))) (S := space) x_1› J_3) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (x := fun i => (fun {s : AlphabetH} {G : Scale} {b : Budget G s} {a : Target s} (E : Card b a) {g : Guard s} (hg : Budget.Ok b g) => Budget.Ok.sup E.ok hg) (x_1 (ieval r_1 (ieval r_2 i))) (x_3 i)) (plot_proof (p := fun i => Budget.Ok b (g (a := x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i))) ⊔ x_2 (ieval r_2 i))) fun i => (fun {s : AlphabetH} {G : Scale} {b : Budget G s} {a : Target s} (E : Card b a) {g : Guard s} (hg : Budget.Ok b g) => Budget.Ok.sup E.ok hg) (x_1 (ieval r_1 (ieval r_2 i))) (x_3 i))) (x := fun i => good (x_1 (ieval r_1 (ieval r_2 i)))) (plot_proof (p := fun i => Budget.Good (a := x (ieval r (ieval r_1 (ieval r_2 i)))) b (Card.x (x_1 (ieval r_1 (ieval r_2 i))))) fun i => good (x_1 (ieval r_1 (ieval r_2 i))))

namespace Motor
variable {E : H.Ticket A} {g : Guard s} {u v : Op s}

theorem plays_more (pu : H.Plays o u) (silent : H.Silent o (u ▷ E.g)) (hg : b.Ok g)
    (more : H.Silent o (u ▷ g)) :
    H.snap o (u ⋆ₑ E.x) ∈ H.pts (E.plus hg) o :=
  plays_mem (E.plus hg) pu (by rw [Card.plus,Op.load_sup]; exact silent.both more)

/-- A locked test: silence is a function of the delivered point, across
all solutions (players). -/
theorem locked (k : H.Knows o (E.full (H.eye A)) g) (pu : H.Plays o u)
    (silent : H.Silent o (u ▷ E.g)) (hg : b.Ok g) :
    H.snap o (u ⋆ₑ E.x) ∈ H.pts (E.plus hg) o ↔ H.Silent o (u ▷ g) := by
  refine ⟨?_,plays_more pu silent hg⟩
  rintro ⟨v,pv,h,e⟩
  change H.Silent o (v ▷ (E.g ⊔ g)) at h
  rw [Op.load_sup] at h
  have lock := ((pv.live E.good).snap_eq (pu.live E.good)).mp e
  have diff : H.Silent o ((v-u) ▷ E.full (H.eye A)) := by
    rw [Card.full,Op.load_sup,Op.load_only,Op.run_see,Op.sub_act]
    exact (h.fst.load_sub silent E.ok pv.stable pu.stable).both lock
  simpa using h.snd.load_sub (diff.trans (k.play (pv.sub pu))) hg pv.stable (pv.sub pu).stable

theorem pts_plus (hg : b.Ok g) : H.pts (E.plus hg) o ≤ H.pts E o := by
  rintro _ ⟨u,p,h,rfl⟩
  change H.Silent o (u ▷ (E.g ⊔ g)) at h
  rw [Op.load_sup] at h
  exact plays_mem E p h.fst

theorem dim_plus (k : H.Knows ⊤ (E.full (H.eye A)) g) (hg : b.Ok g) :
    H.dim (E.plus hg) = H.dim E - H.delta E.g g := by
  have e : (E.plus hg).full (H.eye A) = E.full (H.eye A) ⊔ g := sup_right_comm ..
  unfold dim width delta
  rw [e,k.exactTop]
  simp [Card.plus]
