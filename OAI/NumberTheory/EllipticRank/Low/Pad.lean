-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Booth
public import OAI.NumberTheory.EllipticRank.Low.Portal

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

abbrev tune := b.s.tune

abbrev lane (a : b.W) (p) := b.oven p (bay a)

theorem legal_lane : Legal b.lane := by unfold lane; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_oven b J_1) ‹Plot x_1›) (Plot.app (legal_bay J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1)
  (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))

/-- Arrows on a lane. -/
theorem descLane (f : b.reel.sig.Arr a c) (p) :
    Descends (b.lane a p) (b.lane c p) (up f) :=
  let j : b.J := Classical.ofNonempty
  ⟨b.Q.red_carries _ _ _ _ (b.cold.n.image f j),
   b.Q.red_carries _ _ _ _ (b.cold.d.image f j)⟩

def wireLane (f : b.reel.sig.Arr a c) (p) :=
  (b.descLane f p).hom

open Classical

/-- Zero-off-label map. -/
def flash (a : b.W) (p l) : b.lane a p ⟶ₕ b.lane a l :=
  if h : p = l then Hom.ofEq (by rw [h]) else 0

theorem legal_flash : Legal b.flash := by unfold flash; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → W b) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                            (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El b.P) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : NSA.Obj.El ↑J_2 → NSA.Obj.El b.P) (a : Plot x_2) => plot_dite
                                            (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2) (legal_auto b.P J_2)) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›) (plot_fun fun
                                            (J_3 : Probe) (r_2 : NSA.Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : ∀ (j : NSA.Obj.El ↑J_3), x_1 (ieval r_1 (ieval r_2 j)) = x_2 (ieval r_2 j)) (a : Plot x_3) => Plot.app (Plot.app (Plot.app
                                            (Hom.legal_ofEq J_3) (Plot.app (Plot.app (legal_lane b J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                            (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
                                            (Plot.app (legal_lane b J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                            (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (plot_proof fun (i : NSA.Obj.El ↑J_3) => (fun (b : Booth) (a : W b)
                                            (p l : NSA.Obj.El b.P) (h : p = l) => Eq.mpr (_root_.id (congrArg (fun (_a : NSA.Obj.El b.P) => lane b a _a = lane b a l) h)) (Eq.refl (lane b a l))) b (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1
                                            (ieval r_1 (ieval r_2 i))) (x_2 (ieval r_2 i)) (x_3 i))) (plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : ∀ (j : NSA.Obj.El ↑J_3), ¬x_1 (ieval r_1 (ieval r_2 j)) = x_2
  (ieval r_2 j)) (a : Plot x_3) => Plot.app (Plot.app (Hom.legal_zero J_3) (Plot.app (Plot.app (legal_lane b J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (legal_lane b J_3) (Plot.app
  (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))))

@[simp] theorem flash_self (p) : b.flash a p p = Hom.id _ := by rw [flash,dif_pos rfl]; rfl

theorem flash_wire (f : b.reel.sig.Arr a c) (p l) {o} (x : (b.lane a p).El o) :
    b.wireLane f l (b.flash a p l x) = b.flash c p l (b.wireLane f p x) := by
  by_cases e : p = l
  · subst l; simp
  · simp [flash,e]

def pad (a : b.W) (p) : b.tune.film (b.lane a p) ⟶ₕ b.hot.box a :=
  Hom.pi fun k => (b.flash a p (b.label k)).comp (Hom.eval _ (isnd k))

theorem get_pad {p o} (x : (b.tune.film (b.lane a p)).El o) (k) :
    (b.pad a p x).eval k = b.flash a p (b.label k) (x.eval (isnd k)) := by
  rw [pad,Hom.eval_pi (hA := by exact fun I => Plot.app (Hall.legal_room (hot b) I) (legal_auto a I))
    (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Tune.film (tune b) (lane b a p)) J)) (legal_auto (lane b a p) J)) (Plot.app (Plot.app (legal_lane b J)
                (legal_auto a J)) (Plot.app (legal_label b J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (legal_flash b J) (legal_auto a J)) (legal_auto p J)) (Plot.app (legal_label b J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app
    (Hom.legal_eval J) (legal_auto (Booth.J b) J)) (plot_proof fun i => (fun b => (tune b).small) b)) (plot_fun fun J_1 r x a_2 => legal_auto (lane b a p) J_1)) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Booth.I b)) (Booth.J b)) J) ‹Plot x›)))),Hom.comp_apply]; simp

attribute [local instance] topSmall

theorem shift_pad (f : b.reel.sig.Arr a c) (p) :
    (b.hot.shift f).comp (b.pad a p) =
      (b.pad c p).comp (b.tune.shot (b.wireLane f p)) := by
  ext x k
  rw [Hom.comp_apply,Hom.comp_apply,Hall.eval_shift,get_pad,get_pad,Tune.eval_shot]
  exact b.flash_wire f p _ _

theorem dark {p} (hp : p ∉ b.labels) {o} (x : (b.lane a p).El o) : x = 0 := by
  induction x using El.ind with | view x hx =>
  change x ∈ₕ b.Q.red p _ at hx
  rw [b.Q.red_off hp, Zone.mem_bot] at hx
  subst x; rfl

theorem stars {p} (hp : p ∈ b.labels) (j : b.J) :
    ∃ k, b.label k = p ∧ isnd k = j :=
  ⟨ipair (isub p (HFinset.mem_pred.mpr hp)) j, by simp [label], by simp⟩

theorem mono_pad (a : b.W) (p) : (b.pad a p).Injective := by
  rw [← Hom.ker_eq_bot_iff]
  apply bot_unique
  rw [Sub.le_iff]
  intro x hx
  rw [Hom.mem_ker] at hx
  rw [Sub.mem_bot]
  ext j
  rw [El.eval_zero]
  by_cases hp : p ∈ b.labels
  · obtain ⟨k,hk,w⟩ := b.stars hp j
    have key := b.get_pad x k
    rw [hx,El.eval_zero] at key
    change (0 : (b.lane a (b.label k)).El ⊤) = _ at key
    rw [hk,w,flash_self,Hom.id_apply] at key
    exact key.symm
  · exact b.dark hp _

end Booth
