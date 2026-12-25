-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.SplicePi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

namespace Cable
variable {r : Reel}

def send (a : Cable r) {w} (f : r.K.Arr a.w w) : Cable r :=
  ⟨_,_,f.comp a.plug⟩

theorem legal_send : Legal (@send r) := by unfold send; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => plot_fun fun J_2 r_3 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app
                                             (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) (Plot.app (legal_J J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app
                                             (legal_ieval_const r_3 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J_2) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_2)
                                             (Plot.app (legal_J J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))) (plot_proof fun i => r.K.arity)) (plot_fun
                                             fun J_3 r_4 x_3 a => legal_auto r.tape.wire J_3))) (Plot.app (legal_w J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2)
                                             (plot_id J_2)))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) a_2) (Plot.app (legal_plug J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                             (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))))) (plot_proof fun i => (x (ieval r_2 (ieval r_3 i))).small)

theorem send_edge (a : Cable r) {w} (f : r.K.Arr a.w w) (Z) :
    (send a f).edge Z = (a.edge Z).image f := by
  dsimp only [send,edge]
  ext
  simp [Zone.mem_image,HX.act_comp]

abbrev Two := fixed Bool
abbrev west : Two := std false
abbrev east : Two := std true
theorem west_ne_east : west ≠ east := by (suffices q0 : ¬false = true from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                             have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                             have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q2)
                                             exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide
theorem cases_two (i : Two) : i = west ∨ i = east := by (suffices q0 : ∀ (i : Bool), i = false ∨ i = true from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 i q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3
                                                              (@Transfer.tr_std q1 Bool false) :); have q5 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 Bool true) :); have q7 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q4 q5)
                                                              (fun (q6 : ShelfModel.Sample) => q0 (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q8 :)
                                                            exact Transfer.doneClose _ _ q10); clear! i; intro i); cases i <;> simp

def both (c : Two → Cable r) : Cable r :=
  (pi c).send
    ((Knobs.eval (fun i => (c i).w) west).pair (Knobs.eval _ east))

theorem legal_both : Legal (@both r) := by unfold both; exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (legal_send J) (Plot.app (Plot.app (Plot.app (legal_pi J) (legal_auto Two J)) (plot_proof fun i =>
                                             Scale.instSmallFixedOfFinite Bool)) a)) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (legal_w J) (Plot.app a (legal_auto west J)))) (Plot.app (legal_w J) (Plot.app a
                                             (legal_auto east J))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pair J) (Plot.app (legal_w J) (Plot.app a (legal_auto west J)))) (Plot.app (legal_w J) (Plot.app a
  (legal_auto east J)))) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) (legal_auto Two J)) (plot_proof fun i => r.K.arity)) (plot_fun fun J_1 r_2 x_1 a_1 => Plot.app (legal_w J_1) (Plot.app (Plot.app (Plot.asLegal a J_1)
  (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))) a_1)))) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J) (legal_auto Two J)) (plot_proof fun i => r.K.arity)) (plot_fun fun J_1 r_2 x_1 a_1 => Plot.app
  (legal_w J_1) (Plot.app (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))) a_1))) (legal_auto west J))) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J) (legal_auto Two J))
  (plot_proof fun i => r.K.arity)) (plot_fun fun J_1 r_2 x_1 a_1 => Plot.app (legal_w J_1) (Plot.app (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))) a_1))) (legal_auto east J)))

theorem both_edge {c : Two → Cable r} (hc : Legal c) (Z) :
    (both c).edge Z = ((c west).edge Z).prod ((c east).edge Z) := by
  apply (send_edge (pi c)
    ((Knobs.eval (fun i => (c i).w) west).pair (Knobs.eval _ east)) Z).trans
  simp only [pi_edge _ hc]
  change (Zone.pi (fun i => (c i).edge Z)).image
    ((Knobs.eval _ west).pair (Knobs.eval _ east)) = _
  ext y
  have p4l_1 : Legal fun i => (c i).w := id fun I => plot_fun fun J r_1 x a => (Plot.app (legal_w J) (Plot.app (hc J) a :) :)
  have p4l_2 : Legal fun i => edge (c i) Z := id fun I => plot_fun fun J r_1 x a => (Plot.app (Plot.app (legal_edge J) (Plot.app (hc J) a :) :) (legal_auto Z J) :)
  simp (disch := assumption) [Zone.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩; simp [hx]
  · rintro ⟨h,k⟩
    refine ⟨r.C.act (Knobs.single _ west) y.fst + r.C.act (Knobs.single _ east) y.snd,
      fun i => ?_,?_⟩
    · (rcases cases_two i with rfl|rfl; exacts [of_eq_true (Eq.trans (congrArg (Zone.contains (edge (c west) Z)) (Eq.trans (Pin.eval_add (r.C.act (Knobs.single (fun i => (c i).w) west) (Pin.fst y)) (r.C.act (Knobs.single (fun i =>
                                     (c i).w) east) (Pin.snd y)) west) (Eq.trans (congr (congrArg HAdd.hAdd (Pin.eval_act_single_self (id fun I => plot_fun fun J r_1 x a => (Plot.app (legal_w J) (Plot.app (hc J) a :) :))))
                                     (Pin.eval_act_single_of_ne west_ne_east (id fun I => plot_fun fun J r_1 x a => (Plot.app (legal_w J) (Plot.app (hc J) a :) :)))) (add_zero (Pin.fst y))))) (eq_true h)), of_eq_true (Eq.trans (congrArg
                                     (Zone.contains (edge (c east) Z)) (Eq.trans (Pin.eval_add (r.C.act (Knobs.single (fun i => (c i).w) west) (Pin.fst y)) (r.C.act (Knobs.single (fun i => (c i).w) east) (Pin.snd y)) east) (Eq.trans (congr
                                     (congrArg HAdd.hAdd (Pin.eval_act_single_of_ne (Ne.symm west_ne_east) (id fun I => plot_fun fun J r_1 x a => (Plot.app (legal_w J) (Plot.app (hc J) a :) :)))) (Pin.eval_act_single_self (id fun I =>
                                     plot_fun fun J r_1 x a => (Plot.app (legal_w J) (Plot.app (hc J) a :) :)))) (zero_add (Pin.snd y))))) (eq_true k))])
    · exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (Eq.trans (congr (congrArg Pin.pair (Eq.trans (Pin.eval_add (r.C.act (Knobs.single (fun i => (c i).w) west) (Pin.fst y)) (r.C.act (Knobs.single (fun i => (c i).w) east)
      (Pin.snd y)) west) (Eq.trans (congr (congrArg HAdd.hAdd (Pin.eval_act_single_self (id fun I => plot_fun fun J r_1 x a => Plot.app (legal_w J) (Plot.app (hc J) a)))) (Pin.eval_act_single_of_ne west_ne_east (id fun I => plot_fun
      fun J r_1 x a => Plot.app (legal_w J) (Plot.app (hc J) a)))) (add_zero (Pin.fst y))))) (Eq.trans (Pin.eval_add (r.C.act (Knobs.single (fun i => (c i).w) west) (Pin.fst y)) (r.C.act (Knobs.single (fun i => (c i).w) east)
      (Pin.snd y)) east) (Eq.trans (congr (congrArg HAdd.hAdd (Pin.eval_act_single_of_ne (Ne.symm west_ne_east) (id fun I => plot_fun fun J r_1 x a => Plot.app (legal_w J) (Plot.app (hc J) a)))) (Pin.eval_act_single_self (id fun I =>
      plot_fun fun J r_1 x a => Plot.app (legal_w J) (Plot.app (hc J) a)))) (zero_add (Pin.snd y))))) (Pin.eta y))) y) (eq_self y))

open Classical

def laid (a b : Cable r) (i : Two) : Cable r := if i = west then a else b
theorem legal_laid : Legal (@laid r) := by unfold laid; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => plot_fun fun J_2 r_3 x_2 a_2 => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2)
                                             (legal_auto Two J_2)) a_2) (legal_auto west J_2)) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) (Plot.app
  (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))

theorem laid_w (a b : Cable r) : laid a b west = a := by simp [laid]
theorem laid_e (a b : Cable r) : laid a b east = b := by simp [laid,Ne.symm west_ne_east]

def prod (a b : Cable r) : Cable r :=
  (both (laid a b)).force (Knobs.prod a.w b.w) (by
    change Knobs.prod (laid a b west).w (laid a b east).w = _
    rw [laid_w,laid_e])

theorem legal_prod : Legal (@prod r) := by unfold prod; exact fun (I : Probe) => plot_fun fun (J : Probe) (r_1 : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → Cable r) (a : Plot x) => plot_fun fun (J_1 : Probe) (r_2 : NSA.Obj.El
                                             (Arr ↑J_1 ↑J)) (x_1 : NSA.Obj.El ↑J_1 → Cable r) (a_1 : Plot x_1) => Plot.app (Plot.app (Plot.app (legal_force J_1) (Plot.app (legal_both J_1) (Plot.app (Plot.app (legal_laid J_1) (Plot.app
                                             (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1))) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_1) (Plot.app (legal_w J_1) (Plot.app (Plot.asLegal a J_1)
                                             (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (Plot.app (legal_w J_1) a_1))) (plot_proof fun (i : NSA.Obj.El ↑J_1) => (fun {r : Reel} (a b : Cable r) => id (Eq.mpr (id (congrArg (fun
  (_a : Cable r) => Knobs.prod _a.w (laid a b east).w = Knobs.prod a.w b.w) (laid_w a b))) (Eq.mpr (id (congrArg (fun (_a : Cable r) => Knobs.prod a.w _a.w = Knobs.prod a.w b.w) (laid_e a b))) (Eq.refl (Knobs.prod a.w b.w))))) (x
  (ieval r_2 i)) (x_1 i))

theorem prod_edge (a b : Cable r) (Z) :
    (prod a b).edge Z = (a.edge Z).prod (b.edge Z) := by
  refine eq_of_heq ((edge_congr _ (both <| laid a b) (force_eq ..) Z).trans ?_)
  refine (heq_of_eq (both_edge (c := laid a b) (by exact fun I => Plot.app (Plot.app (legal_laid I) (legal_auto a I)) (legal_auto b I)) Z)).trans ?_
  suffices ∀ a' b' : Cable r, a' = a → b' = b →
      HEq ((a'.edge Z).prod (b'.edge Z)) ((a.edge Z).prod (b.edge Z)) from
    this _ _ (laid_w a b) (laid_e a b)
  rintro _ _ rfl rfl; rfl

end Cable
