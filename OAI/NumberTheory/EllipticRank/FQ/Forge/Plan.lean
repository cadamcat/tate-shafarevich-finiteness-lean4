-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.IndexLaw
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Motor
public import OAI.NumberTheory.EllipticRank.Engine.Roll

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Forge
open scoped OAI.NumberTheory.EllipticRank.FQ
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

abbrev Lab.model (L : Lab z) := L.motor.model

/-- Common engine tickets. -/
abbrev Plan (a : z.sig.Wire) := Card (stock z) (socket a)

namespace Plan

def nil (a : z.sig.Wire) : Plan a :=
  ⟨⊥,0,(stock z).ok_bot,(stock z).good_zero⟩

def map (E : Plan a) (f : z.sig.Arr a b) : Plan b :=
  (Lab.cold z).motor.image E f

def ker (E : Plan a) (f : z.sig.Arr a b) : Plan a :=
  (Lab.cold z).motor.cutBy E f

def pair (E : Plan a) (F : Plan b) : Plan (prod a b) :=
  (Lab.cold z).motor.product E F

def either (E F : Plan a) := (E.pair F).map (add a)
def both (E F : Plan a) := ((E.pair F).ker (sub a)).map (fst a a)

def run (E : Plan a) (d : Tick z.G) : Plan a := E.move d.mod

def lost (E : Plan a) (d : Tick z.G) : Plan a :=
  (Lab.cold z).motor.kernel E d

def pre (E : Plan a) (d : Tick z.G) (F : Plan a) :=
  let H : Plan a := F.move d.neg_mod
  E.both (H.either ((E.either H).lost d))

end Plan

namespace Lab

variable (L : Lab z)

def zone (L : Lab z) {a : z.sig.Wire} (E : Plan a) : L.model.Zone a := L.motor.zone E

theorem legal_zone : Legal (@zone z L) := L.motor.legal_zone

theorem present {I : Obj} [Testable I] {a : I → z.sig.Wire}
    {U : ∀ i, L.model.Zone (a i)} (h : Legal U) :
    ∃ E : ∀ i, Plan (a i), Legal E ∧ U = fun i => L.zone (E i) :=
  L.motor.present_zone h

theorem rep (U : L.model.Zone a) : ∃ E, U = L.zone E :=
  L.motor.rep_zone U

variable (E : Plan a)

theorem length_eq :
    (L.zone E).dim = L.cost (E.full (seeAll a)) - L.cost E.g := rfl

@[simp] theorem zone_map (f : z.sig.Arr a b) :
    L.zone (E.map f) = (L.zone E).image f :=
  (L.motor.image_zone E f).symm

@[simp] theorem zone_ker (f : z.sig.Arr a b) :
    L.zone (E.ker f) = (L.zone E).ker f :=
  (L.motor.ker_zone E f).symm

@[simp] theorem zone_pair (F : Plan b) :
    L.zone (E.pair F) = (L.zone E).prod (L.zone F) :=
  (L.motor.prod_zone E F).symm

@[simp] theorem zone_either (F : Plan a) :
    L.zone (E.either F) = L.zone E ⊔ L.zone F := by
  rw [Plan.either,zone_map,zone_pair]; rfl

@[simp] theorem zone_both (F : Plan a) :
    L.zone (E.both F) = L.zone E ⊓ L.zone F := by
  rw [Plan.both,zone_map,zone_ker,zone_pair]; rfl

variable (d : Tick z.G)

@[simp] theorem zone_run :
    L.zone (E.run d) = (L.zone E).roll (z.G.res d.val) := by
  rw [Motor.roll_eq_push]; exact (d.push_zone (H:=L.motor) E).symm

@[simp] theorem zone_lost :
    L.zone (E.lost d) = d.ker (L.zone E) :=
  (d.ker_zone (H:=L.motor) E).symm

@[simp] theorem zone_pre (F : Plan a) :
    L.zone (E.pre d F) = (L.zone E).rollPre (z.G.res d.val) (L.zone F) := by
  rw [Motor.pre_eq_pull]
  let H : Plan a := F.move d.neg_mod
  have e : d.push (L.zone H) = L.zone F := d.push_back (H:=L.motor) F
  rw [← e,d.pull_push]
  simp [Plan.pre,H]

@[simp] theorem zone_nil : L.zone (Plan.nil a) = ⊥ := by
  apply bot_unique
  intro o x h
  obtain ⟨i,_,_,rfl⟩ := L.motor.mem_zone (E := Plan.nil a) |>.mp h
  simp [Plan.nil]

end Lab

section
variable {I : Obj.{0}} [z.G.Small I] {w : I → z.sig.Wire}

def planPi (E : ∀ i, Plan (w i)) (hw : Legal w) (he : Legal E) : Plan (pi w) :=
  (Lab.cold z).motor.stack E hw he

@[simp] theorem Lab.zone_planPi (L : Lab z) (E : ∀ i, Plan (w i)) (hw he) :
    L.zone (planPi E hw he) = L.model.piZone (fun i => L.zone (E i)) :=
  (L.motor.pi_zone E hw he).symm

end

theorem legal_planPi : Legal (@planPi z) := (Lab.cold z).motor.legal_stack

namespace Plan

set_option maxHeartbeats 20000000 in
theorem legal_nil : Legal (@nil z) := by unfold nil; exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Card.legal_mk J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
                                                                                               (letters ρ.1.2).Target) (fun ρ => port ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto
                                                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J) (plot_val a))) :) (legal_auto ⊥ J) :)
                                                                                               (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => 0) (Transfer.Prog.plot_push
                                                                                               ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                                               (fixed Alphabet) Transfer.Prog.empty (abc z)) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
                                                                                               (letters ρ.1.2).Target) (fun ρ => port ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto
                                                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J) (plot_val a))))) :) (@plot_proof J (fun i => Budget.Ok
                                                                                               (stock z) ⊥) fun i => nil._proof_1) :) (@plot_proof J (fun i => Budget.Good (stock z) 0) fun i => nil._proof_2 (x i)) :)
theorem legal_map : Legal (@map z) := by unfold map; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app
                                           (Motor.legal_image (Lab.motor (Lab.cold z)) J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                           (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
                                           (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3
theorem legal_ker : Legal (@ker z) := by unfold ker; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app
                                           (Motor.legal_cutBy (Lab.motor (Lab.cold z)) J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                           (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
                                           (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3
theorem legal_pair : Legal (@pair z) := by unfold pair; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app
                                             (Motor.legal_product (Lab.motor (Lab.cold z)) J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                             (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
                                             (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3
theorem legal_either : Legal (@either z) := by unfold either; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_map J_2) (Plot.app (Plot.app
                                                 (Input.legal_pair z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                 (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                 (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                 (plot_id J_2))))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                 (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2)) (Plot.app (Plot.app (Plot.app (Plot.app (Input.legal_add z J_2) (Plot.app (Plot.app (Input.legal_pair z J_2) (Plot.app (Plot.asLegal a J_2)
  (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app
  (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
  ρ.1.2.Sig × ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.1.2.g] ρ.1.2.Sig) (fun ρ => LinearMap.fst (Grid.𝕜 ρ.1.1.2.g) ρ.1.2.Sig ρ.2.Sig) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_2) (plot_val (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_val (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))))) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => ρ.1.2.Sig × ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.1.2.g] ρ.2.Sig) (fun ρ => LinearMap.snd (Grid.𝕜 ρ.1.1.2.g) ρ.1.2.Sig ρ.2.Sig) (Transfer.Prog.plot_push
  ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty z.2) J_2) (plot_val (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_val (Plot.app (Plot.asLegal a J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))))))
theorem legal_both : Legal (@both z) := by unfold both; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_map J_2) (Plot.app (Plot.app
  (Input.legal_pair z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ker J_2) (Plot.app
  (Plot.app (Input.legal_pair z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J_2) (Plot.app
  (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
  (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2)) (Plot.app (Plot.app (Plot.app (Plot.app (Input.legal_sub z J_2) (Plot.app (Plot.app (Input.legal_pair z J_2) (Plot.app (Plot.asLegal a J_2)
  (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app
  (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
  ρ.1.2.Sig × ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.1.2.g] ρ.1.2.Sig) (fun ρ => LinearMap.fst (Grid.𝕜 ρ.1.1.2.g) ρ.1.2.Sig ρ.2.Sig) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_2) (plot_val (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_val (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))))) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => ρ.1.2.Sig × ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.1.2.g] ρ.2.Sig) (fun ρ => LinearMap.snd (Grid.𝕜 ρ.1.1.2.g) ρ.1.2.Sig ρ.2.Sig) (Transfer.Prog.plot_push
                                                      ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto
                                                        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_2) (plot_val (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                        (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_val (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                        (plot_id J_2)))))))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => ρ.1.2.Sig × ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.1.2.g] ρ.1.2.Sig) (fun ρ => LinearMap.fst (Grid.𝕜 ρ.1.1.2.g) ρ.1.2.Sig ρ.2.Sig) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_2) (plot_val (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_val (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))))
theorem legal_run : Legal (@run z) := by unfold run; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Card.legal_move J_2) (Transfer.Prog.plot_read
                                           ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => (letters ρ.1.2).Target) (fun ρ => port ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto
                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_2) (plot_val (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                           (legal_ieval_const r_1 J_2) (plot_id J_2)))))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (plot_val a_2)) (plot_proof fun i => (fun {z} d =>
  Tick.mod d) (x_2 i))
theorem legal_lost : Legal (@lost z) := by unfold lost; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Motor.legal_kernel (Lab.motor (Lab.cold z)) J_2)
                                             (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                             (plot_id J_2)))) a_2
theorem legal_pre : Legal (@pre z) := by unfold pre; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (legal_both J_3)
                                           (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3)
                                           (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_either J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app
  (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Card.legal_move J_3) (Transfer.Prog.plot_read
  ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => (letters ρ.1.2).Target) (fun ρ => port ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))))) a_3)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => -ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_3) (plot_val (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_proof fun i => (fun {z} d => Tick.neg_mod d) (x_2 (ieval r_2 i))))) (Plot.app (Plot.app (Plot.app (legal_lost J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3)
  (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_either J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app
  (Plot.app (Plot.app (Card.legal_move J_3) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => (letters ρ.1.2).Target) (fun ρ => port ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ =>
  Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3)
  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))))) a_3) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => -ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_3) (plot_val
  (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_proof
  fun i => (fun {z} d => Tick.neg_mod d) (x_2 (ieval r_2 i)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
