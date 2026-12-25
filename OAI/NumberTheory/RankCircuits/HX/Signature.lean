-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.Obs
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope
public import OAI.NumberTheory.RankCircuits.NSA.Sections
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Prod

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA

set_option synthInstance.maxSize 4096

structure Knobs where
  Wire : Type 1
  Arr : Wire → Wire → Type
  ar : NSA.Obj.{0} → Prop

  [wireLaw : Law Wire (internalSpace Dyn.{1})]
  [arrLaw : ∀ A B, Law (Arr A B) (internalSpace Dyn.{0})]
  [allWire : AllLegal Wire]
  [allArr : ∀ A B, AllLegal (Arr A B)]
  [group : ∀ A B, AddCommGroup (Arr A B)]

  prodCore : Wire → Wire → Wire
  idCore : ∀ A, Arr A A
  compCore : ∀ {A B D}, Arr B D → Arr A B → Arr A D
  pairCore : ∀ {A B D}, Arr D A → Arr D B → Arr D (prodCore A B)
  fstCore : ∀ A B, Arr (prodCore A B) A
  sndCore : ∀ A B, Arr (prodCore A B) B
  inlCore : ∀ A B, Arr A (prodCore A B)
  inrCore : ∀ A B, Arr B (prodCore A B)
  piCore : ∀ {I : NSA.Obj.{0}}, (I → Wire) → Wire
  tupleCore : ∀ {A} {I : NSA.Obj.{0}} {W : I → Wire}, (∀ i, Arr A (W i)) → Arr A (piCore W)
  evalCore : ∀ {I : NSA.Obj.{0}} (W : I → Wire) (i : I), Arr (piCore W) (W i)
  diagCore : ∀ (I : NSA.Obj.{0}) (A : Wire), Arr A (piCore (fun _ : I => A))
  singleCore : ∀ {I : NSA.Obj.{0}} (W : I → Wire) (i : I), Arr (W i) (piCore W)
  subtotalCore : ∀ {I : NSA.Obj.{0}} (A : Wire), IPred I → Arr (piCore (fun _ : I => A)) A

namespace Knobs

attribute [instance] wireLaw arrLaw allWire allArr group

class Ar (K : Knobs) (I : NSA.Obj.{0}) : Prop where
  size : K.ar I

variable {K : Knobs} {A B D E : K.Wire} {I : NSA.Obj.{0}}

def prod : K.Wire → K.Wire → K.Wire :=
  @prodCore K

def id : ∀ A, K.Arr A A :=
  @idCore K

def Arr.comp : ∀ {A B D}, K.Arr B D → K.Arr A B → K.Arr A D :=
  @compCore K

def Arr.pair : ∀ {A B D}, K.Arr D A → K.Arr D B → K.Arr D (prod A B) :=
  @pairCore K

def fst : ∀ A B, K.Arr (prod A B) A :=
  @fstCore K

def snd : ∀ A B, K.Arr (prod A B) B :=
  @sndCore K

def inl : ∀ A B, K.Arr A (prod A B) :=
  @inlCore K

def inr : ∀ A B, K.Arr B (prod A B) :=
  @inrCore K

def pi : ∀ {I : NSA.Obj.{0}}, (I → K.Wire) → K.Wire :=
  @piCore K

def tuple : ∀ {A} {I : NSA.Obj.{0}} {W : I → K.Wire}, (∀ i, K.Arr A (W i)) → K.Arr A (pi W) :=
  @tupleCore K

def eval : ∀ {I : NSA.Obj.{0}} (W : I → K.Wire) (i : I), K.Arr (pi W) (W i) :=
  @evalCore K

def diag : ∀ (I : NSA.Obj.{0}) (A : K.Wire), K.Arr A (pi (fun _ : I => A)) :=
  @diagCore K

def single : ∀ {I : NSA.Obj.{0}} (W : I → K.Wire) (i : I), K.Arr (W i) (pi W) :=
  @singleCore K

def subtotal : ∀ {I : NSA.Obj.{0}} (A : K.Wire), IPred I → K.Arr (pi (fun _ : I => A)) A :=
  @subtotalCore K

def Arr.prod (f : K.Arr A B) (g : K.Arr D E) :
    K.Arr (prod A D) (prod B E) :=
  (f.comp (fst _ _)).pair (g.comp (snd _ _))

def swap (A B : K.Wire) : K.Arr (prod A B) (prod B A) :=
  (snd _ _).pair (fst _ _)

def add (A : K.Wire) : K.Arr (prod A A) A := fst _ _ + snd _ _
def sub (A : K.Wire) : K.Arr (prod A A) A := fst _ _ - snd _ _

def block {W Z : I → K.Wire} (f : ∀ i, K.Arr (W i) (Z i)) :
    K.Arr (pi W) (pi Z) :=
  tuple (fun i => (f i).comp (eval W i))

def codiag (I : NSA.Obj.{0}) (A : K.Wire) :
    K.Arr (pi (fun _ : I => A)) A :=
  subtotal A IPred.fullP

class Coherent (K : Knobs) : Prop where
  legal_zero : Legal (fun A B => (0 : K.Arr A B))
  legal_hadd : Legal (fun A B (f g : K.Arr A B) => f+g)
  legal_neg : Legal (fun A B (f : K.Arr A B) => -f)
  legal_hsub : Legal (fun A B (f g : K.Arr A B) => f-g)
  legal_prod : Legal (@prod K)
  legal_id : Legal (@id K)
  legal_comp : Legal (@Arr.comp K)
  legal_pair : Legal (@Arr.pair K)
  legal_fst : Legal (@fst K)
  legal_snd : Legal (@snd K)
  legal_inl : Legal (@inl K)
  legal_inr : Legal (@inr K)
  legal_pi : Legal (fun I [K.Ar I] => @pi K I)
  legal_tuple : Legal (fun A I [K.Ar I] => @tuple K A I)
  legal_eval : Legal (fun I [K.Ar I] => @eval K I)
  legal_diag : Legal (fun I [K.Ar I] => @diag K I)
  legal_single : Legal (fun I [K.Ar I] => @single K I)
  legal_subtotal : Legal (fun I [K.Ar I] => @subtotal K I)

  fst_inl (A B : K.Wire) : (fst A B).comp (inl ..) = id A
  fst_inr (A B : K.Wire) : (fst A B).comp (inr ..) = 0
  snd_inl (A B : K.Wire) : (snd A B).comp (inl ..) = 0
  snd_inr (A B : K.Wire) : (snd A B).comp (inr ..) = id B
  sum_id (A B : K.Wire) :
    (inl A B).comp (fst ..) + (inr A B).comp (snd ..) = id _
  fst_pair {A B D : K.Wire} (f : K.Arr D A) (g : K.Arr D B) : (fst ..).comp (f.pair g) = f
  snd_pair {A B D : K.Wire} (f : K.Arr D A) (g : K.Arr D B) : (snd ..).comp (f.pair g) = g

  eval_diag {I : NSA.Obj.{0}} [K.Ar I] (A : K.Wire) (i : I) :
    (eval (fun _ => A) i).comp (diag _ _) = id A
  subtotal_empty {I : NSA.Obj.{0}} [K.Ar I] {A : K.Wire} :
    subtotal (I := I) A IPred.emptyP = 0
  subtotal_plus {I : NSA.Obj.{0}} [K.Ar I] (A : K.Wire) {p : IPred I} {i : I} (hi : i ∉ p) :
    subtotal A (IPred.plus i p) = eval (fun _ => A) i + subtotal A p
  eval_tuple {I : NSA.Obj.{0}} [K.Ar I] {A : K.Wire} {W : I → K.Wire} {f : ∀ i, K.Arr A (W i)} {i : I}
      (hW : Legal W) (hf : Legal f) :
    (eval W i).comp (tuple f) = f i
  eval_single_self {I : NSA.Obj.{0}} [K.Ar I] {W : I → K.Wire} {i : I} (hW : Legal W) :
    (eval W i).comp (single W i) = id _
  eval_single_of_ne {I : NSA.Obj.{0}} [K.Ar I] {W : I → K.Wire} {i j : I} (h : j ≠ i) (hW : Legal W) :
    (eval W j).comp (single W i) = 0
  codiag_single {I : NSA.Obj.{0}} [K.Ar I] (A : K.Wire) (i : I) :
    (codiag I A).comp (single (fun _ => A) i) = id _
  comp_codiag {I : NSA.Obj.{0}} [K.Ar I] {A B : K.Wire} (f : K.Arr A B) :
    f.comp (codiag I A) = (codiag I B).comp (block (fun _ => f))

attribute [simp] Coherent.subtotal_empty

variable [K.Coherent]

theorem legal_Arr_prod : Legal (@Arr.prod K) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun fun J_5 r_4 x_5 a =>
                                                     Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_pair J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
                                                     (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app
                                                     (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Coherent.legal_prod J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app
                                                     (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                     (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                     (plot_id J_5))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_comp J_5) (Plot.app (Plot.app (Coherent.legal_prod J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5)
                                                     (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                     (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                     (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                     (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
                                                     (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app
                                                     (legal_ieval_const r_4 J_5) (plot_id J_5)))) (Plot.app (Plot.app (Coherent.legal_fst J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app
                                                     (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app
                                                     (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.app
  (Plot.app (Plot.app (Plot.app (Coherent.legal_comp J_5) (Plot.app (Plot.app (Coherent.legal_prod J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
  (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) ‹Plot x_5›) (Plot.app (Plot.app (Coherent.legal_snd J_5)
  (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
  (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))
theorem legal_swap : Legal (@swap K) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_pair J_1) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J_1)
                                             (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (Coherent.legal_prod J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                             (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Coherent.legal_snd J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app
  (Plot.app (Coherent.legal_fst J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
theorem legal_add : Legal (@add K) := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_hadd J) (Plot.app (Plot.app (Coherent.legal_prod J) ‹Plot x›) ‹Plot x›)) ‹Plot x›) (Plot.app (Plot.app
                                           (Coherent.legal_fst J) ‹Plot x›) ‹Plot x›)) (Plot.app (Plot.app (Coherent.legal_snd J) ‹Plot x›) ‹Plot x›)
theorem legal_sub : Legal (@sub K) := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_hsub J) (Plot.app (Plot.app (Coherent.legal_prod J) ‹Plot x›) ‹Plot x›)) ‹Plot x›) (Plot.app (Plot.app
                                           (Coherent.legal_fst J) ‹Plot x›) ‹Plot x›)) (Plot.app (Plot.app (Coherent.legal_snd J) ‹Plot x›) ‹Plot x›)
theorem legal_block : Legal (fun I [K.Ar I] => @block K I) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app
                                                                   (Plot.app (Plot.app (Plot.app (Coherent.legal_tuple J_4) (Plot.app (Plot.app (Plot.app (Coherent.legal_pi J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app
                                                                   (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof
                                                                   fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                                   (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
                                                                   (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app
                                                                   (legal_ieval_const r_3 J_4) (plot_id J_4)))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_comp J_5) (Plot.app (Plot.app
  (Plot.app (Coherent.legal_pi J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5))))) ‹Plot x_5›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) ‹Plot x_5›)) (Plot.app (Plot.app
  (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) ‹Plot x_5›)) (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_eval J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5)
  (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3
  (ieval r_4 i)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) ‹Plot x_5›))
theorem legal_codiag : Legal (fun I [K.Ar I] => @codiag K I) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_subtotal J_2)
                                                                     (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i => x_1
                                                                     (ieval r_1 i))) ‹Plot x_2›) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (fun ρ x => True) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type)
  (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))

end Knobs

structure Sig (G : Scale) extends Knobs where
  [coherent : toKnobs.Coherent]
  arity {I : NSA.Obj.{0}} [G.Small I] : toKnobs.Ar I

attribute [instance] Sig.coherent Sig.arity

end OAI.NumberTheory.RankCircuits.HX
