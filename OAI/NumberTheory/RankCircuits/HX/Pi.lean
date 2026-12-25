-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Licit
public import OAI.NumberTheory.RankCircuits.HX.Hom
public import OAI.NumberTheory.RankCircuits.NSA.Select

/-!
# Hyperproducts
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

variable {I : NSA.Obj.{0}}


namespace Pin

variable {W : I → kx.Wire}

def eval (x : C.Pin s (Knobs.pi W)) (i : I) : C.Pin s (W i) :=
  C.act (Knobs.eval W i) x

theorem legal_eval : Legal (fun (I : NSA.Obj) [kx.Ar I] => @eval G kx C s I) := by unfold eval; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun
                                                                                     fun J_4 r_3 x_4 a_4 => Plot.app (Plot.app (Plot.app (Plot.app (C.legal_act s J_4) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_4) (Plot.app
                                                                                     (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                                                     (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a_4)) (Plot.app (Plot.app (Plot.app (Plot.app
                                                                                     (Knobs.Coherent.legal_eval J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))
                                                                                     (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_4)) (Plot.app
  (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))

@[simp] theorem act_eval (x : C.Pin s (Knobs.pi W)) (i : I) :
    C.act (Knobs.eval W i) x = x.eval i := rfl

variable (x y : C.Pin s (Knobs.pi W)) (i : I)
@[simp] theorem eval_zero : (0 : C.Pin s (Knobs.pi W)).eval i = 0 := act_zero _
@[simp] theorem eval_add : (x+y).eval i = x.eval i + y.eval i := C.act_add ..
@[simp] theorem eval_neg : (-x).eval i = -x.eval i := act_neg ..
@[simp] theorem eval_sub : (x-y).eval i = x.eval i - y.eval i := act_sub ..

variable [s.q.Small I]

def pi (p : ∀ i, C.Pin s (W i)) : C.Pin s (Knobs.pi W) := C.tuple p
theorem legal_pi : Legal (@pi G kx C s) := by unfold pi; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app
                                                (C.legal_tuple s J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                                                (plot_proof fun i => x_2 (ieval r_2 i))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) a_3

@[simp] theorem eval_pi {p : ∀ i, C.Pin s (W i)}
    (hW : Legal W) (hp : Legal p) :
    (pi p).eval i = p i := C.tuple_eval hW hp i

theorem pi_ext {x y : C.Pin s (Knobs.pi W)}
    (h : ∀ i, x.eval i = y.eval i) (hW : Legal W) : x = y :=
  C.tuple_ext hW _ _ h


@[simp] theorem pi_eta (hW : Legal W) : pi (fun i => x.eval i) = x := by
  refine pi_ext (hW := by exact fun I => hW I) ?_
  have := s.small I
  exact of_eq_true
          (Eq.trans
            (forall_congr fun i =>
              Eq.trans
                (congrFun'
                  (congrArg Eq
                    (eval_pi i (id fun I => hW I)
                      (id fun I_1 =>
                        plot_fun fun J r x_1 a =>
                          Plot.app
                            (Plot.app
                              (Plot.app
                                (Plot.app (Plot.app (legal_eval J) (legal_auto I J))
                                  (plot_proof fun i => kx.arity))
                                (hW J))
                              (legal_auto x J))
                            a)))
                  (eval x i))
                (eq_self (eval x i)))
            (implies_true (NSA.Obj.El I)))

@[simp] theorem pi_zero (hW : Legal W) :
    pi (fun i => (0 : C.Pin s (W i))) = 0 := by
  refine pi_ext (hW := by exact fun I => hW I) ?_
  exact of_eq_true
          (Eq.trans
            (forall_congr fun i =>
              Eq.trans
                (congr
                  (congrArg Eq
                    (eval_pi i (id fun I => hW I)
                      (id fun I_1 =>
                        plot_fun fun J r x a => Plot.app (C.legal_zero s J) (Plot.app (hW J) a))))
                  (eval_zero i))
                (eq_self 0))
            (implies_true (NSA.Obj.El I)))

end Pin

namespace Zone
open Classical

variable [G.Small I] {W : I → kx.Wire}

/-- Product zone. -/
def pi (U : ∀ i, C.Zone (W i)) : C.Zone (Knobs.pi W) :=
  if Legal W ∧ Legal U then C.piZone U else ⊥

theorem legal_pi : Legal (@pi G kx C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small G (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → NSA.Obj.El
    (x i) → kx.Wire), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → (i_1 : NSA.Obj.El (x i)) → C.Zone (x_2 i i_1)), Plot x_3 → Plot fun i => pi (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun
    fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex
    (Plot.reindex a_1 r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex a_2 r_2) x_3 a_3
  refine fun T I hI _m _hm W hW U hU => (?_ : Plot fun i => pi (U i))
  simp only [pi, if_pos (And.intro (hW.legal _) (hU.legal _))]
  exact Plot.app (Plot.app (Plot.app (Plot.app (C.legal_piZone T) hI) (plot_proof fun i => _m i)) hW) hU

variable {U V : ∀ i, C.Zone (W i)}

@[simp] theorem mem_pi [s.q.Small I] {x : C.Pin s (Knobs.pi W)}
    (hW : Legal W) (hU : Legal U) :
    x ∈ₕ pi U ↔ ∀ i, x.eval i ∈ₕ U i := by
  rw [pi, if_pos ⟨hW,hU⟩]
  exact C.repr_pi hW hU x

theorem image_eval_pi_le (U : ∀ i, C.Zone (W i)) (i : I) :
    (pi U).image (Knobs.eval W i) ≤ U i := by
  rw [image_le_iff]
  intro x hx
  by_cases h : Legal W ∧ Legal U
  · exact (mem_pi h.1 h.2).mp hx i
  rw [pi, if_neg h, mem_bot] at hx
  simp [hx]


theorem eval_mem {x : C.Pin s (Knobs.pi W)} (h : x ∈ₕ pi U) (i : I) :
    x.eval i ∈ₕ U i :=
  image_eval_pi_le U i (act_mem_image _ h)

theorem pi_mono (h : ∀ i, U i ≤ V i)
    (hW : Legal W) (hV : Legal V) :
    pi U ≤ pi V := by
  rw [le_iff]
  intro x hx
  rw [mem_pi (hW := by exact fun I => hW I) (hU := by exact fun I => hV I)]
  exact fun i => h i (eval_mem hx i)

@[simp] theorem pi_bot :
    pi (fun i => (⊥ : C.Zone (W i))) = ⊥ := by
  by_cases hW : Legal W
  · ext x
    rw [mem_bot,mem_pi (hW := by exact fun I => hW I) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_bot J) (Plot.app (hW J) a))]
    simp only [mem_bot]
    exact ⟨fun h => Pin.pi_ext (hW := by exact fun I => hW I) (fun i => by simp [h]), fun h => by simp [h]⟩
  simp [pi,hW]

end Zone

variable [G.Small I]

namespace Obj
open Classical

def piNum (X : I → C.Obj) : C.Zone (Knobs.pi fun i => (X i).wire) :=
  if Legal X then Zone.pi (fun i => (X i).num)
  else Zone.pi (fun i => (X i).den)

theorem legal_piNum : Legal (@piNum G kx C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small G (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → NSA.Obj.El (x i) → HX.Obj C), Plot x_2 → Plot fun i => piNum (x_2 i) from
    fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun T I hI _m _hm X hX => (?_ : Plot fun i => piNum (X i))
  simp only [piNum,if_pos (hX.legal _)]
  exact Plot.app
          (Plot.app (Plot.app (Plot.app (Zone.legal_pi T) hI) (plot_proof fun i => _m i))
            (plot_fun fun J r x a =>
              Plot.app (legal_wire J)
                (Plot.app (Plot.app (Plot.asLegal hX J) (Plot.app (legal_ieval_const r J) (plot_id J))) a)))
          (plot_fun fun J r x a =>
            Plot.app (legal_num J)
              (Plot.app (Plot.app (Plot.asLegal hX J) (Plot.app (legal_ieval_const r J) (plot_id J))) a))


/-- Hyperproduct, notation `Πₕ i, X i`. Arity small at the finest
precision; also need small at `s` to observe product semantics at `s`.
The operation is total, but intended for legal families. -/
abbrev pi (X : I → C.Obj) : C.Obj where
  wire := Knobs.pi fun i => (X i).wire
  den := Zone.pi fun i => (X i).den
  num := piNum X
  le := by
    by_cases hX : Legal X
    · rw [piNum,if_pos hX]
      exact Zone.pi_mono (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hX J) a)) (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_num J) (Plot.app (hX J) a)) (fun i => (X i).le)
    rw [piNum,if_neg hX]

theorem legal_pi : Legal (@pi G kx C) := by unfold pi; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → Obj) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑J))
                                              (x_1 : ∀ (j : NSA.Obj.El ↑J_1), Scale.Small G (x (ieval r j))) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → NSA.Obj.El (x
                                              (ieval r (ieval r_1 j))) → HX.Obj C) (a_2 : Plot x_2) => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_2) (Plot.app
                                              (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun (i : NSA.Obj.El ↑J_2) => kx.arity)) (plot_fun fun (J_3 : Probe)
                                              (r_2 : NSA.Obj.El (Arr ↑J_3 ↑J_2)) (x_3 : (j : NSA.Obj.El ↑J_3) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 j))))) (a : Plot x_3) => Plot.app (legal_wire J_3) (Plot.app (Plot.app
                                              (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))) a)))) (Plot.app (Plot.app (Plot.app (legal_piNum J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                              (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun (i : NSA.Obj.El ↑J_2) => x_1 (ieval r_1 i))) a_2)) (Plot.app (Plot.app (Plot.app (Plot.app
                                              (Zone.legal_pi J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun (i : NSA.Obj.El ↑J_2) => x_1
                                              (ieval r_1 i))) (plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (Arr ↑J_3 ↑J_2)) (x_3 : (j : NSA.Obj.El ↑J_3) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 j))))) (a : Plot x_3) => Plot.app
                                              (legal_wire J_3) (Plot.app (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))) a))) (plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (Arr ↑J_3 ↑J_2))
                                              (x_3 : (j : NSA.Obj.El ↑J_3) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 j))))) (a : Plot x_3) => Plot.app (legal_den J_3) (Plot.app (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
                                              (legal_ieval_const r_2 J_3) (plot_id J_3))) a)))) (plot_proof fun (i : NSA.Obj.El ↑J_2) =>
  (fun {G : Scale} {kx : Sig G} {C : HX G kx} {I : Obj} [Scale.Small G I] (X : NSA.Obj.El I → HX.Obj C) => if hX : Legal X then Eq.mpr (id (congrArg (fun (_a : C.Zone (Knobs.pi fun (i : NSA.Obj.El I) => (X i).wire)) => (Zone.pi fun
  (i : NSA.Obj.El I) => (X i).den) ≤ _a) (piNum.eq_1 X))) (Eq.mpr (id (congrArg (fun (_a : C.Zone (Knobs.pi fun (i : NSA.Obj.El I) => (X i).wire)) => (Zone.pi fun (i : NSA.Obj.El I) => (X i).den) ≤ _a) (if_pos hX))) (Zone.pi_mono (fun
  (i : NSA.Obj.El I) => (X i).le) (fun (I_1 : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El I) (a : Plot x) => Plot.app (legal_wire J) (Plot.app (hX J) a)) fun (I_1 : Probe) => plot_fun
  fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El I) (a : Plot x) => Plot.app (legal_num J) (Plot.app (hX J) a))) else Eq.mpr (id (congrArg (fun (_a : C.Zone (Knobs.pi fun (i : NSA.Obj.El I) => (X i).wire)) =>
  (Zone.pi fun (i : NSA.Obj.El I) => (X i).den) ≤ _a) (piNum.eq_1 X))) (Eq.mpr (id (congrArg (fun (_a : C.Zone (Knobs.pi fun (i : NSA.Obj.El I) => (X i).wire)) => (Zone.pi fun (i : NSA.Obj.El I) => (X i).den) ≤ _a) (if_neg hX))) (le_refl
  (Zone.pi fun (i : NSA.Obj.El I) => (X i).den)))) (x_2 i))

end Obj


scoped notation3 "Πₕ " (...) ", " r:(scoped f => Obj.pi f) => r

variable {X : I → C.Obj}

namespace Obj

theorem pi_wire :
    (Πₕ i, X i).wire = Knobs.pi fun i => (X i).wire := rfl

theorem pi_den :
    (Πₕ i, X i).den = Zone.pi fun i => (X i).den := rfl

theorem pi_num (hX : Legal X) :
    (Πₕ i, X i).num = Zone.pi fun i => (X i).num :=
  if_pos hX

theorem pi_num_not (hX : ¬ Legal X) :
    (Πₕ i, X i).num = (Πₕ i, X i).den :=
  if_neg hX

end Obj

theorem Descends.eval (X : I → C.Obj) (i : I) :
    Descends (Πₕ i, X i) (X i) (Knobs.eval (fun i => (X i).wire) i) := by
  constructor
  · by_cases hX : Legal X
    · rw [Obj.pi_num (hX := by exact fun I => hX I)]
      exact Zone.image_eval_pi_le ..
    rw [Obj.pi_num_not hX,Obj.pi_den]
    exact (Zone.image_eval_pi_le ..).trans (X i).le
  · rw [Obj.pi_den]
    exact Zone.image_eval_pi_le ..

def Hom.eval (X : I → C.Obj) (i : I) : (Πₕ i, X i) ⟶ₕ X i :=
  (Descends.eval X i).hom

theorem Hom.legal_eval : Legal (@Hom.eval G kx C) := by unfold Hom.eval; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app
                                                          (Plot.app (Descends.legal_hom J_3) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                          (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (plot_fun fun J_4 r_3 x_4 a => Plot.app
                                                          (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a))) (Plot.app (Plot.app (Plot.asLegal a_2 J_3)
                                                          (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))) a_3)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                          (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => kx.arity)) (plot_fun
                                                          fun J_4 r_3 x_4 a => Plot.app (Obj.legal_wire J_4) (Plot.app (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                          (plot_id J_4)))) a))) a_3)) (plot_proof fun i => Descends.eval (x_2 (ieval r_2 i)) (x_3 i))

namespace Obj.El

def eval (x : (Πₕ i, X i).El s) (i : I) : (X i).El s :=
  Hom.eval X i x

theorem legal_eval : Legal (@eval G kx C s) := by unfold eval; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => Plot.app
                                                    (Plot.app (Plot.app (Plot.app (Hom.legal_apply J_4) (Plot.app (Plot.app (Plot.app (legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                    (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))
                                                    (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                    (plot_id J_5))))) a))) (Plot.app (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a_4)) (Plot.app (Plot.app
                                                    (Plot.app (Plot.app (Hom.legal_eval J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
                                                    (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                    (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_4)) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))


@[simp] theorem _root_.OAI.NumberTheory.RankCircuits.HX.Hom.eval_apply
    (x : (Πₕ i, X i).El s) (i : I) :
    Hom.eval X i x = x.eval i := rfl

section
variable (x y : (Πₕ i, X i).El s) (i : I)

@[simp] theorem eval_zero : (0 : (Πₕ i, X i).El s).eval i = 0 := Hom.apply_zero _
@[simp] theorem eval_add : (x+y).eval i = x.eval i + y.eval i := Hom.apply_add ..
@[simp] theorem eval_neg : (-x).eval i = -x.eval i := Hom.apply_neg ..
@[simp] theorem eval_sub : (x-y).eval i = x.eval i - y.eval i := Hom.apply_sub ..

@[simp] theorem eval_view (p : C.Pin s (Πₕ i, X i).wire) (hp : p ∈ₕ (Πₕ i, X i).num) :
    ((Πₕ i, X i).view p hp).eval i = (X i).view (p.eval i) ((Descends.eval X i).num hp) := by
  simp only [eval,Hom.eval]
  simp

end


@[ext] theorem pi_ext [s.q.Small I] {x y : (Πₕ i, X i).El s}
    (h : ∀ i, x.eval i = y.eval i) : x = y := by
  induction x using El.ind with | view p hp =>
  induction y using El.ind with | view r hr =>
  rw [view_eq]
  by_cases hX : Legal X
  · rw [pi_den, Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hX J) a)) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_den J) (Plot.app (hX J) a))]
    simpa using h
  · rw [← pi_num_not hX]
    exact Zone.sub_mem _ hp hr


open Classical in
def pi [s.q.Small I] (x : ∀ i, (X i).El s) : (Πₕ i, X i).El s :=
  if h : ∃ y : (Πₕ i, X i).El s, ∀ i, y.eval i = x i then h.choose else 0

variable [s.q.Small I]
theorem pi_eq {x : ∀ i, (X i).El s} {y : (Πₕ i, X i).El s}
    (h : ∀ i, y.eval i = x i) : pi x = y := by
  have e : ∃ y : (Πₕ i, X i).El s, ∀ i, y.eval i = x i := ⟨y,h⟩
  rw [pi, dif_pos e]
  exact pi_ext fun i => (e.choose_spec i).trans (h i).symm

@[simp] theorem pi_eta (x : (Πₕ i, X i).El s) : pi (fun i => x.eval i) = x :=
  pi_eq fun _ => rfl

@[simp] theorem pi_zero : pi (fun i => (0 : (X i).El s)) = 0 := pi_eq fun i => eval_zero i


theorem pi_mem_num {p : ∀ i, C.Pin s (X i).wire}
    (k : ∀ i, p i ∈ₕ (X i).num)
    (hX : Legal X) (hp : Legal p) :
    Pin.pi p ∈ₕ (Πₕ i, X i).num := by
  rw [pi_num (hX := by exact fun I => hX I), Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hX J) a)) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_num J) (Plot.app
    (hX J) a))]
  exact Eq.mpr
          (id
            (forall_congr fun i =>
              congrArg (Zone.contains (X i).num)
                (Pin.eval_pi i
                  (id fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hX J) a))
                  (id fun I => hp I))))
          k

theorem pi_view (p : ∀ i, C.Pin s (X i).wire) (k : ∀ i, p i ∈ₕ (X i).num)
    (hX : Legal X) (hp : Legal p) :
    pi (fun i => (X i).view (p i) (k i)) = (Πₕ i, X i).view (Pin.pi p) (pi_mem_num k hX hp) := by
  apply pi_eq
  exact of_eq_true
          (Eq.trans
            (forall_congr fun i =>
              Eq.trans
                (congrFun'
                  (congrArg Eq
                    (Eq.trans (eval_view i (Pin.pi p) (pi_mem_num k hX hp))
                      (view.congr_simp (X i) (Pin.eval (Pin.pi p) i) (p i)
                        (Pin.eval_pi i
                          (id fun I_1 =>
                            plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hX J) a))
                          (id fun I => hp I))
                        (Descends.num (Descends.eval X i) (pi_mem_num k hX hp)))))
                  (view (X i) (p i) (k i)))
                (eq_self
                  (view (X i) (p i)
                    (Pin.eval_pi i
                        (id fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hX J) a))
                        (id fun I => hp I) ▸
                      Descends.num (Descends.eval X i) (pi_mem_num k hX hp)))))
            (implies_true (NSA.Obj.El I)))

@[simp] theorem eval_pi {x : ∀ i, (X i).El s} {i : I}
    (hX : Legal X) (hx : Legal x) :
    (pi x).eval i = x i := by
  obtain ⟨p,hp,k,rfl⟩ := lift_view hx
  rw [pi_view (hX := by exact fun I => hX I) (hp := by exact fun I => hp I) p k]
  exact of_eq_true
          (Eq.trans
            (congrFun'
              (congrArg Eq
                (Eq.trans (eval_view i (Pin.pi p) (pi_mem_num k (fun I => hX I) fun I => hp I))
                  (view.congr_simp (X i) (Pin.eval (Pin.pi p) i) (p i)
                    (Pin.eval_pi i
                      (id fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hX J) a))
                      (id fun I => hp I))
                    (Descends.num (Descends.eval X i) (pi_mem_num k (fun I => hX I) fun I => hp I)))))
              (view (X i) (p i) (k i)))
            (eq_self
              (view (X i) (p i)
                (Pin.eval_pi i
                    (id fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hX J) a))
                    (id fun I => hp I) ▸
                  Descends.num (Descends.eval X i) (pi_mem_num k (fun I => hX I) fun I => hp I)))))


end Obj.El

namespace Obj

theorem lift_view₂ {T : Probe} {J : T → NSA.Obj.{0}} {Y : ∀ t, J t → C.Obj}
    [∀ i, Testable (J i)] {x : ∀ t i, (Y t i).El s}
    (hx : Legal x) (hJ : Legal J) :
    ∃ p : ∀ t i, C.Pin s (Y t i).wire, Legal p ∧
    ∃ k : ∀ t i, p t i ∈ₕ (Y t i).num,
      x = fun t i => (Y t i).view (p t i) (k t i) := by
  have sel : ∃ p : ∀ t i, C.Pin s (Y t i).wire, Legal p ∧
      ∀ t i, ∃ k, x t i = (Y t i).view (p t i) k := by
    apply select2 hJ (fun t i p => ∃ k, x t i = (Y t i).view p k)
    intro K _ t ht i hi
    obtain ⟨p,hp,k,H⟩ := lift_view (x := fun j => x (t j) (i j)) (by exact fun I => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (hx J_1) (Plot.app (ht J_1) a)) (Plot.app (hi J_1) a))
    exact ⟨p,hp,fun j => ⟨k j,congrFun H j⟩⟩
  obtain ⟨p,hp,k⟩ := sel
  exact ⟨p,hp,fun t i => (k t i).choose,funext fun t => funext fun i => (k t i).choose_spec⟩

theorem El.legal_pi : Legal (@El.pi G kx C s) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small G (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → NSA.Obj.El
    (x i) → HX.Obj C), Plot x_2 → ∀ (x_3 : ∀ (i : NSA.Obj.El ↑I), Scale.Small s.q (x i)), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → (i_1 : NSA.Obj.El (x i)) → El (x_2 i i_1) s), Plot x_4 → Plot fun i => pi (x_4 i) from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex
    (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex
    (Plot.reindex a_2 r_2) r_3) (fun j => x_3 (ieval r_3 j)) (Plot.reindex a_3 r_3) x_4 a_4
  refine fun T J hJ m hm Y hY n hn x hx => (?_ : Plot fun i => pi (x i))
  obtain ⟨p,hp,k,rfl⟩ := lift_view₂ hx.asLegal hJ.asLegal
  have hpp := plot_iff_legal.mpr hp
  simp only [El.pi_view (hX := hY.legal _) (hp := hpp.legal _)]
  exact Plot.app
          (Plot.app
            (Plot.app (legal_view T)
              (Plot.app (Plot.app (Plot.app (Obj.legal_pi T) hJ) (plot_proof fun i => m i))
                (plot_fun fun J_1 r x a =>
                  Plot.app
                    (Plot.app (Plot.asLegal hY J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))) a)))
            (Plot.app
              (Plot.app
                (Plot.app (Plot.app (Pin.legal_pi T) hJ)
                  (plot_fun fun J_1 r x a =>
                    Plot.app (legal_wire J_1)
                      (Plot.app
                        (Plot.app (Plot.asLegal hY J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))
                        a)))
                (plot_proof fun i => n i))
              (Plot.app (Plot.asLegal hpp T) (plot_id T))))
          (plot_proof fun i => pi_mem_num (k i) (Plot.legal hY i) (Plot.legal hpp i))


namespace El
variable [s.q.Small I]

theorem exists_pi {p : (Πₕ i, X i).El s → Prop} (hX : Legal X) :
    (∃ x, p x) ↔ ∃ a, Legal a ∧ p (pi a) :=
  ⟨fun ⟨x,h⟩ => ⟨x.eval, by exact fun I_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_eval I_1) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (hX I_1)) (legal_auto x I_1), by simpa⟩,
    fun ⟨_,_,h⟩ => ⟨_,h⟩⟩

theorem forall_pi {p : (Πₕ i, X i).El s → Prop} (hX : Legal X) :
    (∀ x, p x) ↔ ∀ a, Legal a → p (pi a) :=
  ⟨fun h _ _ => h _, fun h x => by simpa using h x.eval (by exact fun I_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_eval I_1) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (hX I_1)) (legal_auto x I_1))⟩

end El
end Obj

end OAI.NumberTheory.RankCircuits.HX
