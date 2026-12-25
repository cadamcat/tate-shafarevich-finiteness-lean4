-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Matrix
public import OAI.NumberTheory.RankCircuits.HX.Iso

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC}
set_option synthInstance.maxSize 4096

structure Board (S : Obj.{0}) (X : C.Obj) where
  seat : zMat S → X.End
  mount : zMat S → zMat S → X.Aut
  seat_legal : Legal seat
  mount_legal : Legal mount

structure Dial (S : Obj.{0}) (X : C.Obj) where
  fire : (S ⟶ᵢ fixed ℤ) → X.Aut
  fire_legal : Legal fire

variable {S : Obj.{0}} {X : C.Obj}

instance : Law (Board S X) (((internalSpace Dyn.{0}).hom C.zoneSpace).prod
    ((internalSpace Dyn.{0}).hom ((internalSpace Dyn.{0}).hom C.zoneSpace))) :=
  Law.pull (fun b => (b.seat,b.mount))

instance : Law (Dial S X) ((internalSpace Dyn.{0}).hom C.zoneSpace) :=
  Law.pull Dial.fire

instance : AllLegal (Board S X) :=
  ⟨fun b I => ⟨b.seat_legal I,b.mount_legal I⟩⟩

instance : AllLegal (Dial S X) :=
  ⟨fun d => d.fire_legal⟩

instance : CoeFun (Dial S X) (fun _ => (S ⟶ᵢ fixed ℤ) → X.Aut) :=
  ⟨Dial.fire⟩

theorem Dial.legal_fire : Legal (@Dial.fire G _ C) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj), Plot x → ∀ (x_1 : Obj.El ↑I → HX.Obj C), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Dial (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).fire from fun I => plot_fun fun J r x a => plot_fun
    fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun I S hS X hX d hd => (?_ : Plot fun i => (d i).fire)
  exact hd

theorem Dial.legal_mk : Legal (@Dial.mk G _ C) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj.{0}), Plot (α := fun i => Obj) (S := internalSpace Dyn) x → ∀ (x_1 : Obj.El ↑I → HX.Obj C), Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn)
    (Space.prod C.zoneSpace C.zoneSpace)) x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Obj.El (Arr (x i) (fixed ℤ)) → HX.Obj.Aut (x_1 i)), Plot (α := fun i => Obj.El (Arr (x i) (fixed ℤ)) → HX.Obj.Aut (x_1 i)) (S := Space.hom
    (internalSpace Dyn) C.zoneSpace) x_2 → ∀ (x_3 : ∀ (i : Obj.El ↑I), Legal (x_2 i)), Plot (α := fun i => Legal (x_2 i)) (S := trivialSpace Unit) x_3 → Plot (α := fun i => Dial (x i) (x_1 i)) (S := Space.hom
    (internalSpace Dyn) C.zoneSpace) fun i => { fire := x_2 i, fire_legal := x_3 i } from fun I => plot_fun (α := fun i => Obj) (β := fun i x => {X : HX.Obj C} → (fire : Obj.El (Arr x (fixed ℤ)) → HX.Obj.Aut X) → Legal fire → Dial x X)
    fun J r x a => plot_fun (α := fun i => HX.Obj C) (β := fun i x_1 => (fire : Obj.El (Arr (x i) (fixed ℤ)) → HX.Obj.Aut x_1) → Legal fire → Dial (x i) x_1) fun J_1 r x_1 a_1 => plot_fun (α := fun i => Obj.El (Arr (x (ieval r i))
    (fixed ℤ)) → HX.Obj.Aut (x_1 i)) (β := fun i x_2 => Legal x_2 → Dial (x (ieval r i)) (x_1 i)) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => Legal (x_2 i)) (β := fun i x_3 => Dial (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)))
    fun J_3 r_2 x_3 a_3 => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (α := fun j => Obj) (Plot.reindex (α := fun j => Obj) (Plot.reindex (α := fun i => Obj) a r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j)))
    (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun i => HX.Obj C) a_1 r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex (α := fun i => Obj.El (Arr (x (ieval r (ieval r_1 i))) (fixed ℤ)) → HX.Obj.Aut (x_1
    (ieval r_1 i))) a_2 r_2) x_3 a_3
  refine fun I S hS X hX d hd a ha => (?_ : Plot (α := fun i => Dial (S i) (X i)) (S := Space.hom (internalSpace Dyn) C.zoneSpace) fun i => { fire := d i, fire_legal := a i })
  exact hd

namespace Board

theorem legal_seat : Legal (@seat G _ C) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj), Plot x → ∀ (x_1 : Obj.El ↑I → HX.Obj C), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Board (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).seat from fun I => plot_fun fun J r x a => plot_fun
    fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun I S hS X hX b hb => (?_ : Plot fun i => (b i).seat)
  exact hb.1

theorem legal_mount : Legal (@mount G _ C) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj), Plot x → ∀ (x_1 : Obj.El ↑I → HX.Obj C), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Board (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).mount from fun I => plot_fun fun J r x a => plot_fun
    fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun I S hS X hX b hb => (?_ : Plot fun i => (b i).mount)
  exact hb.2

theorem legal_mk : Legal (@mk G _ C) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj.{0}), Plot (α := fun i => Obj) (S := internalSpace Dyn) x → ∀ (x_1 : Obj.El ↑I → HX.Obj C), Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn)
    (Space.prod C.zoneSpace C.zoneSpace)) x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Obj.El (zMat (x i)) → HX.Obj.End (x_1 i)), Plot (α := fun i => Obj.El (zMat (x i)) → HX.Obj.End (x_1 i)) (S := Space.hom
    (internalSpace Dyn) C.zoneSpace) x_2 → ∀ (x_3 : (i : Obj.El ↑I) → Obj.El (zMat (x i)) → Obj.El (zMat (x i)) → HX.Obj.Aut (x_1 i)), Plot (α := fun i => Obj.El (zMat (x i)) → Obj.El (zMat (x i)) → HX.Obj.Aut (x_1 i)) (S := Space.hom
    (internalSpace Dyn) (Space.hom (internalSpace Dyn) C.zoneSpace)) x_3 → ∀ (x_4 : ∀ (i : Obj.El ↑I), Legal (x_2 i)), Plot (α := fun i => Legal (x_2 i)) (S := trivialSpace Unit) x_4 → ∀ (x_5 : ∀ (i : Obj.El ↑I), Legal (x_3 i)), Plot
    (α := fun i => Legal (x_3 i)) (S := trivialSpace Unit) x_5 → Plot (α := fun i => Board (x i) (x_1 i)) (S := Space.prod (Space.hom (internalSpace Dyn) C.zoneSpace) (Space.hom (internalSpace Dyn) (Space.hom
    (internalSpace Dyn) C.zoneSpace))) fun i => { seat := x_2 i, mount := x_3 i, seat_legal := x_4 i, mount_legal := x_5 i } from fun I => plot_fun (α := fun i => Obj) (β := fun i x => {X : HX.Obj C} → (seat : Obj.El
    (zMat x) → HX.Obj.End X) → (mount : Obj.El (zMat x) → Obj.El (zMat x) → HX.Obj.Aut X) → Legal seat → Legal mount → Board x X) fun J r x a => plot_fun (α := fun i => HX.Obj C) (β := fun i x_1 => (seat : Obj.El (zMat
    (x i)) → HX.Obj.End x_1) → (mount : Obj.El (zMat (x i)) → Obj.El (zMat (x i)) → HX.Obj.Aut x_1) → Legal seat → Legal mount → Board (x i) x_1) fun J_1 r x_1 a_1 => plot_fun (α := fun i => Obj.El (zMat (x (ieval r i))) → HX.Obj.End
    (x_1 i)) (β := fun i x_2 => (mount : Obj.El (zMat (x (ieval r i))) → Obj.El (zMat (x (ieval r i))) → HX.Obj.Aut (x_1 i)) → Legal x_2 → Legal mount → Board (x (ieval r i)) (x_1 i)) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => Obj.El
    (zMat (x (ieval r (ieval r_1 i)))) → Obj.El (zMat (x (ieval r (ieval r_1 i)))) → HX.Obj.Aut (x_1 (ieval r_1 i))) (β := fun i x_3 => Legal (x_2 i) → Legal x_3 → Board (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)))
    fun J_3 r_2 x_3 a_3 => plot_fun (α := fun i => Legal (α := Obj.El (zMat (x (ieval r (ieval r_1 (ieval r_2 i))))) → HX.Obj.End (x_1 (ieval r_1 (ieval r_2 i)))) (x_2 (ieval r_2 i))) (β := fun i x_4 => Legal (x_3 i) → Board (x (ieval r
    (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i)))) fun J_4 r_3 x_4 a_4 => plot_fun (α := fun i => Legal (α := Obj.El (zMat (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) → Obj.El (zMat (x (ieval r (ieval r_1 (ieval r_2
    (ieval r_3 i)))))) → HX.Obj.Aut (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_3 (ieval r_3 i))) (β := fun i x_5 => Board (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))
    fun J_5 r_4 x_5 a_5 => h J_5 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) (Plot.reindex (α := fun j => Obj) (Plot.reindex (α := fun j => Obj) (Plot.reindex (α := fun j => Obj) (Plot.reindex (α := fun j =>
    Obj) (Plot.reindex (α := fun i => Obj) a r) r_1) r_2) r_3) r_4) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j =>
    HX.Obj C) (Plot.reindex (α := fun i => HX.Obj C) a_1 r_1) r_2) r_3) r_4) (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (α := fun j => Obj.El (zMat (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j)))))) → HX.Obj.End
    (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (α := fun j => Obj.El (zMat (x (ieval r (ieval r_1 (ieval r_2 j))))) → HX.Obj.End (x_1 (ieval r_1 (ieval r_2 j)))) (Plot.reindex (α := fun i => Obj.El (zMat (x (ieval r
    (ieval r_1 i)))) → HX.Obj.End (x_1 (ieval r_1 i))) a_2 r_2) r_3) r_4) (fun j => x_3 (ieval r_3 (ieval r_4 j))) (Plot.reindex (α := fun j => Obj.El (zMat (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j)))))) → Obj.El (zMat (x (ieval r
    (ieval r_1 (ieval r_2 (ieval r_3 j)))))) → HX.Obj.Aut (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (α := fun i => Obj.El (zMat (x (ieval r (ieval r_1 (ieval r_2 i))))) → Obj.El (zMat (x (ieval r (ieval r_1
    (ieval r_2 i))))) → HX.Obj.Aut (x_1 (ieval r_1 (ieval r_2 i)))) a_3 r_3) r_4) (fun j => x_4 (ieval r_4 j)) (Plot.reindex (α := fun i => Legal (α := Obj.El (zMat (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) → HX.Obj.End (x_1
    (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_2 (ieval r_2 (ieval r_3 i)))) a_4 r_4) x_5 a_5
  refine fun I S hS X hX a ha b hb c hc d hd => (?_ : Plot (α := fun i => Board (S i) (X i)) (S := Space.prod (Space.hom (internalSpace Dyn) C.zoneSpace) (Space.hom (internalSpace Dyn) (Space.hom (internalSpace Dyn) C.zoneSpace))) fun i =>
                                                   { seat := a i, mount := b i, seat_legal := c i, mount_legal := d i })
  exact ⟨ha,hb⟩

variable (b : Board S X) (d : Dial S X) (a : ℤˢ)
  {m : ℕˢ} (x : HP S (HFin m)) (z : S ⟶ᵢ fixed ℤ)

def shift : X.Aut :=
  b.mount (hpShift x z) (hpShift x (-z))

/-- Polynomial part of synthesis. -/
def turn : X.Aut :=
  (d (a • hpNode x))⁻¹ * b.shift x (-z) * d (a • hpNode x)

/-- Synthetic motion by `a*z` using a chunk of stride `a` on port `x`. -/
def synth : X.Aut :=
  d (a • z) * b.turn d a x z

theorem legal_shift : Legal (@shift G _ C) := by unfold shift; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                   fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_mount J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app
                                                   (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app
                                                   (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                   (plot_id J_5))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))
                                                   (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) × (ρ.1.1.2 → ℤ)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ => Port.vary ρ.1.2 fun s =>
                                                   shiftM ρ.1.1.2 (ρ.2 s)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) (Transfer.Prog.plot_push
                                                   ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type)
                                                   (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                   (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                   (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a_5))) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) × (ρ.1.1.2 → ℤ)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ => Port.vary ρ.1.2 fun s => shiftM ρ.1.1.2 (ρ.2 s)) (Transfer.Prog.plot_push
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ =>
  ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5)
  (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app
  (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℤ)) (fun ρ => ρ.1.2 → ℤ) (fun ρ => -ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type)
  (fun ρ => ρ.2 → ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
  (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) a_5))))
theorem legal_turn : Legal (@turn G _ C) := by unfold turn; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                 fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 => plot_fun fun J_7 r_6 x_7 a_7 =>
                                                 (Plot.app (Plot.app (Plot.app (HX.Obj.Iso.legal_mul J_7) (Plot.app (Plot.asLegal a_1 J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app
                                                    (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) :) :)
                                                    (Plot.app (Plot.app (Plot.app (HX.Obj.Iso.legal_mul J_7) (Plot.app (Plot.asLegal a_1 J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app
                                                    (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) :) :)
                                                    (Plot.app (Plot.app (HX.Obj.Iso.legal_inv J_7) (Plot.app (Plot.asLegal a_1 J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app
                                                    (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) :) :)
                                                    (Plot.app (Plot.app (Plot.app (Plot.app (Dial.legal_fire J_7) (Plot.app (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app
                                                    (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
                                                    (plot_id J_7) :) :) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7)
                                                    (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_3 J_7)
                                                    (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :)
                                                    (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℤ) × (ρ.1.2 → ℤ)) (fun ρ => ρ.1.1.2 → ℤ) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℤ)
                                                    (fun ρ => ρ.1.2 → ℤ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_7) (Plot.app
                                                    (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
                                                    (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) :) :)) (Plot.app (Plot.asLegal a_4 J_7) (Plot.app
                                                    (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :)) (Transfer.Prog.plot_read
                                                    ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) (fun ρ s => ↑↑(ρ.2.get s)) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ =>
                                                    Port ρ.1.2 (Fin ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_7) (Plot.app
                                                    (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
                                                    (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) :) :)) (Plot.app (Plot.asLegal a_5 J_7) (Plot.app
                                                    (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :)) (Plot.app (Plot.asLegal a_6 J_7) (Plot.app (legal_ieval_const r_6 J_7)
                                                    (plot_id J_7) :) :))))) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_shift J_7) (Plot.app (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app
                                                    (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7)
                                                    (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7)
                                                    (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
                                                    (plot_id J_7) :) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7)
                                                    (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_5 J_7) (Plot.app (legal_ieval_const r_5 J_7)
                                                    (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) (Plot.app (Plot.asLegal a_6 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) (Transfer.Prog.plot_read
                                                    ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℤ)) (fun ρ => ρ.1.2 → ℤ) (fun ρ => -ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℤ)
                                                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_7) (Plot.app (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app
                                                    (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7)
                                                    (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) :) :)) a_7)) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Dial.legal_fire J_7) (Plot.app (Plot.asLegal a J_7)
  (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
  (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
  (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_3 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
  (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℤ) × (ρ.1.2 → ℤ)) (fun ρ => ρ.1.1.2 → ℤ)
  (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℤ) (fun ρ => ρ.1.2 → ℤ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type)
  (legal_auto Transfer.Prog.empty J_7) (Plot.app (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
  (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) :) :)) (Plot.app (Plot.asLegal a_4 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app
  (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) (fun ρ s => ↑↑(ρ.2.get s))
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type)
  (legal_auto Transfer.Prog.empty J_7) (Plot.app (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
  (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :) :) :) :) :) :)) (Plot.app (Plot.asLegal a_5 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
  (legal_ieval_const r_6 J_7) (plot_id J_7) :) :) :)) (Plot.app (Plot.asLegal a_6 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7) :) :))))) :) :)
theorem legal_synth : Legal (@synth G _ C) := by unfold synth; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                   fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 => plot_fun fun J_7 r_6 x_7 a_7 => Plot.app (Plot.app (Plot.app (HX.Obj.Iso.legal_mul J_7) (Plot.app (Plot.asLegal a_1 J_7) (Plot.app
                                                   (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
                                                   (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Dial.legal_fire J_7) (Plot.app (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app
                                                   (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
                                                   (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal a_1 J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app
                                                   (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app
                                                   (Plot.asLegal a_3 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
                                                   (plot_id J_7))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℤ) × (ρ.1.2 → ℤ)) (fun ρ => ρ.1.1.2 → ℤ) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push
                                                   ((_ : (_ : PUnit.{1}) × Type) × ℤ) (fun ρ => ρ.1.2 → ℤ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type)
                                                   (legal_auto Transfer.Prog.empty J_7) (Plot.app (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app
                                                   (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app
                                                   (Plot.asLegal a_4 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) a_7)))) (Plot.app (Plot.app
  (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_turn J_7) (Plot.app (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app
  (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal a_1 J_7) (Plot.app (legal_ieval_const r_1 J_7)
  (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app
  (Plot.asLegal a_2 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))
  (Plot.app (Plot.asLegal a_3 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal a_4 J_7)
  (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.asLegal a_5 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
  (legal_ieval_const r_6 J_7) (plot_id J_7))))) (Plot.app (Plot.asLegal a_6 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))) a_7)

/-- Interface for a working range of spectator matrices. -/
structure Covers [HIdx S] (ok : zMat S → Prop) : Prop where
  cheap {P} : zHt P ≼ 1 → ok P
  add {P Q} : ok P → ok Q → b.seat (P+Q) = b.seat P + b.seat Q
  mul {P Q} : ok P → ok Q → b.seat (P*Q) = b.seat P * b.seat Q
  one : b.seat 1 = 1
  mount {P Q} : ok P → ok Q → P*Q=1 → Q*P=1 → (b.mount P Q).hom = b.seat P

namespace Covers

variable [HIdx S] {b} {ok : zMat S → Prop} (h : b.Covers ok)
include h

lemma weaken {ok' : zMat S → Prop} (hc : ∀ {P}, zHt P ≼ 1 → ok' P)
    (hw : ∀ {P}, ok' P → ok P) : b.Covers ok' :=
  ⟨hc, fun hp hq => h.add (hw hp) (hw hq),
    fun hp hq => h.mul (hw hp) (hw hq), h.one, fun hp hq => h.mount (hw hp) (hw hq)⟩

lemma slim : b.Covers (fun P => zHt P ≼ 1) := h.weaken id h.cheap

lemma ok_zero : ok 0 := h.cheap (by rw [zHt_zero]; (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                    have q6 := fun (q1 : @Not (@Grow (Obj.El (fixed ℝ)) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 rfl
                                                    exact Classical.byContradiction q6))
lemma ok_one : ok 1 := h.cheap (by rw [zHt_one]; (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                  have q6 := fun (q1 : @Not (@Grow (Obj.El (fixed ℝ)) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 rfl
                                                  exact Classical.byContradiction q6))

lemma zero : b.seat 0 = 0 := by simpa using (h.add h.ok_zero h.ok_zero).symm

lemma shift {x : HP S (HFin m)} {z : S ⟶ᵢ fixed ℤ}
    (hP : ok (hpShift x z)) (hQ : ok (hpShift x (-z))) (hz : hpFree x z) :
    (b.shift x z).hom = b.seat (hpShift x z) := by
  have hz' : hpFree x (-z) := by
    (suffices q0 : ∀ {S : Type} {m : ℕ} {x : Port S (Fin m)} {z : S → ℤ}, Port.Free x z → Port.Free x (-z) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q45 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 m q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q5 i)) q7 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q10 :); have q43 := (fun
          (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Port (q2 (q12.run i)) (Fin (q5 (q12.run i)))) (q14 : Rep q12.stage x q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run i))
          (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q15 (@Transfer.tr_std q12.stage Type ℤ) :);
          have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q41 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → q2 (q12.run (q18.run i)) → ℤ) (q20 : Rep q18.stage z q19) =>
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q12) q18) :); have q22 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q5 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q6 q12) q18) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q5 (q12.run (q18.run i)))) q21 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q24
          (@Transfer.tr_std q18.stage Type ℤ) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S (HFin m)) _ x _ (fun i => q13 (q18.run i)) q25 (@Rep.reidx _ _ _ x q13 q14 q18) :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S (fixed ℤ)) _ z _ q19 q26 q20 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q27 :); have q40 := (fun
          (q29 : Reidx q18.stage) (q30 : ∀ (i : ShelfModel.Sample), Port.Free (q13 (q18.run (q29.run i))) (q19 (q29.run i))) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run (q29.run i))))
          (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q29) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q5 (q12.run (q18.run (q29.run i))))) q31
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ m _ (Rep.reidx (Rep.reidx q6 q12) q18) q29))) :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q32 (@Transfer.tr_std q29.stage Type ℤ) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S (HFin m)) _ x _
          (fun i => q13 (q18.run (q29.run i))) q33 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q13 q14 q18) q29) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegElArrFixed._proof_1 S ℤ Int.instNegInt z) _
          (@Transfer.Prog.models_push _ _ _ _ _ z _ _ q31 (@Rep.reidx _ _ _ z q19 q20 q29)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr S (fixed ℤ)) _ (-z) _ (fun i => -q19 (q29.run i)) q34 q35 :);
          have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q36 :); have q39 := (Transfer.finish (hpFree x (-z)) _ q37 (fun (q38 : ShelfModel.Sample) => q0 (q30 q38)) :); (Transfer.doneBase q29.stage _ q39 :) :);
          (Transfer.dischargeProof _ _ _ hz _ q28 q40 :) :); (Transfer.discharge _ _ (Arr S (fixed ℤ)) _ _ q17 q41 :) :); (Transfer.discharge _ _ (HP S (HFin m)) _ _ q11 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :)
        exact Transfer.doneClose _ _ q49); rename_i qc0; clear S b m qc0 ok h shift x z hP hQ hz; intro S m x z hz)
    exact hz.map (-·)
  exact h.mount hP hQ (by rw [← hpShift_add _ _ _ hz',add_neg_cancel,hpShift_zero])
    (by rw [← hpShift_add _ _ _ hz,neg_add_cancel,hpShift_zero])

end Covers
end Board
end OAI.NumberTheory.RankCircuits.Pas
