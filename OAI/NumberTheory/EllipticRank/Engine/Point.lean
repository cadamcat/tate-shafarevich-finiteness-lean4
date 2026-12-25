-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Signals
public import OAI.NumberTheory.RankCircuits.NSA.Present
public import Mathlib.GroupTheory.QuotientGroup.Defs

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

variable {x x' : H.Signal A}

namespace Motor

def signals (H : Motor b K) (o : Obs G) (A : K.Wire) : AddSubgroup (H.Signal A) where
  carrier := {x | H.Live o x}
  zero_mem' := Live.zero
  add_mem' := Live.add
  neg_mem' := Live.neg

def subgroup {P : Type 1} [AddCommGroup P] (p : P → Prop) (z : p 0)
    (sub : ∀ x y, p x → p y → p (x-y)) : AddSubgroup P :=
  AddSubgroup.ofSub {x | p x} ⟨0,z⟩ (fun x hx y hy => by
    rw [← sub_eq_add_neg]; exact sub x y hx hy)

def unseen (H : Motor b K) (o : Obs G) (A : K.Wire) : AddSubgroup (H.signals o A) :=
  subgroup (fun x => H.Silent o {see (H.eye A) 0 x.1}) (.null (H.sense_eye _) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                   have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                                                   have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                                                   exact Classical.byContradiction q6)))
    (fun _ _ => Silent.sub)

/-- Live wire expressions modulo silence as tested by eye. -/
def Point (H : Motor b K) (o : Obs G) (A : K.Wire) : Type 1 :=
  H.signals o A ⧸ H.unseen o A

instance : AddCommGroup (H.Point o A) := by unfold Point; infer_instance

open Classical in
/-- Live representative to point (zero on other expressions). -/
def snap (H : Motor b K) (o : Obs G) {A} (x : H.Signal A) : H.Point o A :=
  if h : H.Live o x then QuotientAddGroup.mk (⟨x,h⟩ : H.signals o A) else 0

end Motor
namespace Market.Live

theorem snap_eq (hx : H.Live o x) (hx' : H.Live o x') :
    H.snap o x = H.snap o x' ↔ H.Silent o {see (H.eye A) 0 (x-x')} := by
  rw [snap,snap,dif_pos hx,dif_pos hx']
  exact QuotientAddGroup.eq_iff_sub_mem (N := H.unseen o A) (x := ⟨_,hx⟩) (y := ⟨_,hx'⟩)

theorem snap_add (hx : H.Live o x) (hx' : H.Live o x') :
    H.snap o (x+x') = H.snap o x + H.snap o x' := by
  simp only [snap,dif_pos (hx.add hx'),dif_pos hx,dif_pos hx']; rfl

theorem snap_sub (hx : H.Live o x) (hx' : H.Live o x') :
    H.snap o (x-x') = H.snap o x - H.snap o x' := by
  simp only [snap,dif_pos (hx.sub hx'),dif_pos hx,dif_pos hx']; rfl

end Market.Live
namespace Motor

@[simp] theorem snap_zero (H : Motor b K) (o) : H.snap o (0 : H.Signal A) = 0 := by
  rw [snap,dif_pos (Live.zero)]; rfl

end Motor

theorem Market.Live.snap_eq_zero (hx : H.Live o x) :
    H.snap o x = 0 ↔ H.Silent o {see (H.eye A) 0 x} := by
  rw [← H.snap_zero, hx.snap_eq (Live.zero), sub_zero]

namespace Motor

theorem Point.rep (a : H.Point o A) : ∃ x, H.Live o x ∧ H.snap o x = a :=
  QuotientAddGroup.induction_on a
    (fun x => ⟨x.1,x.2, by rw [snap,dif_pos (show H.Live o x.1 from x.2)]⟩)

def act (H : Motor b K) {o : Obs G} {A B} (f : K.Arr A B) (a : H.Point o A) : H.Point o B :=
  H.snap o (H.send f a.rep.choose)

end Motor

theorem Market.Live.act (hx : H.Live o x) (f : K.Arr A B) :
    H.act f (H.snap o x) = H.snap o (H.send f x) := by
  obtain ⟨hy,e⟩ := (H.snap o x).rep.choose_spec
  rw [Motor.act,(hy.send f).snap_eq (hx.send f),← send_sub]
  exact ((hy.snap_eq hx).mp e).send f

namespace Motor

theorem act_add (f : K.Arr A B) (a a' : H.Point o A) :
    H.act f (a+a') = H.act f a + H.act f a' := by
  obtain ⟨x,hx,rfl⟩ := a.rep; obtain ⟨y,hy,rfl⟩ := a'.rep
  rw [← hx.snap_add hy,(hx.add hy).act,hx.act,hy.act,send_add,
    (hx.send f).snap_add (hy.send f)]

@[simp] theorem act_id (a : H.Point o A) : H.act (Knobs.id _) a = a := by
  obtain ⟨x,h,rfl⟩ := a.rep; rw [h.act,send_id]

theorem act_add_map (f k : K.Arr A B) (a : H.Point o A) :
    H.act (f+k) a = H.act f a + H.act k a := by
  obtain ⟨x,h,rfl⟩ := a.rep
  rw [h.act,h.act,h.act,send_plus,(h.send f).snap_add (h.send k)]

theorem act_comp (k : K.Arr B C) (f : K.Arr A B) (a : H.Point o A) :
    H.act (k.comp f) a = H.act k (H.act f a) := by
  obtain ⟨x,h,rfl⟩ := a.rep; rw [h.act,h.act,(h.send f).act,send_comp]

abbrev pointSpace :=
  (internalSpace Dyn.{1}).witness

def Depicts (z : H.Signal A) (a : H.Point o A) : Prop :=
  H.Live o z ∧ H.snap o z = a

instance : Law (H.Point o A) pointSpace := Law.present Depicts

instance : AllLegal (H.Point o A) where
  legal_all a I := by
    obtain ⟨x,h,rfl⟩ := a.rep
    exact (plot_present (fun _ => Depicts) _).mpr
      ⟨fun _ => x,by exact legal_auto x I,fun _ => ⟨h,rfl⟩⟩

section
variable {I : NSA.Obj} {W : I → K.Wire}

theorem rep_point [Testable I] {a : ∀ i, H.Point o (W i)} (h : Legal a) :
    ∃ (x : ∀ i, H.Signal (W i)),
      Legal x ∧ (∀ i, H.Live o (x i)) ∧ a = fun i => H.snap o (x i) := by
  obtain ⟨z,hz,k⟩ := (legal_family_present_iff (fun _ => Depicts) _).mp h
  exact ⟨z,hz,fun i => (k i).1,funext fun i => (k i).2.symm⟩

theorem legal_snap {x : ∀ i, H.Signal (W i)}
    (h : ∀ i, H.Live o (x i))
    (lx : Legal x) :
    Legal (fun i => H.snap o (x i)) :=
  legal_family_present (fun _ => Depicts) _ x lx
    (fun i => ⟨h i,rfl⟩)

end

theorem Point.legal_zero : Legal (fun A => (0 : H.Point o A)) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → K.Wire), Plot (α := fun i => K.Wire) (S := internalSpace Dyn) x → Plot (α := fun i => Point H o (x i)) (S := pointSpace) fun i => 0 from fun I => plot_fun (α := fun i => K.Wire) (β := fun i =>
    Point H o) fun J r x a => h J x a
  refine fun I W hW => (?_ : Plot (α := fun i => Point H o (W i)) (S := pointSpace) fun i => 0)
  simp only [plot_iff_legal,← H.snap_zero]
  exact legal_snap (lx := by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => 0) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) (Plot.app (H.legal_port J) (Plot.app (Plot.asLegal hW J) a)))) (x := fun i =>
    (0 : H.Signal (W i))) (fun _ => Live.zero)

theorem Point.legal_add :
    Legal (fun A (a b : H.Point o A) => a+b) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → K.Wire), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → Point H o (x i)), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Point H o (x i)), Plot x_2 → Plot fun i => x_1 i + x_2 i from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun I A hA a ha b hb => (?_ : Plot fun i => a i + b i)
  rw [plot_iff_legal] at *
  obtain ⟨x,_,hx,rfl⟩ := rep_point ha
  obtain ⟨y,_,hy,rfl⟩ := rep_point hb
  simp only [← fun i => (hx i).snap_add (hy i)]
  exact legal_snap (lx := by exact fun I_1 => plot_fun fun J r x_1 a => Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) × Alphabet.Expr ρ.1.1.2 ρ.1.2) (fun ρ =>
                               Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2)
    (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) (Plot.app (H.legal_port J) (Plot.app (hA J) a))) (Plot.app (‹Legal x› J) a)) (Plot.app (‹Legal y› J) a))) (fun i => (hx i).add (hy i))

theorem legal_act : Legal (@act _ _ _ _ H o) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → K.Wire), Plot x → ∀ (x_1 : Obj.El ↑I → K.Wire), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → K.Arr (x i) (x_1 i)), Plot x_2 → ∀ (x_3 : (i : Obj.El ↑I) → Point H o (x i)), Plot x_3 → Plot fun i => act H
    (x_2 i) (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (Plot.reindex
    (Plot.reindex a r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex a_1 r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex a_2 r_2) x_3 a_3
  refine fun I A hA B hB f hf a ha => (?_ : Plot fun i => act H (f i) (a i))
  rw [plot_iff_legal] at *
  obtain ⟨x,_,hx,rfl⟩ := rep_point ha
  simp only [fun i => (hx i).act (f i)]
  exact legal_snap (lx := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_send H J) (Plot.app (hA J) a)) (Plot.app (hB J) a)) (Plot.app (hf J) a)) (Plot.app (‹Legal x› J) a)) (fun i => (hx i).send
    (f i))
