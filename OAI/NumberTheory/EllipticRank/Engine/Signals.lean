-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Live

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

/-- A wire expression. -/
abbrev Motor.Signal (H : Motor b K) (A : K.Wire) := Expr (H.port A)

variable {x : H.Signal A}

namespace Motor
variable (H)

/-- Postcompose with wire map. -/
def send (f : K.Arr A B) (x : H.Signal A) : H.Signal B := (H.route f).map x

theorem legal_send : Legal (@send _ _ _ _ H) := by unfold send; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Transfer.Prog.plot_read
                                                     ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Target) × Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
                                                     Alphabet.Expr ρ.1.1.1.1.2 ρ.1.1.2) (fun ρ => (Alphabet.Expr.map ρ.1.2) ρ.2) (Transfer.Prog.plot_push
  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Target) × Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (Transfer.Prog.plot_push
  ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Target) (fun ρ => Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Target) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_3) (Plot.app (H.legal_port J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
  (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (H.legal_port J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (H.legal_route J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)

@[simp] theorem send_zero (f : K.Arr A B) : H.send f 0 = 0 := WireMap.map_zero _

@[simp] theorem send_add (f : K.Arr A B) (x y) :
    H.send f (x+y) = H.send f x + H.send f y := WireMap.map_add _ _ _

@[simp] theorem send_neg (f : K.Arr A B) (x) : H.send f (-x) = -H.send f x :=
  WireMap.map_neg _ _

@[simp] theorem send_sub (f : K.Arr A B) (x y) :
    H.send f (x-y) = H.send f x - H.send f y := WireMap.map_sub _ _ _

@[simp] theorem send_id (x) : H.send (Knobs.id A) x = x := by
  ext; simp [send,H.route_id]

@[simp] theorem send_comp (f : K.Arr B C) (k : K.Arr A B) (x) :
    H.send (f.comp k) x = H.send f (H.send k x) := by
  ext; simp [send,H.route_comp]

@[simp] theorem send_plus (f k : K.Arr A B) (x) :
    H.send (f+k) x = H.send f x + H.send k x := by
  ext; simp [send,H.route_add]

@[simp] theorem zero_send (x) : H.send (0 : K.Arr A B) x = 0 := by
  simpa using (H.send_plus (0 : K.Arr A B) 0 x).symm

@[simp] theorem post_send (f : K.Arr A B) (i d x) :
    post i d ⋆ₑ H.send f x = H.send f (post i d ⋆ₑ x) := Op.post_map ..

@[simp] theorem plug_send (f : K.Arr A B) (i x) :
    plug i ⋆ₑ H.send f x = H.send f (plug i ⋆ₑ x) := H.post_send ..

@[simp] theorem hop_send (f : K.Arr A B) (d x) :
    hop d ⋆ₑ H.send f x = H.send f (hop d ⋆ₑ x) := H.post_send ..

theorem ok_eye (hx : b.Good x) : b.Ok {see (H.eye A) 0 x} :=
  Budget.see_ok (H.sense_eye A) (by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                     have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                     have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                     exact Classical.byContradiction q6)) hx

end Motor

theorem Budget.Good.send (hx : b.Good x) (f : K.Arr A B) : b.Good (H.send f x) :=
  hx.map _ (fun _ => H.safe_route f)

namespace Market

theorem Live.send (p : H.Live o x) (f : K.Arr A B) : H.Live o (H.send f x) :=
  let ⟨_,d,h⟩ := p.cover
  ⟨p.good.send f,_,d,h.map _⟩

theorem Knows.send {g} (p : H.Knows o g {see (H.eye A) 0 x}) (f : K.Arr A B) :
    H.Knows o g {see (H.eye B) 0 (H.send f x)} :=
  p.trans (.free p.right (H.ok_eye (p.good.send f)) (H.wire f p.right (by simp)))

theorem Silent.send (p : H.Silent o {see (H.eye A) 0 x}) (f : K.Arr A B) :
    H.Silent o {see (H.eye B) 0 (H.send f x)} :=
  p.trans ((Knows.refl p.ok).send f)
