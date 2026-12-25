-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Low.AutoCore
public import OAI.NumberTheory.EllipticRank.Low.Smooth

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square

namespace Tune
end Tune
namespace Portal
namespace Matches
end Matches
namespace Maps
end Maps
end Portal
namespace Render
end Render

namespace Rules

variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {t : Tune G L}

variable {a : Portal t X x} {b : Portal t Y y} {c : Portal t Z z}
variable {F : X ⟶ₕ Y} {f : x ⟶ₕ y} {U U' : X.Sub} {u u' : x.Sub}
variable {V : Y.Sub} {v : y.Sub}

theorem and {A B P Q} (h : Sends t A P) (k : Sends t B Q) :
    Sends t (A ∧ B) (P ∧ Q) := fun p => ⟨h p.1,k p.2⟩

theorem sub_eq (h : a.Matches U u) (k : a.Matches U' u') :
    Sends t (U = U') (u = u') := h.eq k
theorem sub_le (h : a.Matches U u) (k : a.Matches U' u') :
    Sends t (U ≤ U') (u ≤ u') := h.le k

theorem map_eq {H g} (h : a.Maps b F f) (k : a.Maps b H g) :
    Sends t (F = H) (f = g) := h.eq k

theorem span_eq {A B m n} (h : t.Span A m) (k : t.Span B n) :
    Sends t (A = B) (m = n) := h.eq k
theorem span_le {A B m n} (h : t.Span A m) (k : t.Span B n) :
    Sends t (A ≤ B) (m ≤ n) := h.le k

theorem mono (h : a.Maps b F f) : Sends t F.Injective f.Injective := h.mono
theorem epi (h : a.Maps b F f) : Sends t F.Surjective f.Surjective := h.epi
theorem bij (h : a.Maps b F f) : Sends t F.Bijective f.Bijective := h.bij

theorem mounts {W w} {d : Portal t W w}
    {H : Z ⟶ₕ W} {g : z ⟶ₕ w}
    {P : U.obj ⟶ₕ Z} {p : u.obj ⟶ₕ z}
    {Q : V.obj ⟶ₕ W} {q : v.obj ⟶ₕ w}
    (hU : a.Matches U u) (hV : b.Matches V v)
    (h : a.Maps b F f) (k : c.Maps d H g)
    (l : hU.obj.Maps c P p) (r : hV.obj.Maps d Q q) :
    Sends t (Mounts F H P Q) (Mounts f g p q) := by
  rintro ⟨s,e⟩
  exact ⟨(h.image hU).le hV s,
    (r.comp (h.subMap hU hV s _)).eq (k.comp l) e⟩

theorem free [C.Rolls] [D.Rolls] (h : a.Gentle) (k : a.Matches U u)
    {B s M m} (d : t.Fix B s) (n : t.Span M m) :
    Sends t (U.Free B M) (u.Free s m) :=
  h.free k d n

end Rules

namespace Render

variable {z : Plates false} {r : Scope z.toParams} {b : KitParts r.drop}
variable (f : Render z r b)

theorem unit_mul {A x} (h : f.tune.Fix A x) :
    f.tune.Span (z.unit * A) (b.out.unit * x) := by
  unfold Tune.Span
  rw [← f.unit, mul_comm _ A, mul_div_cancel_right₀ _ f.tune.pos.ne', f.one, one_mul]
  exact h

theorem fix_B : f.tune.Fix z.B b.out.B := by
  refine f.tune.fix_res ?_
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v q2.G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
   have q7 := Tropic.Step.cmp_link q4 (Scale.v q2.sharp) (Scale.v q2.G) (Tropic.Step.one q4) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
   have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q4 (Scale.v q2.h))) (Tropic.fork q4 3 (fun h =>
     Scale.v r.L) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v r.L)) fun h => q2.bar)) }) 2 (Tropic.Step.cost q4 (Scale.v q2.h)) 7 rfl rfl
   have q9 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v r.L))
   have q10 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
   have q11 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
   have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q4 (Scale.v q2.h))) (Tropic.fork q4 3 (fun h =>
     Scale.v r.L) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v r.L)) fun h => q2.bar)) }) 1 (Scale.v q2.h) 7 rfl rfl
   have q13 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v r.L))
   have q14 := Tropic.Mag.weak _ _ _ q5 _ _ q12 _ _ q8 (Tropic.Step.cost_lb q4 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q11) q13
   have q15 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q8 q10) _ q14
   have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q15
   have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q7 _ q16 (@Tropic.checked q4 _ _ 7 rfl rfl)
   have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q4 (Scale.v q2.h))) (Tropic.fork q4 3 (fun h =>
     Scale.v r.L) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v r.L)) fun h => q2.bar)) }) 3 (Scale.v r.L) 7 rfl rfl
   have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q4 (Scale.v q2.h))) (Tropic.fork q4 3 (fun h =>
     Scale.v r.L) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v r.L)) fun h => q2.bar)) }) 4 (Tropic.Step.cost q4 (Scale.v r.L)) 7 rfl rfl
   have q20 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.h) (Scale.v r.L) (Tropic.Step.one q4)) (@Iff.refl _) (@Scope.bigger z.toParams r)
   have q21 := Tropic.Mag.weak _ _ _ q5 _ _ q18 _ _ q19 (Tropic.Step.cost_lb q4 (Scale.v r.L)) (Tropic.Step.cmp_z _ _ _ _ q20) q13
   have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q9)) _ q21
   have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q22
   have q24 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q4 (Scale.v q2.h))) (Tropic.fork q4 3 (fun h =>
     Scale.v r.L) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v r.L)) fun h => q2.bar)) }) 0 (Tropic.Step.one q4) 7 rfl rfl
   have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q4 (Scale.v q2.h))) (Tropic.fork q4 3 (fun h =>
     Scale.v r.L) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v r.L)) fun h => q2.bar)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 3))))))) 7 rfl rfl
   have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q18 q20 q7 _ q23 q25
   have q27 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q2.bar (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
   have q28 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) _ _ q24 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q27) (@Tropic.Mag.leftMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9))
   have q31 := fun (q1 : ¬Scale.Mod r.L q2.bar) => have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) q1 q7 _ q28 (@Tropic.checked q4 _ _ 7 rfl rfl) :); have q30 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q17 q26) q29 :); (Tropic.Mag.finish _ _ q30 :)
   exact Classical.byContradiction q31)

theorem middle (x p) {U u} (h : (f.V x).Matches U u) :
    (f.Vy x p).Matches (z.onMiddle p U) (b.out.onMiddle p u) := by
  (set_option backward.isDefEq.respectTransparency false in
   exact Portal.Maps.image (@slice z r b f x p) (@Portal.Maps.preimage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Matches.inc _ _ _ _ _ _ _ _ _ _ _ _ (@film z r b f x p)) (@double z r b f x p U u h)))

end Render
