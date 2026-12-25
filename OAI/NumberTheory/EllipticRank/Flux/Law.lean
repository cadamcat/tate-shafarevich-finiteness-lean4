-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Flux.Compile

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

namespace Port
variable {b} (w : b.Port) {A B : Wire}
attribute [local instance] wire_small

variable {f g : p.V ⟶ₕ p.V}

theorem readout (h : Mobile f) {F : Pointer p A} {k : Passable F}
    {y : (w.room A).El ⊤} (hy : y ∈ₕ w.trace A F k)
    {a c : Little.Arr A cell}
    (u : (run p a).comp F = eye p)
    (v : (run p c).comp F = (eye p).comp f) :
    w.compile f h (w.act a y) = w.act c y :=
  w.compute h k hy a c (Moves.id _) (by rw [u,Hom.comp_id]) (by rw [v, Hom.comp_id])

theorem compile_id : w.compile _ (Moves.id p.base) = Hom.id _ := by
  apply Hom.ext
  intro x
  have e : (run p (Little.id _)).comp (eye p) = eye p := by rw [engine_id, Hom.id_comp]
  obtain ⟨y,hy,rfl⟩ := w.sample sight _ e x
  rw [Hom.id_apply]
  exact w.readout _ hy e (by rw [e,Hom.comp_id])

theorem compile_zero : w.compile _ (Moves.zero p.base p.base) = 0 := by
  apply Hom.ext
  intro x
  have e : (run p (Little.id _)).comp (eye p) = eye p := by rw [engine_id, Hom.id_comp]
  obtain ⟨y,hy,rfl⟩ := w.sample sight _ e x
  rw [w.readout _ hy e (c := 0), act_zero,Hom.zero_apply,Hom.zero_apply]
  rw [engine_zero]
  apply Hom.ext; simp

private theorem triple (h : Mobile f) (k : Mobile g) :
    ∃ (A : Wire) (F : Pointer p A), Passable F ∧
      ∃ a c q : Little.Arr A cell, (run p a).comp F = eye p ∧
        (run p c).comp F = (eye p).comp f ∧ (run p q).comp F = (eye p).comp g := by
  refine ⟨Little.prod pair cell,_,fork_passable (carries h) (sight.comp k),
    left.comp (Little.fst ..),right.comp (Little.fst ..),Little.snd ..,
    ?_,?_, fork_snd ..⟩
  · rw [engine_comp, Hom.comp_assoc, fork_fst]; exact fork_fst ..
  · rw [engine_comp, Hom.comp_assoc, fork_fst]; exact fork_snd ..

/-- Read id, `f`, `g` on one pointer; add readout matrices for `f+g`. -/
theorem compile_add (h : Mobile f) (k : Mobile g) :
    w.compile _ (h.add k) = w.compile f h + w.compile g k := by
  obtain ⟨A,F,t,a,c,q,e,u,v⟩ := triple h k
  apply Hom.ext
  intro x
  obtain ⟨y,hy,rfl⟩ := w.sample t a e x
  rw [Hom.add_apply,w.readout h hy e u,w.readout k hy e v,
    ← Hom.add_apply, ← act_add]
  apply w.readout _ hy e
  rw [engine_add]
  apply Hom.ext
  intro z
  rw [Hom.comp_apply,Hom.add_apply,
    ← Hom.comp_apply, ← Hom.comp_apply (run p q), u, v]
  simp

/-- Read id, `g`, `f.comp g` together. -/
theorem compile_comp (h : Mobile f) (k : Mobile g) :
    w.compile _ (h.comp k) = (w.compile f h).comp (w.compile g k) := by
  obtain ⟨A,F,t,a,c,q,e,u,v⟩ := triple k (h.comp k)
  apply Hom.ext
  intro x
  obtain ⟨y,hy,rfl⟩ := w.sample t a e x
  rw [w.readout _ hy e v, Hom.comp_apply, w.readout k hy e u, w.compute h t hy c q k u v]

theorem stone_double : (Hom.id w.stone + Hom.id w.stone).Injective := by
  rw [← w.compile_id, ← compile_add]
  apply compile_inj
  rw [p.double.ker, Sub.dim_bot]
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   let q6 := Tropic.Step.zero q4
   have q7 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 8 rfl)
   have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 8) q5) (@Iff.refl _) q7
   have q9 := Tropic.Step.cmp_link q4 (Scale.v activateScale) (Ej 8) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   have q10 := Tropic.Op.subRow q4 (Scale.v activateScale) (Scale.v activateScale)
   have q11 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.v activateScale) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q4))))
   have q12 := Tropic.X.NF.sub _ _ _ _ _ _ _ q10 (Tropic.X.NF.atom q4 (Scale.v activateScale)) (Tropic.X.NF.atom q4 (Scale.v activateScale)) q11
   have q13 := Tropic.Op.eqSub q4 (Scale.v activateScale) (Scale.v activateScale)
   have q14 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Scale.v activateScale) (Scale.v activateScale))) q13 rfl
   have q15 := Tropic.X.D.good _ _ q6 _ _ _ q12 (Tropic.Step.of_zero _ _ false q14)
   have q16 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) q16
   have q18 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 0))) (Tropic.Op.leSub q4 (Ej 0) (Ej 0)) (@And.left _ _ (@Ej_trigger _))
   have q19 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
   have q20 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q17 q18) q19
   have q21 := Tropic.X.D.doneNeg _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q20 rfl q19
   have q22 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q15 rfl) q21
   have q23 := fun (q2 : Tropic.Cmp q4 (Scale.v activateScale) q5 q6) => Tropic.Step.cmp_link _ _ _ _ q2 q9 q22
   have q24 := Iff.refl (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v activateScale) 1 (@Scale.R.val z.G 0)))
   have q25 := @Iff.mpr _ (¬Tropic.Cmp q4 (Scale.v activateScale) q5 q6) q24 q23
   have q26 := fun (q1 : @Not (@Scale.Tiny activateScale (@Scale.R.val z.G 0))) => q1 q25
   exact Classical.byContradiction q26)

theorem compile_congr (h : Mobile f) (k : Mobile g) (e : f = g) :
    w.compile f h = w.compile g k := by subst g; rfl
