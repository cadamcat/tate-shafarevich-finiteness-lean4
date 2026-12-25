-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.LEX.Stamp

/-! Tactics and lemmas for manipulating explicit tests.
No native proof generation; builds ordinary Lean terms of applications. -/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Flow.Test
variable {P : Ports} {Ω A : Type} {T U : Test P Ω} {d : ℝ}

lemma on_floor (T : Test P Ω) : 0 ≤ T := nonneg

lemma both {X : Test P Ω} (l : T ≤ X) (r : U ≤ X) : T + U ≤ X :=
  add_le.mpr ⟨l,r⟩

lemma subleft (X : Test P Ω) (l : T ≤ U) : T ≤ U + X := l.trans fst_le
lemma subright (X : Test P Ω) (l : T ≤ U) : T ≤ X + U := l.trans snd_le

lemma subtap {f : Ω → A} {e} (r : exact e f ≤ T) (l : d ≤ e) :
    exact d f ≤ T :=
  (exact_mono l).trans r

lemma tap_add [Add A] {f g : Ω → A}
    (l : exact d f ≤ T) (r : exact d g ≤ T) :
    exact d (f + g) ≤ T :=
  exact_le.mpr fun _ _ a => congrArg₂ (· + ·) (a.eq l) (a.eq r)

lemma tap_sub [Sub A] {f g : Ω → A}
    (l : exact d f ≤ T) (r : exact d g ≤ T) :
    exact d (f - g) ≤ T :=
  exact_le.mpr fun _ _ a => congrArg₂ (· - ·) (a.eq l) (a.eq r)

section
variable [AddCommGroup A]

lemma tap_of_add (g : Ω → A) {f}
    (l : exact d (f + g) ≤ T) (r : exact d g ≤ T) : exact d f ≤ T := by
  simpa using tap_sub l r

lemma tap_of_sum (f : Ω → A) {g}
    (l : exact d (f + g) ≤ T) (r : exact d f ≤ T) : exact d g ≤ T := by
  rw [add_comm] at l
  exact tap_of_add _ l r

lemma tap_of_sub (g : Ω → A) {f}
    (l : exact d (f - g) ≤ T) (r : exact d g ≤ T) : exact d f ≤ T := by
  simpa using tap_add l r

end

lemma Stitch.retain {X : Test P Ω} {Y : DeskTheory.Exact Ω}
    (l : T ≤ X) (r : T.solid.stamp 0 ≤ Y) : Stitch X Y T :=
  (show Stitch T (T.solid.stamp 0) T by simpa using stitch_dil T 1 0).up l r

lemma Stitch.retain_plain {X Y A : DeskTheory.Exact Ω}
    (l : A ≤ X) (r : A.stamp 0 ≤ Y) : Stitch X Y A :=
  retain l (by simpa)

end OAI.NumberTheory.RankCircuits.Flow.Test










