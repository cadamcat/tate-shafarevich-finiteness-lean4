-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.HeckeWeil.Flats.Oom.FM

/-!
Forward singleton propagation before general FM solver.
Particularly effective for costs in a hierarchical scale.

Akin to abstract interpretation with intervals and affine expressions.

Single forward pass. At each variable x, keep at most one upper, one lower
bound (affine in earlier variables). Given a clause at x, try to infer a
unit clause (such a bound) by showing each of its literals implies the desired
one. As candidates take its own literals at x, possibly with earlier bounds
substituted.

For certain hierarchical costs in "log" units we can therefore get something
like automatic calculation of the dominant monomial, despite unknown patterns
of zeros.

We may find a conflict already; otherwise add these units as input to FM.
-/

public section

namespace OAI.NumberTheory.HeckeWeil.Flats.Oom.FM.Forward

theorem toHolds (b : Bool) (x : ℝ) (h : Miss b x → False) : Holds b x :=
  Classical.byContradiction (pivot b x h)

theorem lift1 (A X : Prop) (h : A → False) (a : X → A) : X → False :=
  fun x => h (a x)
theorem lift2 (A B X : Prop) (h : A → B → False) (a : X → A) (b : X → B) : X → False :=
  fun x => h (a x) (b x)
theorem lift3 (A B C X : Prop) (h : A → B → C → False)
    (a : X → A) (b : X → B) (c : X → C) : X → False :=
  fun x => h (a x) (b x) (c x)

theorem trivialImp (A : Prop) : A → A := id
theorem constImp (A B : Prop) (h : B) : A → B := fun _ => h

















end OAI.NumberTheory.HeckeWeil.Flats.Oom.FM.Forward
