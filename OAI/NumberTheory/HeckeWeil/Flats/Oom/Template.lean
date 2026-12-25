-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.HeckeWeil.Flats.Oom.Peak
import Mathlib.Tactic.Ring

/-!
# Preparing clauses as input for the FM solver

Read off the short clauses from lemma applications (Arithmetic).
Given a variable order, sort each row by insertion and prepare the initial clauses.
-/

public section

namespace OAI.NumberTheory.HeckeWeil.Flats.Oom

namespace Order

theorem ins (k : ℤ) (x r t s : ℝ) (h : r = t) (g : dot k x t = s) : dot k x r = s :=
  h.symm ▸ g

theorem zero (x r : ℝ) : dot 0 x r = r := by simp [dot_eq]

theorem step (k l : ℤ) (x y r s : ℝ) (h : dot k x r = s) :
    dot k x (dot l y r) = dot l y s := by rw [← h]; simp only [dot_eq]; ring

theorem add (k l m : ℤ) (x r : ℝ) (e : k + l = m) :
    dot k x (dot l x r) = dot m x r := by
  rw [← e]
  simp only [dot_eq, Int.cast_add]
  ring

theorem del (k l : ℤ) (x r : ℝ) (e : k + l = 0) :
    dot k x (dot l x r) = r :=
  (add k l 0 x r e).trans (zero ..)

theorem restore (b : Bool) (c : ℤ) (x y : ℝ) (e : x = y) :
    Miss b (dot c dotU y) → Miss b (dot c dotU x) := by rw [e]; exact id

end Order

open FM





















end OAI.NumberTheory.HeckeWeil.Flats.Oom
