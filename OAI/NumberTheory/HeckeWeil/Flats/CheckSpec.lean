-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.HeckeWeil.Flats.Sign

/-!
# Signed contractions with permutation tags

Cost specification.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical

/-- Guess-and-check sign sum, with bounds on guesses and deterministic gates. -/
def Checks {α : Type} [Bus α] (f : α → ℚ) (g k : ℕ) : Prop :=
  ∃ b ≤ g, ∃ s : α × Bits b → SignType, Gates s k ∧
    ∀ x, f x = ∑ u, (s (x, u) : ℚ)

/-- Assignment to pins of a Tag call. -/
@[ext] structure Call (n w : ℕ) where
  dst : Fin n → Fin n
  src : Fin n → Bits w
  tgt : Fin n → Bits w

variable {n w : ℕ}

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Call.bus : Bus (Call n w) := Bus.equiv
  (Equiv.mk (fun p : Call n w => (p.dst, (p.src, p.tgt))) (fun t : (Fin n → Fin n) × (Fin n → Bits w) × (Fin n → Bits w) => (⟨t.1, t.2.1, t.2.2⟩ : Call n w)) (fun _ => rfl) (fun _ => rfl))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Call.bus_width :
    width (Call n w) = width ((Fin n → Fin n) × (Fin n → Bits w) × (Fin n → Bits w)) := rfl

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Call.bus_mk :
    Gates (fun t : (Fin n → Fin n) × (Fin n → Bits w) × (Fin n → Bits w) => (⟨t.1, t.2.1, t.2.2⟩ : Call n w)) 0 := Cost.own ((Fin n → Fin n) × (Fin n → Bits w) × (Fin n → Bits w))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Call.bus_proj_dst :
    Gates (fun p : Call n w => p.dst) 0 :=
  let h : Cost (.own (Call n w)) (fun p : Call n w => (p.dst, (p.src, p.tgt))) 0 := Cost.own (Call n w)
  (Cost.fst h)

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Call.bus_proj_src :
    Gates (fun p : Call n w => p.src) 0 :=
  let h : Cost (.own (Call n w)) (fun p : Call n w => (p.dst, (p.src, p.tgt))) 0 := Cost.own (Call n w)
  (Cost.fst (Cost.snd h))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Call.bus_proj_tgt :
    Gates (fun p : Call n w => p.tgt) 0 :=
  let h : Cost (.own (Call n w)) (fun p : Call n w => (p.dst, (p.src, p.tgt))) 0 := Cost.own (Call n w)
  (Cost.snd (Cost.snd h))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Call.bus_pin : Finite (Pin (Call n w)) :=
  inferInstanceAs (Finite (Pin ((Fin n → Fin n) × (Fin n → Bits w) × (Fin n → Bits w))))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Call.bus_finite : Finite (Call n w) := Bus.finite (Call n w)

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Call.bus_ready : Ready (Call n w) :=
  Ready.equiv
    (Equiv.mk (fun p : Call n w => (p.dst, (p.src, p.tgt))) (fun t : (Fin n → Fin n) × (Fin n → Bits w) × (Fin n → Bits w) => (⟨t.1, t.2.1, t.2.2⟩ : Call n w)) (fun _ => rfl) (fun _ => rfl))

namespace Call

instance : Fintype (Call n w) := .ofFinite _

def Valid (c : Call n w) : Prop :=
  Function.Bijective c.dst ∧ ∀ i, c.tgt (c.dst i) = c.src i

def eval (c : Call n w) : ℚ := if c.Valid then 1 else 0

def idle (n w : ℕ) : Call n w := ⟨id, fun _ _ => false, fun _ _ => false⟩

instance : Inhabited (Call n w) := ⟨idle ..⟩

@[simp] theorem valid_idle : (idle n w).Valid :=
  ⟨Function.bijective_id, fun _ => rfl⟩

@[simp] theorem eval_idle : (idle n w).eval = 1 := if_pos valid_idle

end Call

/-- Cut open a number of Tag calls and present the rest by guess-and-check.
Call pins are not counted among guesses. -/
def Tagged {α : Type} [Bus α] (f : α → ℚ) (n w count g k : ℕ) : Prop :=
  ∃ t ≤ count, ∃ F : α × (Fin t → Call n w) → ℚ, Checks F g k ∧
    ∀ x, f x = ∑ cs, F (x, cs) * ∏ i, (cs i).eval

end OAI.NumberTheory.HeckeWeil.Flats
