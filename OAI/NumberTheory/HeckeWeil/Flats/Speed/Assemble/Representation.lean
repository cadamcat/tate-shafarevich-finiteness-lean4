-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Level

/-!
# Invariant: representation by a public sum of block products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

variable {c : Scale}

abbrev Tape (c : Scale) := c.Tick → c.Input

/-- An instruction for single block -/
@[ext] structure Command (l : Level c) (key : Bank) where
  knob : key.α
  read : l.Time → c.Tick

/-- A ticket for a weighted block product -/
@[ext] structure Ticket (l : Level c) (key : Bank) where
  ok : Bool
  exp : Signed l.cap
  cmd : l.Block → Command l key

section
variable (l : Level c) (key : Bank)
instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Command.bus : Bus (Command l key) := Bus.equiv
  (Equiv.mk (fun p : Command l key => (p.knob, p.read)) (fun t : key.α × (l.Time → c.Tick) => (⟨t.1, t.2⟩ : Command l key)) (fun _ => rfl) (fun _ => rfl))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Command.bus_width :
    width (Command l key) = width (key.α × (l.Time → c.Tick)) := rfl

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Command.bus_mk :
    Gates (fun t : key.α × (l.Time → c.Tick) => (⟨t.1, t.2⟩ : Command l key)) 0 := Cost.own (key.α × (l.Time → c.Tick))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Command.bus_proj_knob :
    Gates (fun p : Command l key => p.knob) 0 :=
  let h : Cost (.own (Command l key)) (fun p : Command l key => (p.knob, p.read)) 0 := Cost.own (Command l key)
  (Cost.fst h)

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Command.bus_proj_read :
    Gates (fun p : Command l key => p.read) 0 :=
  let h : Cost (.own (Command l key)) (fun p : Command l key => (p.knob, p.read)) 0 := Cost.own (Command l key)
  (Cost.snd h)

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Command.bus_pin : Finite (Pin (Command l key)) :=
  inferInstanceAs (Finite (Pin (key.α × (l.Time → c.Tick))))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Command.bus_finite : Finite (Command l key) := Bus.finite (Command l key)

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Command.bus_ready : Ready (Command l key) :=
  Ready.equiv
    (Equiv.mk (fun p : Command l key => (p.knob, p.read)) (fun t : key.α × (l.Time → c.Tick) => (⟨t.1, t.2⟩ : Command l key)) (fun _ => rfl) (fun _ => rfl))
instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Ticket.bus : Bus (Ticket l key) := Bus.equiv
  (Equiv.mk (fun p : Ticket l key => (p.ok, (p.exp, p.cmd))) (fun t : Bool × Signed l.cap × (l.Block → Speed.Assemble.Command l key) => (⟨t.1, t.2.1, t.2.2⟩ : Ticket l key)) (fun _ => rfl) (fun _ => rfl))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Ticket.bus_width :
    width (Ticket l key) = width (Bool × Signed l.cap × (l.Block → Speed.Assemble.Command l key)) := rfl

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Ticket.bus_mk :
    Gates (fun t : Bool × Signed l.cap × (l.Block → Speed.Assemble.Command l key) => (⟨t.1, t.2.1, t.2.2⟩ : Ticket l key)) 0 := Cost.own (Bool × Signed l.cap × (l.Block → Speed.Assemble.Command l key))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Ticket.bus_proj_ok :
    Gates (fun p : Ticket l key => p.ok) 0 :=
  let h : Cost (.own (Ticket l key)) (fun p : Ticket l key => (p.ok, (p.exp, p.cmd))) 0 := Cost.own (Ticket l key)
  (Cost.fst h)

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Ticket.bus_proj_exp :
    Gates (fun p : Ticket l key => p.exp) 0 :=
  let h : Cost (.own (Ticket l key)) (fun p : Ticket l key => (p.ok, (p.exp, p.cmd))) 0 := Cost.own (Ticket l key)
  (Cost.fst (Cost.snd h))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Ticket.bus_proj_cmd :
    Gates (fun p : Ticket l key => p.cmd) 0 :=
  let h : Cost (.own (Ticket l key)) (fun p : Ticket l key => (p.ok, (p.exp, p.cmd))) 0 := Cost.own (Ticket l key)
  (Cost.snd (Cost.snd h))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Ticket.bus_pin : Finite (Pin (Ticket l key)) :=
  inferInstanceAs (Finite (Pin (Bool × Signed l.cap × (l.Block → Speed.Assemble.Command l key))))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Ticket.bus_finite : Finite (Ticket l key) := Bus.finite (Ticket l key)

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Ticket.bus_ready : Ready (Ticket l key) :=
  Ready.equiv
    (Equiv.mk (fun p : Ticket l key => (p.ok, (p.exp, p.cmd))) (fun t : Bool × Signed l.cap × (l.Block → Speed.Assemble.Command l key) => (⟨t.1, t.2.1, t.2.2⟩ : Ticket l key)) (fun _ => rfl) (fun _ => rfl))
end

/-- Block input type -/
abbrev Frame (l : Level c) (key : Bank) :=
  key.α × (l.Time → c.Input)

def Command.frame {l : Level c} {key : Bank}
    (p : Command l key) (x : Tape c) : Frame l key :=
  (p.knob, fun i => x (p.read i))

/-- Two-level representation with size budgets from `Level`:
* public part generates tickets from indices
* block hardware gets knob and tick data, computes by guess sum
  and Tag calls -/
structure Rep (l : Level c) where
  index : Bank
  key : Bank
  bank : Bank
  small : width index.α ≤ l.bits
  size_key : width key.α ≤ l.knob
  size_bank : width bank.α ≤ l.mass
  issue : index.α → Ticket l key
  gates_issue : Gates issue l.admin
  /-- Block circuit function per guess, producing sign and queries -/
  run : Frame l key × bank.α → Finish l.n l.w (Fin l.calls)
  gates : Gates run l.cost


variable {l : Level c} (r : Rep l)

/-- Value at one block -/
def Rep.block (y : Frame l r.key) : ℚ :=
  ∑ u, weight (r.run (y, u))

/-- Ticket summand (dyadic weight × product of block values; or zero) -/
def Rep.term (p : Ticket l r.key) (x : Tape c) : ℚ :=
  if p.ok then 2 ^ p.exp.val * ∏ b, r.block ((p.cmd b).frame x)
  else 0

/-- Represented function, summing over public indices -/
def Rep.eval (x : Tape c) : ℚ :=
  ∑ i, r.term (r.issue i) x

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
