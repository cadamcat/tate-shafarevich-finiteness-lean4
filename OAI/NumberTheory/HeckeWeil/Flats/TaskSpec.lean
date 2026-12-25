-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.FeedbackSpec

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Scale

variable (c : Scale)

/-- Maximum arity in chunks. -/
def maxInputs := c.p ^ ⌜128⌝

/-- Dictionary key length. -/
def keyBits := c.p ^ ⌜512⌝

/-- Processor state size in bits. -/
def stateBits := c.p ^ ⌜4096⌝

/-- Arity `size.val + 1`, always nonempty. -/
abbrev Size := Fin c.maxInputs

/-- Job key. -/
abbrev TaskKey := Bits c.keyBits

/-- Processor state. -/
abbrev TaskState := Bits c.stateBits

/-- Branching program with ternary output; each step reads at most one input bit. -/
structure Processor where
  start : c.TaskState
  query : c.TaskState → Option (c.Size × Fin c.q)
  step : c.TaskState → Bool → c.TaskState
  finish : c.TaskState → SignType

/-- No cost constraint on dictionary entries beyond processor format and evaluation time. -/
abbrev Dictionary := c.Size → c.TaskKey → c.Processor

/-- Job descriptor. First `size.val+1` addresses used (chunks in exterior or scratch); key
and size select processor. -/
@[ext] structure Job where
  size : c.Size
  key : c.TaskKey
  src : c.Size → c.Page × c.Addr

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Job.bus : Bus (Job c) := Bus.equiv
  (Equiv.mk (fun p : Job c => (p.size, (p.key, p.src))) (fun t : c.Size × c.TaskKey × (c.Size → c.Page × c.Addr) => (⟨t.1, t.2.1, t.2.2⟩ : Job c)) (fun _ => rfl) (fun _ => rfl))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Job.bus_width :
    width (Job c) = width (c.Size × c.TaskKey × (c.Size → c.Page × c.Addr)) := rfl

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Job.bus_mk :
    Gates (fun t : c.Size × c.TaskKey × (c.Size → c.Page × c.Addr) => (⟨t.1, t.2.1, t.2.2⟩ : Job c)) 0 := Cost.own (c.Size × c.TaskKey × (c.Size → c.Page × c.Addr))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Job.bus_proj_size :
    Gates (fun p : Job c => p.size) 0 :=
  let h : Cost (.own (Job c)) (fun p : Job c => (p.size, (p.key, p.src))) 0 := Cost.own (Job c)
  (Cost.fst h)

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Job.bus_proj_key :
    Gates (fun p : Job c => p.key) 0 :=
  let h : Cost (.own (Job c)) (fun p : Job c => (p.size, (p.key, p.src))) 0 := Cost.own (Job c)
  (Cost.fst (Cost.snd h))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Job.bus_proj_src :
    Gates (fun p : Job c => p.src) 0 :=
  let h : Cost (.own (Job c)) (fun p : Job c => (p.size, (p.key, p.src))) 0 := Cost.own (Job c)
  (Cost.snd (Cost.snd h))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Job.bus_pin : Finite (Pin (Job c)) :=
  inferInstanceAs (Finite (Pin (c.Size × c.TaskKey × (c.Size → c.Page × c.Addr))))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Job.bus_finite : Finite (Job c) := Bus.finite (Job c)

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Job.bus_ready : Ready (Job c) :=
  Ready.equiv
    (Equiv.mk (fun p : Job c => (p.size, (p.key, p.src))) (fun t : c.Size × c.TaskKey × (c.Size → c.Page × c.Addr) => (⟨t.1, t.2.1, t.2.2⟩ : Job c)) (fun _ => rfl) (fun _ => rfl))

/-- Jobs together with dyadic exponent. -/
@[ext] structure Roster (n : ℕ) where
  jobs : Fin n → c.Job
  exponent : Signed c.shellExp

variable (n : ℕ)

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Roster.bus : Bus (Roster c n) := Bus.equiv
  (Equiv.mk (fun p : Roster c n => (p.jobs, p.exponent)) (fun t : (Fin n → c.Job) × Signed c.shellExp => (⟨t.1, t.2⟩ : Roster c n)) (fun _ => rfl) (fun _ => rfl))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Roster.bus_width :
    width (Roster c n) = width ((Fin n → c.Job) × Signed c.shellExp) := rfl

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Roster.bus_mk :
    Gates (fun t : (Fin n → c.Job) × Signed c.shellExp => (⟨t.1, t.2⟩ : Roster c n)) 0 := Cost.own ((Fin n → c.Job) × Signed c.shellExp)

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Roster.bus_proj_jobs :
    Gates (fun p : Roster c n => p.jobs) 0 :=
  let h : Cost (.own (Roster c n)) (fun p : Roster c n => (p.jobs, p.exponent)) 0 := Cost.own (Roster c n)
  (Cost.fst h)

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Roster.bus_proj_exponent :
    Gates (fun p : Roster c n => p.exponent) 0 :=
  let h : Cost (.own (Roster c n)) (fun p : Roster c n => (p.jobs, p.exponent)) 0 := Cost.own (Roster c n)
  (Cost.snd h)

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Roster.bus_pin : Finite (Pin (Roster c n)) :=
  inferInstanceAs (Finite (Pin ((Fin n → c.Job) × Signed c.shellExp)))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Roster.bus_finite : Finite (Roster c n) := Bus.finite (Roster c n)

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.Roster.bus_ready : Ready (Roster c n) :=
  Ready.equiv
    (Equiv.mk (fun p : Roster c n => (p.jobs, p.exponent)) (fun t : (Fin n → c.Job) × Signed c.shellExp => (⟨t.1, t.2⟩ : Roster c n)) (fun _ => rfl) (fun _ => rfl))

/-- Global planning budget (gates, bits, job count). -/
def taskCost := c.E / c.J ^ 9

/-- Address uses allowed per page. -/
def quota := c.T ^ 2 - c.T ^ 2 / c.r ^ ⌜1100⌝

variable {c : Scale} {n : ℕ}

/-- Single step. -/
def Processor.run (p : c.Processor) (x : c.Size → Bits c.q) (s : c.TaskState) : c.TaskState :=
  p.step s ((p.query s).elim false fun i => x i.1 i.2)

/-- Output after allotted time (proportional to total live input bits). -/
def Processor.eval (p : c.Processor) (arity : ℕ) (x : c.Size → Bits c.q) : SignType :=
  p.finish (((p.run x)^[8 * arity * c.q]) p.start)

/-- Uses of a page with multiplicity. -/
def Job.uses (j : c.Job) (p : c.Page) : ℕ :=
  ∑ i, if i ≤ j.size ∧ (j.src i).1 = p then 1 else 0

/-- Chunks available to processor (padded with zeros). -/
def Job.input (j : c.Job) (x : c.Exterior) (u : c.Scratch) : c.Size → Bits c.q :=
  fun i => if i ≤ j.size then fetch x u (j.src i).1 (j.src i).2 else fun _ => false

/-- Job output using dictionary. -/
def Job.eval (j : c.Job) (d : c.Dictionary) (x : c.Exterior) (u : c.Scratch) : SignType :=
  (d j.size j.key).eval (j.size.val + 1) (j.input x u)

/-- Product of job outputs summed over scratch and scaled. -/
def Roster.eval (r : c.Roster n) (d : c.Dictionary) (x : c.Exterior) : ℚ :=
  2 ^ r.exponent.val * ∑ u, ∏ i, ((r.jobs i).eval d x u : ℚ)

/-- Plan on few free bits, producing an optional roster. Contributing rosters respect a
per-page quota of address uses. -/
structure Tasks (c : Scale) where
  dictionary : c.Dictionary
  n : ℕ
  small : n ≤ c.taskCost
  bits : ℕ
  short : bits ≤ c.taskCost
  plan : Bits bits → Option (c.Roster n)
  gates : Gates plan c.taskCost
  uses (b r x p) : plan b = some r → r.eval dictionary x ≠ 0 → (∑ i, (r.jobs i).uses p) ≤ c.quota


/-- Sum over free bits. -/
def Tasks.eval (t : c.Tasks) (x : c.Exterior) : ℚ :=
  ∑ b, (t.plan b).elim 0 (fun r => r.eval t.dictionary x)

/-- A taggable worker can be used for arbitrary tasks, exactly. -/
def Deploy (c : Scale) : Prop :=
  ∃ w : c.Worker, c.Taggable w ∧
    ∀ t : c.Tasks, ∃ p : c.Plan, ∀ x, t.eval x = p.eval w x

/-- Deployment available at large parameters. -/
class DeployAPI : Prop where
  large (k : ℕ) : Large k Deploy

end OAI.NumberTheory.HeckeWeil.Flats.Scale
