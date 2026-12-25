-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Run
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Twin

/-! Shared speed parameters. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

def radixD (M : ℕ) := 2 ^ (⌜10000⌝ * M - 1)

/-- Interface lengths at one height:
b short arity, d its log, w child width, v incoming width (4 times parent). -/
structure Focus (c : Scale) where
  d : ℕ
  b : ℕ
  w : ℕ
  v : ℕ
  d_low : d ≥ c.s
  d_top : d ≤ c.h
  bits : ℕ
  binary : d = 2 ^ bits
  b_eq : b = 2 ^ d
  w_eq : w = d * c.s ^ ⌜104⌝
  v_eq : v = 4 * (radixD c.M * w)


/-- Geometry layout numbers: contact radius M, catalyst multiplier factor. -/
structure Layout (c : Scale) where
  M : ℕ
  factor : ℕ
  M_pos : M ≥ 1
  M_le : M ≤ c.r0
  factor_pos : factor ≥ 1
  factor_le : factor ≤ c.r0
  bits : ℕ
  binary : factor = 2 ^ bits



variable {c : Scale}

/-- One recursive call worth of volume; b words of width w. -/
def Focus.hop (f : Focus c) := f.b * f.w

def Layout.capacity (l : Layout c) (f : Focus c) := l.factor * f.hop

def slots (c : Scale) := c.r0 ^ ⌜100000⌝

def boxGuess (f : Focus c) := f.hop * c.r0 ^ ⌜1000000⌝

def boxCost (f : Focus c) := f.hop * c.s ^ 8

def boxScore (f : Focus c) := f.hop * c.s

def toll (c : Scale) := c.r0

/-- Public summary; m bounds counters and absolute exponent;
p bounds slots allowed. -/
@[ext] structure Score (m p : ℕ) where
  exp : Signed m
  room : Fin (p + 1)
  log : Bool → Bool → Fin (m + 1)

section
variable (m p : ℕ)
instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Score.bus : Bus (Score m p) := Bus.equiv
  (Equiv.mk (fun p : Score m p => (p.exp, (p.room, p.log))) (fun t : Signed m × Fin (p + 1) × (Bool → Bool → Fin (m + 1)) => (⟨t.1, t.2.1, t.2.2⟩ : Score m p)) (fun _ => rfl) (fun _ => rfl))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Score.bus_width :
    width (Score m p) = width (Signed m × Fin (p + 1) × (Bool → Bool → Fin (m + 1))) := rfl

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Score.bus_mk :
    Gates (fun t : Signed m × Fin (p + 1) × (Bool → Bool → Fin (m + 1)) => (⟨t.1, t.2.1, t.2.2⟩ : Score m p)) 0 := Cost.own (Signed m × Fin (p + 1) × (Bool → Bool → Fin (m + 1)))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Score.bus_proj_exp :
    Gates (fun p : Score m p => p.exp) 0 :=
  let h : Cost (.own (Score m p)) (fun p : Score m p => (p.exp, (p.room, p.log))) 0 := Cost.own (Score m p)
  (Cost.fst h)

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Score.bus_proj_room :
    Gates (fun p : Score m p => p.room) 0 :=
  let h : Cost (.own (Score m p)) (fun p : Score m p => (p.exp, (p.room, p.log))) 0 := Cost.own (Score m p)
  (Cost.fst (Cost.snd h))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Score.bus_proj_log :
    Gates (fun p : Score m p => p.log) 0 :=
  let h : Cost (.own (Score m p)) (fun p : Score m p => (p.exp, (p.room, p.log))) 0 := Cost.own (Score m p)
  (Cost.snd (Cost.snd h))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Score.bus_pin : Finite (Pin (Score m p)) :=
  inferInstanceAs (Finite (Pin (Signed m × Fin (p + 1) × (Bool → Bool → Fin (m + 1)))))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Score.bus_finite : Finite (Score m p) := Bus.finite (Score m p)

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Speed.Score.bus_ready : Ready (Score m p) :=
  Ready.equiv
    (Equiv.mk (fun p : Score m p => (p.exp, (p.room, p.log))) (fun t : Signed m × Fin (p + 1) × (Bool → Bool → Fin (m + 1)) => (⟨t.1, t.2.1, t.2.2⟩ : Score m p)) (fun _ => rfl) (fun _ => rfl))
instance : Fintype (Score m p) := .ofFinite _
end

def Score.meter {m p : ℕ} (s : Score m p) : Meter :=
  fun i j => (s.log i j).val

def ticks (t : Meter) := ∑ i, ∑ j, t i j

abbrev BoxScore (f : Focus c) := Score (boxScore f) (slots c)

end OAI.NumberTheory.HeckeWeil.Flats.Speed
