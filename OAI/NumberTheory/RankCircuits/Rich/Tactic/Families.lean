-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Primitives
public import OAI.NumberTheory.RankCircuits.Rich.Tokens

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA



universe u
variable {I : Obj.{3}}
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]
variable {p : ∀ i, α i → Prop}

theorem Richly.subtype {x : ∀ i, α i} (hx : Richly x) (h : ∀ i, p i (x i)) :
    Richly (fun i => (⟨x i,h i⟩ : Subtype (p i))) := ⟨hx.legal,hx.live⟩

theorem Richly.subtype_val {x : ∀ i, Subtype (p i)} (hx : Richly x) :
    Richly (fun i => (x i).val) := ⟨hx.legal,hx.live⟩

theorem Richly.of_subtype_val {x : ∀ i, Subtype (p i)}
    (h : Richly (fun i => (x i).val)) :
    Richly x := ⟨h.legal,h.live⟩
