-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Playbill
public import OAI.NumberTheory.RankCircuits.NSA.Select

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable {p : Playbill h t}
variable {U : Film h a} {u : Slide p a}

namespace Slide

def bot (p : Playbill h t) (a : r.sig.Wire) : Slide p a := p.cast ⊥ p.bot

theorem legal_bot : Legal (Slide.bot p) := by unfold bot; exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Playbill.legal_cast p J) ‹Plot x›) (Plot.app (Film.legal_bot J) ‹Plot x›)) (plot_proof fun i => p.bot)

theorem plays_bot : Plays ⊥ (bot p a) := p.plays ..

def image (u : Slide p a) (f : r.sig.Arr a b) : Slide p b :=
  p.cast (u.out.image f) (p.image f u.out_ok)

def ker (u : Slide p a) (f : r.sig.Arr a b) : Slide p a :=
  p.cast (u.out.ker f) (p.ker f u.out_ok)

def prod (u : Slide p a) (v : Slide p b) : Slide p (Knobs.prod a b) :=
  p.cast (u.out.prod v.out) (p.prod u.out_ok v.out_ok)

variable [Sized h t]

theorem plays_image (e : Plays U u) (f : r.sig.Arr a b) :
    Plays (U.image f) (image u f) :=
  (p.plays ..).of_same ((u.play.same e).image f)

theorem plays_ker (e : Plays U u) (f : r.sig.Arr a b) :
    Plays (U.ker f) (ker u f) :=
  (p.plays ..).of_same ((u.play.same e).ker f)

theorem plays_prod (e : Plays U u) {V : Film h b} {v : Slide p b} (k : Plays V v) :
    Plays (U.prod V) (prod u v) :=
  (p.plays ..).of_same ((u.play.same e).prod (v.play.same k))

theorem legal_image :
    Legal (fun a b (u : Slide p a) (f : r.sig.Arr a b) => u.image f) := by
  suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.sig r).Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → (Reel.sig r).Wire), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Slide p
    (x i)), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → (Reel.sig r).Arr (x i) (x_1 i)), Plot x_3 → Plot fun i => image (x_2 i) (x_3 i) from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a =>
    plot_fun fun J_3 r_4 x_3 a => p4h J_3 (fun j => x (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) (fun j => x_1 (ieval r_3 (ieval r_4 j))) (Plot.reindex
    (Plot.reindex ‹Plot x_1› r_3) r_4) (fun j => x_2 (ieval r_4 j)) (Plot.reindex ‹Plot x_2› r_4) x_3 ‹Plot x_3›
  refine fun P a ha b hb u hu f hf => (?_ : Plot fun i => image (u i) (f i))
  obtain ⟨U,hU,e⟩ := Plays.plot.mp hu
  exact Plays.plot.mpr ⟨fun i => (U i).image (f i), by exact Plot.app (Plot.app (Plot.app (Plot.app (Film.legal_image P) ha) hb) hU) hf, fun i => plays_image (e i) _⟩

theorem legal_ker :
    Legal (fun a b (u : Slide p a) (f : r.sig.Arr a b) => u.ker f) := by
  suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.sig r).Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → (Reel.sig r).Wire), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Slide p
    (x i)), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → (Reel.sig r).Arr (x i) (x_1 i)), Plot x_3 → Plot fun i => ker (x_2 i) (x_3 i) from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun
    fun J_3 r_4 x_3 a => p4h J_3 (fun j => x (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) (fun j => x_1 (ieval r_3 (ieval r_4 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_3) r_4)
    (fun j => x_2 (ieval r_4 j)) (Plot.reindex ‹Plot x_2› r_4) x_3 ‹Plot x_3›
  refine fun P a ha b hb u hu f hf => (?_ : Plot fun i => ker (u i) (f i))
  obtain ⟨U,hU,e⟩ := Plays.plot.mp hu
  exact Plays.plot.mpr ⟨fun i => (U i).ker (f i), by exact Plot.app (Plot.app (Plot.app (Plot.app (Film.legal_ker P) ha) hb) hU) hf, fun i => plays_ker (e i) _⟩

theorem legal_prod :
    Legal (fun a b (u : Slide p a) (v : Slide p b) => u.prod v) := by
  suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.sig r).Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → (Reel.sig r).Wire), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Slide p (x i)), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Slide p
    (x_1 i)), Plot x_3 → Plot fun i => prod (x_2 i) (x_3 i) from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => p4h J_3 (fun j => x (ieval r_2 (ieval r_3
    (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) (fun j => x_1 (ieval r_3 (ieval r_4 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_3) r_4) (fun j => x_2 (ieval r_4 j))
    (Plot.reindex ‹Plot x_2› r_4) x_3 ‹Plot x_3›
  refine fun P a ha b hb u hu v hv => (?_ : Plot fun i => prod (u i) (v i))
  obtain ⟨U,hU,e⟩ := Plays.plot.mp hu
  obtain ⟨V,hV,k⟩ := Plays.plot.mp hv
  exact Plays.plot.mpr ⟨fun i => (U i).prod (V i), by exact Plot.app (Plot.app (Plot.app (Plot.app (Film.legal_prod P) ha) hb) hU) hV, fun i => plays_prod (e i) (k i)⟩

section Pi
variable {I : NSA.Obj.{0}} [r.L.Small I] {A : I → r.sig.Wire}

theorem get_pi (u : ∀ i, Slide p (A i)) :
    ∃ v : Slide p (Knobs.pi A), Legal A → ∀ U : ∀ i, Film h (A i),
      Legal U → (∀ i, Plays (U i) (u i)) → Plays (Film.pi U) v := by
  by_cases k : Legal A ∧ Legal u
  · obtain ⟨hA,hu⟩ := k
    obtain ⟨V,hV,f⟩ := Plays.legal.mp hu
    exact ⟨p.cast _ (p.pi hA hV (fun i => (f i).ok)),fun _ U hU e =>
      (p.plays ..).of_same (Film.Same.pi hA hV hU (fun i => (f i).same (e i)))⟩
  · exact ⟨bot .., fun hA U hU e => (k ⟨hA,Plays.legal.mpr ⟨U,hU,e⟩⟩).elim⟩

def pi (u : ∀ i, Slide p (A i)) : Slide p (Knobs.pi A) :=
  (get_pi u).choose

theorem plays_pi {u : ∀ i, Slide p (A i)} {U : ∀ i, Film h (A i)} (hA : Legal A)
    (hU : Legal U) (e : ∀ i, Plays (U i) (u i)) :
    Plays (Film.pi U) (pi u) :=
  (get_pi u).choose_spec hA U hU e

theorem legal_pi : Legal (@pi r h t p _) := by
  suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small r.L (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → NSA.Obj.El
    (x i) → (Reel.sig r).Wire), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → (i_1 : NSA.Obj.El (x i)) → Slide p (x_2 i i_1)), Plot x_3 → Plot fun i => pi (x_3 i) from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun
    fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => p4h J_3 (fun j => x (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) (fun j => x_1 (ieval r_3 (ieval r_4 j))) (Plot.reindex
    (Plot.reindex ‹Plot x_1› r_3) r_4) (fun j => x_2 (ieval r_4 j)) (Plot.reindex ‹Plot x_2› r_4) x_3 ‹Plot x_3›
  refine fun P I hI sm _sm A hA u hu => (?_ : Plot fun i => pi (u i))
  obtain ⟨U,hU,e⟩ := select2 hI.asLegal (fun i j U => Plays U (u i j))
    (fun _ _ _ _ _ _ => Plays.legal.mp (by (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7; exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.asLegal hu J) (Plot.app (‹Legal p4_4› J) ‹Plot x›)) (Plot.app
      (‹Legal p4_6› J) ‹Plot x›))))
  have plotU := plot_iff_legal.mpr hU
  exact Plays.plot.mpr ⟨fun i => Film.pi (U i),by exact Plot.app (Plot.app (Plot.app (Plot.app (Film.legal_pi P) hI) (plot_proof fun i => sm i)) hA) plotU,
    fun i => plays_pi (hA.legal i) (plotU.legal i) (e i)⟩

end Pi
end Slide
